import Unification.FareyLocks
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Hurwitz's theorem: √5 is the best constant, and φ is why

**BRIDGE** (Hurwitz 1891, Mathematische Annalen 39, 279–284). Every irrational has infinitely
many rationals `p / q` with `|x − p / q| < 1 / (√5 q²)`, and no larger constant has that property
for every irrational.

**BRIDGE** (Markov spectrum). The Markov spectrum of Diophantine approximation constants begins
at `√5`.

**BRIDGE** (KAM). The golden torus is the last to break.

**THESIS**. The golden ratio is the frequency ratio hardest to lock, so two clocks at that ratio
stay the most distinct.

**THEOREM**. `hurwitz`. For every irrational `x` the set of reduced pairs `(p, q)` with `q > 0`
and `|x − p / q| < 1 / (√5 q²)` is infinite.

**THEOREM**. `hurwitz_sharp`. For every `A > √5` only finitely many pairs `(p, q)` with `q ≥ 1`
satisfy `|φ − p / q| < 1 / (A q²)`.

**THEOREM**. `hurwitz_constant_eq_sqrt5`. `√5` is the supremum of constants `A` such that every
irrational has infinitely many reduced `p / q` with `|x − p / q| < 1 / (A q²)`.
-/

namespace Unification.Hurwitz

noncomputable section

open scoped goldenRatio
open GenContFract

/-- **DEFINITION**. Reduced pairs `(p, q)` with `q > 0` and `|x − p / q| < 1 / (A q²)`. -/
def goodApproximants (x A : ℝ) : Set (ℤ × ℤ) :=
  {pq | 0 < pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
    |x - (pq.1 : ℝ) / pq.2| < 1 / (A * (pq.2 : ℝ) ^ 2)}

/-- **DEFINITION**. Constants `A` for which every irrational has infinitely many reduced
`p / q` with `|x − p / q| < 1 / (A q²)`. -/
def hurwitzConstants : Set ℝ :=
  {A | ∀ x : ℝ, Irrational x → (goodApproximants x A).Infinite}

private theorem not_terminates {x : ℝ} (hx : Irrational x) : ¬ (GenContFract.of x).Terminates := by
  intro h
  obtain ⟨q, rfl⟩ := (terminates_iff_rat x).1 h
  exact hx ⟨q, rfl⟩

private theorem not_terminatedAt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt n := by
  intro h
  exact not_terminates hx ⟨n, h⟩

private theorem stream_fr_ne_zero {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ ifp : IntFractPair ℝ, IntFractPair.stream x n = some ifp ∧ ifp.fr ≠ 0 := by
  have hsucc : IntFractPair.stream x (n + 1) ≠ none := by
    intro hnone
    exact not_terminatedAt hx n
      ((of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).2 hnone)
  cases hsn : IntFractPair.stream x n with
  | none =>
    exact absurd (IntFractPair.stream_isSeq x hsn) hsucc
  | some ifp =>
    refine ⟨ifp, rfl, ?_⟩
    intro h0
    apply hsucc
    simp [IntFractPair.stream, hsn, h0]

private theorem dens_pos {x : ℝ} (hx : Irrational x) (n : ℕ) : 0 < (GenContFract.of x).dens n := by
  have hfib : (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of x).dens n :=
    Unification.FareyLocks.dens_ge_fib x n <| by
      rcases eq_or_ne n 0 with rfl | _
      · exact Or.inl rfl
      · exact Or.inr (not_terminatedAt hx (n - 1))
  exact (by exact_mod_cast (Nat.fib_pos.mpr n.succ_pos) : (0 : ℝ) < Nat.fib (n + 1)).trans_le hfib

private theorem exists_s {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ gp : Pair ℝ, (GenContFract.of x).s.get? n = some gp := by
  exact Option.ne_none_iff_exists'.mp
    ((terminatedAt_iff_s_none (g := GenContFract.of x) (n := n)).not.mp (not_terminatedAt hx n))

private theorem exists_int_conv {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ p q : ℤ, 0 < q ∧ (GenContFract.of x).nums n = (p : ℝ) ∧ (GenContFract.of x).dens n = (q : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      exact ⟨⌊x⌋, 1, by omega, by simp [zeroth_num_eq_h, of_h_eq_floor],
        by simp [zeroth_den_eq_one]⟩
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨gp, hgp⟩ := exists_s hx 0
        have ha : gp.a = 1 := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
        obtain ⟨z, hz⟩ := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).2
        have hz1 : (1 : ℝ) ≤ z := by
          simpa [hz] using of_one_le_get?_partDen (partDen_eq_s_b hgp)
        have hz1' : 1 ≤ z := by exact_mod_cast hz1
        refine ⟨z * ⌊x⌋ + 1, z, hz1', ?_, ?_⟩
        · rw [first_num_eq hgp, ha, hz, of_h_eq_floor]
          push_cast
          ring
        · rw [first_den_eq hgp, hz]
      | succ k =>
        obtain ⟨p0, q0, hq0, hp0, hd0⟩ := ih k (by omega)
        obtain ⟨p1, q1, hq1, hp1, hd1⟩ := ih (k + 1) (by omega)
        obtain ⟨gp, hgp⟩ := exists_s hx (k + 1)
        have ha : gp.a = 1 := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
        obtain ⟨z, hz⟩ := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).2
        have hz1' : 1 ≤ z := by
          exact_mod_cast (by simpa [hz] using of_one_le_get?_partDen (partDen_eq_s_b hgp) :
            (1 : ℝ) ≤ z)
        have hnum := nums_recurrence (g := GenContFract.of x) (n := k) hgp hp0 hp1
        have hden := dens_recurrence (g := GenContFract.of x) (n := k) hgp hd0 hd1
        refine ⟨z * p1 + p0, z * q1 + q0, ?_, ?_, ?_⟩
        · have hmul : 0 < z * q1 := mul_pos (by omega) hq1
          omega
        · rw [hnum, ha, hz]
          push_cast
          ring
        · rw [hden, ha, hz]
          push_cast
          ring

private theorem conv_gcd {x : ℝ} (hx : Irrational x) (n : ℕ) {p q p' q' : ℤ}
    (hp : (GenContFract.of x).nums n = (p : ℝ)) (hq : (GenContFract.of x).dens n = (q : ℝ))
    (hp' : (GenContFract.of x).nums (n + 1) = (p' : ℝ)) (hq' : (GenContFract.of x).dens (n + 1) = (q' : ℝ)) :
    Int.gcd p q = 1 := by
  have hdet := (SimpContFract.of x).determinant (not_terminatedAt hx n)
  have hcoe : ((SimpContFract.of x : SimpContFract ℝ) : GenContFract ℝ) = GenContFract.of x := rfl
  rw [hcoe, hp, hq, hp', hq'] at hdet
  have hz : p * q' - q * p' = (-1) ^ (n + 1) := by exact_mod_cast hdet
  apply Int.isCoprime_iff_gcd_eq_one.mp
  rcases Nat.even_or_odd (n + 1) with he | ho
  · rw [he.neg_one_pow] at hz
    exact ⟨q', -p', by linear_combination hz⟩
  · rw [ho.neg_one_pow] at hz
    refine ⟨-q', p', ?_⟩
    have : (-q') * p + p' * q = -(p * q' - q * p') := by ring
    rw [this, hz]
    norm_num

private theorem error_sign {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (x - (GenContFract.of x).convs n) := by
  obtain ⟨ifp, hifp, hfr⟩ := stream_fr_ne_zero hx n
  set B : ℝ := ((GenContFract.of x).contsAux (n + 1)).b
  set pB : ℝ := ((GenContFract.of x).contsAux n).b
  have hB : B = (GenContFract.of x).dens n := by
    simp [B, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have hBpos : 0 < B := by
    rw [hB]
    exact dens_pos hx n
  have hpB : 0 ≤ pB := by
    cases n with
    | zero =>
      simp [pB, zeroth_contAux_eq_one_zero]
    | succ m =>
      have : pB = (GenContFract.of x).dens m := by
        simp [pB, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
      rw [this]
      exact (dens_pos hx m).le
  have hfrpos : 0 < ifp.fr :=
    lt_of_le_of_ne (IntFractPair.nth_stream_fr_nonneg hifp) (Ne.symm hfr)
  have hDpos : 0 < B * (ifp.fr⁻¹ * B + pB) := by
    have hinv : 0 < ifp.fr⁻¹ := inv_pos.mpr hfrpos
    have : 0 < ifp.fr⁻¹ * B := mul_pos hinv hBpos
    positivity
  have hsub : x - (GenContFract.of x).convs n = (-1 : ℝ) ^ n / (B * (ifp.fr⁻¹ * B + pB)) := by
    have h := sub_convs_eq (v := x) (n := n) hifp
    simpa [B, pB, hfr] using h
  rw [hsub, mul_div, ← mul_pow]
  simp
  positivity

private theorem abs_add_of_mul_neg {a b c : ℝ} (h : (c - a) * (c - b) < 0) :
    |c - a| + |c - b| = |a - b| := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hab : a < b := by linarith
    rw [abs_of_pos ha, abs_of_neg hb, abs_of_neg (sub_neg.mpr hab)]
    ring
  · have hab : b < a := by linarith
    rw [abs_of_neg ha, abs_of_pos hb, abs_of_pos (sub_pos.mpr hab)]
    ring

private theorem abs_convs_sub {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |(GenContFract.of x).convs n - (GenContFract.of x).convs (n + 1)| =
      1 / ((GenContFract.of x).dens n * (GenContFract.of x).dens (n + 1)) := by
  have hdet := (SimpContFract.of x).determinant (not_terminatedAt hx n)
  have hcoe : ((SimpContFract.of x : SimpContFract ℝ) : GenContFract ℝ) = GenContFract.of x := rfl
  rw [hcoe] at hdet
  have hd0 := dens_pos hx n
  have hd1 := dens_pos hx (n + 1)
  have hdiff : (GenContFract.of x).convs n - (GenContFract.of x).convs (n + 1) =
      ((GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) - (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1)) /
        ((GenContFract.of x).dens n * (GenContFract.of x).dens (n + 1)) := by
    rw [conv_eq_num_div_den, conv_eq_num_div_den]
    field_simp
  rw [hdiff, hdet, abs_div, abs_neg_one_pow, abs_of_pos (mul_pos hd0 hd1)]

private theorem error_sum {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - (GenContFract.of x).convs n| + |x - (GenContFract.of x).convs (n + 1)| =
      1 / ((GenContFract.of x).dens n * (GenContFract.of x).dens (n + 1)) := by
  set a : ℝ := (-1) ^ n * (x - (GenContFract.of x).convs n)
  set b : ℝ := (-1) ^ (n + 1) * (x - (GenContFract.of x).convs (n + 1))
  have ha : 0 < a := error_sign hx n
  have hb : 0 < b := error_sign hx (n + 1)
  have e0 : x - (GenContFract.of x).convs n = (-1) ^ n * a := by
    simp [a, ← mul_assoc, ← mul_pow]
  have e1 : x - (GenContFract.of x).convs (n + 1) = (-1) ^ (n + 1) * b := by
    simp [b, ← mul_assoc, ← mul_pow]
  have hprod : (x - (GenContFract.of x).convs n) * (x - (GenContFract.of x).convs (n + 1)) < 0 := by
    rw [e0, e1]
    suffices (-1 : ℝ) ^ n * a * ((-1) ^ (n + 1) * b) < 0 by
      convert this using 1
    have hsign : (-1 : ℝ) ^ n * (-1) ^ (n + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc
      (-1) ^ n * a * ((-1) ^ (n + 1) * b) = ((-1) ^ n * (-1) ^ (n + 1)) * (a * b) := by ring
      _ = -(a * b) := by rw [hsign]; ring
      _ < 0 := by nlinarith [ha, hb]
  rw [abs_add_of_mul_neg hprod, abs_convs_sub hx n]

private theorem dens_add_le {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).dens n + (GenContFract.of x).dens (n + 1) ≤ (GenContFract.of x).dens (n + 2) := by
  obtain ⟨gp, hgp⟩ := exists_s hx (n + 1)
  have ha : gp.a = 1 := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
  have hb : 1 ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hgp)
  have hden := dens_recurrence (g := GenContFract.of x) (n := n) hgp rfl rfl
  rw [hden, ha]
  have hnn : 0 ≤ (GenContFract.of x).dens (n + 1) := zero_le_of_den
  have hmul : (GenContFract.of x).dens (n + 1) ≤
      gp.b * (GenContFract.of x).dens (n + 1) := by
    simpa using mul_le_mul_of_nonneg_right hb hnn
  linarith

private theorem dens_le_of_le {x : ℝ} {n k : ℕ} (hnk : n ≤ k) :
    (GenContFract.of x).dens n ≤ (GenContFract.of x).dens k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
  induction m with
  | zero => simp
  | succ m ih =>
    exact (ih (Nat.le_add_right _ _)).trans (of_den_mono (v := x) (n := n + m))

/-- If `1 ≤ r` and `r + 1/r ≤ √5`, then `r ≤ φ`. -/
private theorem ratio_le_golden {r : ℝ} (hr1 : 1 ≤ r) (h : r + r⁻¹ ≤ √5) : r ≤ φ := by
  have hr : 0 < r := by linarith
  have hquad : r ^ 2 - √5 * r + 1 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h hr.le
    field_simp at this
    linarith
  have hsum : φ + (φ - 1) = √5 := by
    have h2 : (2 : ℝ) * φ - 1 = √5 := by
      rw [Real.goldenRatio]
      ring
    linarith
  have hprod : φ * (φ - 1) = 1 := by
    calc
      φ * (φ - 1) = φ ^ 2 - φ := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring
  have hfac : (r - φ) * (r - (φ - 1)) = r ^ 2 - √5 * r + 1 := by
    calc
      (r - φ) * (r - (φ - 1)) = r ^ 2 - (φ + (φ - 1)) * r + φ * (φ - 1) := by ring
      _ = r ^ 2 - √5 * r + 1 := by rw [hsum, hprod]
  have hmul : (r - φ) * (r - (φ - 1)) ≤ 0 := by linarith
  have hpos : 0 < r - (φ - 1) := by linarith [Real.goldenRatio_lt_two]
  have : r - φ ≤ 0 := nonpos_of_mul_nonpos_left hmul hpos
  linarith

private theorem ratio_bound_of_bad {x : ℝ} (hx : Irrational x) (n : ℕ)
    (h0 : 1 / (√5 * (GenContFract.of x).dens n ^ 2) ≤ |x - (GenContFract.of x).convs n|)
    (h1 : 1 / (√5 * (GenContFract.of x).dens (n + 1) ^ 2) ≤ |x - (GenContFract.of x).convs (n + 1)|) :
    (GenContFract.of x).dens (n + 1) / (GenContFract.of x).dens n + (GenContFract.of x).dens n / (GenContFract.of x).dens (n + 1) ≤ √5 := by
  set q0 : ℝ := (GenContFract.of x).dens n
  set q1 : ℝ := (GenContFract.of x).dens (n + 1)
  have hq0 : 0 < q0 := dens_pos hx n
  have hq1 : 0 < q1 := dens_pos hx (n + 1)
  have hsum : |x - (GenContFract.of x).convs n| + |x - (GenContFract.of x).convs (n + 1)| = 1 / (q0 * q1) := by
    simpa [q0, q1] using error_sum hx n
  have hge : 1 / (√5 * q0 ^ 2) + 1 / (√5 * q1 ^ 2) ≤ 1 / (q0 * q1) := by
    calc
      1 / (√5 * q0 ^ 2) + 1 / (√5 * q1 ^ 2)
          ≤ |x - (GenContFract.of x).convs n| + |x - (GenContFract.of x).convs (n + 1)| := add_le_add h0 h1
      _ = 1 / (q0 * q1) := hsum
  have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ √5 * q0 * q1 by positivity)
  have hL : √5 * q0 * q1 * (1 / (√5 * q0 ^ 2) + 1 / (√5 * q1 ^ 2)) = q1 / q0 + q0 / q1 := by
    field_simp
  have hR : √5 * q0 * q1 * (1 / (q0 * q1)) = √5 := by
    field_simp
  rw [hL, hR] at hmul
  exact hmul

private theorem one_of_three {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - (GenContFract.of x).convs n| < 1 / (√5 * (GenContFract.of x).dens n ^ 2) ∨
      |x - (GenContFract.of x).convs (n + 1)| < 1 / (√5 * (GenContFract.of x).dens (n + 1) ^ 2) ∨
        |x - (GenContFract.of x).convs (n + 2)| < 1 / (√5 * (GenContFract.of x).dens (n + 2) ^ 2) := by
  by_contra hbad
  push Not at hbad
  obtain ⟨h0, h1, h2⟩ := hbad
  have hb01 := ratio_bound_of_bad hx n h0 h1
  have hb12 := ratio_bound_of_bad hx (n + 1) h1 h2
  set q0 : ℝ := (GenContFract.of x).dens n
  set q1 : ℝ := (GenContFract.of x).dens (n + 1)
  set q2 : ℝ := (GenContFract.of x).dens (n + 2)
  have hq0 : 0 < q0 := dens_pos hx n
  have hq1 : 0 < q1 := dens_pos hx (n + 1)
  have hq2 : 0 < q2 := dens_pos hx (n + 2)
  set r : ℝ := q1 / q0
  set s : ℝ := q2 / q1
  have hr1 : 1 ≤ r := by
    change 1 ≤ q1 / q0
    rw [one_le_div hq0]
    exact of_den_mono (v := x) (n := n)
  have hs1 : 1 ≤ s := by
    change 1 ≤ q2 / q1
    rw [one_le_div hq1]
    exact of_den_mono (v := x) (n := n + 1)
  have hrsum : r + r⁻¹ ≤ √5 := by
    have hinv : (q1 / q0)⁻¹ = q0 / q1 := by field_simp
    simpa [r, hinv] using hb01
  have hssum : s + s⁻¹ ≤ √5 := by
    have hinv : (q2 / q1)⁻¹ = q1 / q2 := by field_simp
    simpa [s, hinv] using hb12
  have hrφ : r ≤ φ := ratio_le_golden hr1 hrsum
  have hsφ : s ≤ φ := ratio_le_golden hs1 hssum
  have hφinv : φ⁻¹ = φ - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have hsumφ : 1 + φ⁻¹ = φ := by rw [hφinv]; ring
  have hrpos : 0 < r := by linarith
  have hinvle : φ⁻¹ ≤ r⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hrpos hrφ
  have hsge : 1 + r⁻¹ ≤ s := by
    have hadd := dens_add_le hx n
    have hdiv : (q0 + q1) / q1 ≤ q2 / q1 := (div_le_div_iff_of_pos_right hq1).mpr hadd
    have hid : 1 + q0 / q1 = (q0 + q1) / q1 := by field_simp; ring
    have hrinv : r⁻¹ = q0 / q1 := by
      change (q1 / q0)⁻¹ = q0 / q1
      field_simp
    change 1 + r⁻¹ ≤ q2 / q1
    rw [hrinv, hid]
    exact hdiv
  have hφle : φ ≤ 1 + r⁻¹ := by
    rw [← hsumφ]
    gcongr
  have hs_eq : s = φ := le_antisymm hsφ (hφle.trans hsge)
  have hr_eq : r = φ := by
    have hinv_eq : r⁻¹ = φ⁻¹ := by
      have hle : 1 + r⁻¹ ≤ φ := by rwa [hs_eq] at hsge
      have heq : 1 + r⁻¹ = 1 + φ⁻¹ := by
        rw [hsumφ]
        exact le_antisymm hle hφle
      exact add_left_cancel heq
    rw [← inv_inv r, hinv_eq, inv_inv]
  obtain ⟨_, q0z, hq0z, _, hd0⟩ := exists_int_conv hx n
  obtain ⟨_, q1z, _, _, hd1⟩ := exists_int_conv hx (n + 1)
  have hrat : (q1z : ℝ) / (q0z : ℝ) = φ := by
    rw [← hd1, ← hd0]
    simpa [r] using hr_eq
  exact Real.goldenRatio_irrational.ne_rational q1z q0z hrat.symm

private theorem exists_good_at {x : ℝ} (hx : Irrational x) (N n k : ℕ) (hnk : n ≤ k)
    (hden : (N : ℝ) < (GenContFract.of x).dens n)
    (hclose : |x - (GenContFract.of x).convs k| < 1 / (√5 * (GenContFract.of x).dens k ^ 2)) :
    ∃ p q : ℤ, (N : ℤ) < q ∧ Int.gcd p q = 1 ∧
      |x - (p : ℝ) / q| < 1 / (√5 * (q : ℝ) ^ 2) := by
  obtain ⟨p, q, hq, hp, hd⟩ := exists_int_conv hx k
  obtain ⟨p', q', _, hp', hd'⟩ := exists_int_conv hx (k + 1)
  have hgcd := conv_gcd hx k hp hd hp' hd'
  have hconv : (GenContFract.of x).convs k = (p : ℝ) / q := by rw [conv_eq_num_div_den, hp, hd]
  have hqN : (N : ℤ) < q := by
    have hlt : (N : ℝ) < (q : ℝ) := by
      calc
        (N : ℝ) < (GenContFract.of x).dens n := hden
        _ ≤ (GenContFract.of x).dens k := dens_le_of_le hnk
        _ = (q : ℝ) := hd
    exact_mod_cast hlt
  refine ⟨p, q, hqN, hgcd, ?_⟩
  simpa [hconv, hd] using hclose

private theorem exists_good {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ p q : ℤ, (N : ℤ) < q ∧ Int.gcd p q = 1 ∧
      |x - (p : ℝ) / q| < 1 / (√5 * (q : ℝ) ^ 2) := by
  let n : ℕ := N + 4
  have hn1 : n + 1 = N + 5 := by omega
  have hden : (N : ℝ) < (GenContFract.of x).dens n := by
    have hfib : (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of x).dens n :=
      Unification.FareyLocks.dens_ge_fib x n (Or.inr (not_terminatedAt hx (n - 1)))
    have hN : N < Nat.fib (N + 5) := by
      have : N + 5 ≤ Nat.fib (N + 5) := Nat.le_fib_self (by omega)
      omega
    calc
      (N : ℝ) < Nat.fib (N + 5) := by exact_mod_cast hN
      _ = Nat.fib (n + 1) := by rw [hn1]
      _ ≤ (GenContFract.of x).dens n := hfib
  rcases one_of_three hx n with h | h | h
  · exact exists_good_at hx N n n le_rfl hden h
  · exact exists_good_at hx N n (n + 1) (by omega) hden h
  · exact exists_good_at hx N n (n + 2) (by omega) hden h

/-- **THEOREM**. Every irrational has infinitely many reduced rationals `p / q` with
`|x − p / q| < 1 / (√5 q²)`. -/
theorem hurwitz (x : ℝ) (hx : Irrational x) : (goodApproximants x √5).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  intro hbdd
  obtain ⟨bound, hbound⟩ := hbdd
  obtain ⟨p, q, hq, hgcd, hlt⟩ := exists_good hx (bound.2.natAbs + 1)
  have hmem : (p, q) ∈ goodApproximants x √5 := ⟨by omega, hgcd, hlt⟩
  have hqle : q ≤ bound.2 := (hbound hmem).2
  have hqgt : ((bound.2.natAbs + 1 : ℕ) : ℤ) < q := hq
  omega

private theorem quad_abs_ge_one {p q : ℤ} (hq : q ≠ 0) :
    (1 : ℝ) ≤ |((p * p - p * q - q * q : ℤ) : ℝ)| ∧
      ((p : ℝ) / q) ^ 2 - (p : ℝ) / q - 1 =
        ((p * p - p * q - q * q : ℤ) : ℝ) / (q : ℝ) ^ 2 ∧
      (p * p - p * q - q * q : ℤ) ≠ 0 := by
  set x : ℝ := (p : ℝ) / q
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hx : x ^ 2 - x - 1 = ((p * p - p * q - q * q : ℤ) : ℝ) / (q : ℝ) ^ 2 := by
    unfold x
    field_simp
    push_cast
    ring
  have hfac : (x - φ) * (x - ψ) = x ^ 2 - x - 1 := by
    calc
      (x - φ) * (x - ψ) = x ^ 2 - (φ + ψ) * x + φ * ψ := by ring
      _ = x ^ 2 - x - 1 := by
        rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
        ring
  have hne : (p * p - p * q - q * q : ℤ) ≠ 0 := by
    intro h0
    have hzero : (x - φ) * (x - ψ) = 0 := by rw [hfac, hx, h0]; simp
    rcases mul_eq_zero.mp hzero with hφ | hψ
    · exact Real.goldenRatio_irrational.ne_rational p q (sub_eq_zero.mp hφ).symm
    · exact Real.goldenConj_irrational.ne_rational p q (sub_eq_zero.mp hψ).symm
  exact ⟨by exact_mod_cast Int.one_le_abs hne, hx, hne⟩

/-- **THEOREM**. For every `A > √5`, only finitely many `p / q` with `q ≥ 1` satisfy
`|φ − p / q| < 1 / (A q²)`. -/
theorem hurwitz_sharp {A : ℝ} (hA : √5 < A) :
    {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ |φ - (pq.1 : ℝ) / pq.2| < 1 / (A * (pq.2 : ℝ) ^ 2)}.Finite := by
  have h5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hA0 : 0 < A := h5.trans hA
  have hgap : 0 < A - √5 := sub_pos.mpr hA
  set C : ℝ := 1 / (A * (A - √5))
  have hCpos : 0 < C := by positivity
  let M : ℕ := Nat.floor (√C)
  let P : ℤ := ⌊φ * (M : ℝ) + 1⌋
  refine ((Set.finite_Icc (-P) P).prod (Set.finite_Icc (1 : ℤ) (M : ℤ))).subset ?_
  rintro ⟨p, q⟩ ⟨hq, hlt⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set δ : ℝ := |φ - (p : ℝ) / q|
  have hδlt : δ < 1 / (A * (q : ℝ) ^ 2) := by simpa [δ] using hlt
  have hδpos : 0 < δ :=
    abs_pos.mpr (sub_ne_zero.mpr (Real.goldenRatio_irrational.ne_rational p q))
  obtain ⟨hN1, hx, hne⟩ := quad_abs_ge_one (show q ≠ 0 by omega)
  set x : ℝ := (p : ℝ) / q
  have hsplit : |x ^ 2 - x - 1| = δ * |x - ψ| := by
    have hfac : (x - φ) * (x - ψ) = x ^ 2 - x - 1 := by
      calc
        (x - φ) * (x - ψ) = x ^ 2 - (φ + ψ) * x + φ * ψ := by ring
        _ = x ^ 2 - x - 1 := by
          rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
          ring
    rw [← hfac, abs_mul, abs_sub_comm]
  have habs : |x ^ 2 - x - 1| =
      |((p * p - p * q - q * q : ℤ) : ℝ)| / (q : ℝ) ^ 2 := by
    rw [hx, abs_div, abs_of_pos (sq_pos_of_pos hq0)]
  have hkey : (1 : ℝ) ≤ δ * |x - ψ| * (q : ℝ) ^ 2 := by
    calc
      (1 : ℝ) ≤ |((p * p - p * q - q * q : ℤ) : ℝ)| := hN1
      _ = |x ^ 2 - x - 1| * (q : ℝ) ^ 2 := by
        rw [habs, div_mul_cancel₀ _ (pow_ne_zero 2 hq0.ne')]
      _ = δ * |x - ψ| * (q : ℝ) ^ 2 := by rw [hsplit]
  have hψ : |x - ψ| ≤ δ + √5 := by
    have : x - ψ = (x - φ) + (φ - ψ) := by ring
    calc
      |x - ψ| = |x - φ + (φ - ψ)| := by rw [this]
      _ ≤ |x - φ| + |φ - ψ| := abs_add_le _ _
      _ = δ + √5 := by
        rw [abs_sub_comm, Real.goldenRatio_sub_goldenConj, abs_of_pos h5]
  have hψpos : 0 < |x - ψ| := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro h0
    rw [← h0] at hkey
    linarith
  have hlow : 1 / ((q : ℝ) ^ 2 * (δ + √5)) ≤ δ := by
    have hdenpos : 0 < (q : ℝ) ^ 2 * (δ + √5) := by positivity
    rw [div_le_iff₀ hdenpos]
    calc
      (1 : ℝ) ≤ δ * |x - ψ| * (q : ℝ) ^ 2 := hkey
      _ ≤ δ * (δ + √5) * (q : ℝ) ^ 2 := by
        gcongr
      _ = δ * ((q : ℝ) ^ 2 * (δ + √5)) := by ring
  have hcomp : (q : ℝ) ^ 2 * (δ + √5) <
      (q : ℝ) ^ 2 * (1 / (A * (q : ℝ) ^ 2) + √5) := by
    gcongr
  have hrec : 1 / ((q : ℝ) ^ 2 * (1 / (A * (q : ℝ) ^ 2) + √5)) <
      1 / ((q : ℝ) ^ 2 * (δ + √5)) :=
    one_div_lt_one_div_of_lt (by positivity) hcomp
  have hleft : 1 / ((q : ℝ) ^ 2 * (1 / (A * (q : ℝ) ^ 2) + √5)) =
      A / (1 + A * √5 * (q : ℝ) ^ 2) := by
    field_simp
  have hAineq : A / (1 + A * √5 * (q : ℝ) ^ 2) < 1 / (A * (q : ℝ) ^ 2) := by
    linarith [hrec, hlow, hδlt, hleft]
  have hq2 : (q : ℝ) ^ 2 < C := by
    have hposden : 0 < 1 + A * √5 * (q : ℝ) ^ 2 := by positivity
    have hposA : 0 < A * (q : ℝ) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hposden hposA] at hAineq
    have : A * (A * (q : ℝ) ^ 2) < 1 + A * √5 * (q : ℝ) ^ 2 := by
      simpa [mul_assoc] using hAineq
    have : A * (A - √5) * (q : ℝ) ^ 2 < 1 := by
      nlinarith
    unfold C
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hqsqrt : (q : ℝ) < √C := by
    rw [← Real.sqrt_sq hq0.le]
    exact (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).2 hq2
  have hqM : q ≤ (M : ℤ) := by
    have hto : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
    have hnat : q.toNat ≤ M := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
      have : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast hto
      rw [this]
      exact le_of_lt hqsqrt
    have : (q.toNat : ℤ) ≤ M := by exact_mod_cast hnat
    rwa [hto] at this
  have hdist : |(p : ℝ) - φ * (q : ℝ)| = δ * (q : ℝ) := by
    have : φ - (p : ℝ) / q = (φ * q - p) / q := by field_simp
    unfold δ
    rw [this, abs_div, abs_of_pos hq0, abs_sub_comm, div_mul_cancel₀ _ hq0.ne']
  have hdp : |(p : ℝ) - φ * (q : ℝ)| < 1 / (A * (q : ℝ)) := by
    rw [hdist]
    calc
      δ * (q : ℝ) < (1 / (A * (q : ℝ) ^ 2)) * (q : ℝ) := by gcongr
      _ = 1 / (A * (q : ℝ)) := by field_simp
  have habsp : |(p : ℝ)| < φ * (M : ℝ) + 1 := by
    have hqe : φ * (q : ℝ) ≤ φ * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hqM) Real.goldenRatio_pos.le
    have hinv : 1 / (A * (q : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ A * (q : ℝ) := by
        have h1sqrt : (1 : ℝ) < √5 := by
          simpa [Real.sqrt_one] using
            Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
        have h1A : (1 : ℝ) ≤ A := by linarith
        exact h1A.trans (le_mul_of_one_le_right hA0.le hq1)
      rw [div_le_one (by positivity)]
      exact this
    calc
      |(p : ℝ)| = |((p : ℝ) - φ * q) + φ * q| := by ring_nf
      _ ≤ |(p : ℝ) - φ * q| + |φ * (q : ℝ)| := abs_add_le _ _
      _ < 1 / (A * (q : ℝ)) + φ * (q : ℝ) := by
        rw [abs_mul, abs_of_pos Real.goldenRatio_pos, abs_of_pos hq0]
        linarith
      _ ≤ 1 + φ * (M : ℝ) := by linarith
      _ = φ * (M : ℝ) + 1 := by ring
  have hp_le : p ≤ P := by
    rw [Int.le_floor]
    exact (le_abs_self (p : ℝ)).trans (le_of_lt habsp)
  have hp_ge : -P ≤ p := by
    have hneg : -p ≤ P := by
      rw [Int.le_floor]
      exact (neg_le_abs (p : ℝ)).trans (le_of_lt habsp)
    simpa using neg_le_neg hneg
  exact ⟨⟨hp_ge, hp_le⟩, ⟨hq, hqM⟩⟩

/-- **THEOREM**. `√5` is the supremum of the constants `A` for which every irrational has
infinitely many reduced `p / q` with `|x − p / q| < 1 / (A q²)`. -/
theorem hurwitz_constant_eq_sqrt5 : sSup hurwitzConstants = √5 := by
  have hmem : √5 ∈ hurwitzConstants := fun x hx => hurwitz x hx
  have hub : ∀ A ∈ hurwitzConstants, A ≤ √5 := by
    intro A hA
    by_contra hlt
    have hlt : √5 < A := lt_of_not_ge hlt
    have hfin := hurwitz_sharp hlt
    have hsub : goodApproximants φ A ⊆
        {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ |φ - (pq.1 : ℝ) / pq.2| < 1 / (A * (pq.2 : ℝ) ^ 2)} := by
      intro pq ⟨hq, _, hlt'⟩
      exact ⟨by omega, hlt'⟩
    exact (hA φ Real.goldenRatio_irrational).not_finite (hfin.subset hsub)
  exact le_antisymm (csSup_le ⟨√5, hmem⟩ hub) (le_csSup ⟨√5, hub⟩ hmem)

end

end Unification.Hurwitz

#print axioms Unification.Hurwitz.hurwitz
#print axioms Unification.Hurwitz.hurwitz_sharp
#print axioms Unification.Hurwitz.hurwitz_constant_eq_sqrt5
