import Unification.RegistrationHeat.CutRecord

/-!
# The capacity of the record of the bilinear whole

`TripleCoupling.forced_merge` takes the record's capacity `n ^ w` as an input. This module derives
what the model fixes about it.

**The whole's terms and the library's rank.** A `NineFourthsTime.Decomp K n ι` (a bilinear
decomposition of the `n × n` matrix-multiplication tensor, with cancellation allowed) is the same
thing as a separated computation of the product in `Whole.Separated` form:
* `decomp_separated`, `separated_decomp`: each gives the other with the same terms.
* `separatedRank_le_card`: every whole over `K` has at least `R(n) = Whole.separatedRank K n` terms.
* `exists_rankOptimal`: some whole over `K` has exactly `R(n)` terms.
Over `ℝ` the library proves `n ^ (9/4) ≤ R(n)` (`OmegaUpper.rpow_separatedOmega_le_separatedRank`
with `OmegaNetworks.separatedOmega_real`), and `R(n) ≤ C_ε n ^ (9/4 + ε)` in the form
`TimeFromCancellation.bestTicks_real_bounds`.

**The record of the whole** (NAMED HYPOTHESIS `WholeRecord D`). The record registers each history
(index triple) in the one term of the whole that covers it (`once`), and every term registers
something (`covers`). Its readout is `MergingRecord.cellOf`. `UniformCover` with class size
`T > 0` implies it (`UniformCover.wholeRecord`).
* `WholeRecord.registrations_eq`: the record has exactly as many cells as the whole has terms.
* `WholeRecord.cells_ge` (over `ℝ`, `n ≥ 1`): at least `R(n) ≥ n ^ (9/4)` cells. No record of a
  whole over `ℝ` has an exponent below `9/4`.
* A record that cannot cancel and computes the job by itself (`ZeroSumFree`) needs `n³` terms
  (`NineFourthsTime.card_triples_le_rank`); the record of the whole registers the whole's terms,
  and the cancellation stays in the whole.

**Heat per collapse** (`TripleCoupling.absorb_heat_ge_card`). Absorbing the uniform label of the
triple-coupled whole into a record of `|R|` states costs every second-law process at least
`k_B T (3 ln n − ln |R|)`. For the record of a whole with `R(n)` terms this is
`k_B T ln (n³ / R(n))` (`rankRecord_heat_ge`), and its exponent in `ln n` tends to `3 − 9/4 = 3/4`
(`log_bestTicks_div_log_tendsto`; for a free `ω`, `log_bestTicks_tendsto_of_matMulExponent`).

**The product readout** (the referee's objection). The readout `C_ij = Σ_k A_ik B_kj` records the
output in `n²` cells. `productReadout_not_wholeRecord` (`n ≥ 2`, every whole over `ℝ` satisfying
`WholeRecord`): it has fewer cells than the whole has terms, and it puts two histories that the
whole registers in different terms into one cell. It is a record of the job's output, not of the
whole's terms. Its floor per collapse is `k_B T ln n` (`productRecord_heat_ge`), above the floor
`k_B T ln (n³ / R(n)) ≤ k_B T (3/4) ln n` of the whole's record (`rankRecord_floor_lt_product`).

**What is forced and what is a reading.** Forced, given `WholeRecord`: cells `=` terms `≥ R(n) ≥
n ^ (9/4)`. Forced for the cheapest whole (`R(n)` terms): cells `≤ R(n)`, so the cell exponent is
`9/4` in the limit. Reading: that the whole is the cheapest one (premise 13: the whole pays only
what is registered), and that a physical registration records the whole's terms rather than the
job's output. Neither is a theorem here.
-/

namespace Unification.RegistrationCore

open Landauer Finset Filter
open NineFourthsTime MergingRecord TimeFromCancellation
open scoped Topology

noncomputable section

/-! ## The whole's terms are separated products -/

section Separated

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} [Fintype ι]

/-- The linear form of term `t` on the first factor. -/
def _root_.Unification.NineFourthsTime.Decomp.uForm (D : Decomp K n ι) (t : ι) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun A := ∑ a : Idx n, D.u t a * A a.1 a.2
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The linear form of term `t` on the second factor. -/
def _root_.Unification.NineFourthsTime.Decomp.vForm (D : Decomp K n ι) (t : ι) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun B := ∑ b : Idx n, D.v t b * B b.1 b.2
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem matTensor_sum (A B : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ∑ a : Idx n, ∑ b : Idx n, matTensor K n a b (i, j) * (A a.1 a.2 * B b.1 b.2) =
      (A * B) i j := by
  rw [Matrix.mul_apply]
  simp only [matTensor, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun k _ =>
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp_all)
    (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb])
    (by simp)]
  rw [Finset.sum_eq_single j (fun c _ hc => by simp_all) (by simp)]
  simp

/-- **THEOREM** (a decomposition is a separated computation). The terms of a `Decomp` compute the
matrix product as `Σₜ (uₜ A)(vₜ B) wₜ`. -/
theorem decomp_separated (D : Decomp K n ι) : Whole.Separated K (Whole.matMul n K) ι := by
  refine ⟨D.uForm, D.vForm, fun t => Matrix.of fun i j => D.w t (i, j), fun A B => ?_⟩
  ext i j
  simp only [Whole.matMul, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Decomp.uForm, Decomp.vForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← matTensor_sum A B i j]
  have h : ∀ t, (∑ a : Idx n, D.u t a * A a.1 a.2) * (∑ b : Idx n, D.v t b * B b.1 b.2) *
      D.w t (i, j) = ∑ a : Idx n, ∑ b : Idx n,
        D.u t a * D.v t b * D.w t (i, j) * (A a.1 a.2 * B b.1 b.2) := by
    intro t
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, D.spec]

/-- **THEOREM** (a separated computation is a decomposition). -/
theorem separated_decomp (h : Whole.Separated K (Whole.matMul n K) ι) : Nonempty (Decomp K n ι) := by
  obtain ⟨u, v, w, hw⟩ := h
  refine ⟨⟨fun t a => u t (Matrix.single a.1 a.2 1), fun t b => v t (Matrix.single b.1 b.2 1),
    fun t c => w t c.1 c.2, fun a b c => ?_⟩⟩
  have e := congrArg (fun M => M c.1 c.2)
    (hw (Matrix.single a.1 a.2 1) (Matrix.single b.1 b.2 1))
  simp only [Whole.matMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [← e, matTensor]
  by_cases hab : a.2 = b.1
  · rw [← hab, Matrix.single_mul_single_same, one_mul, Matrix.single_apply]
    simp only [true_and]
  · rw [Matrix.single_mul_single_of_ne (h := hab), Matrix.zero_apply]
    simp [hab]

/-- **THEOREM**. Every whole over `K` has at least `R(n)` terms. -/
theorem separatedRank_le_card {ι : Type} [Fintype ι] (D : Decomp K n ι) :
    Whole.separatedRank K n ≤ Fintype.card ι :=
  Nat.sInf_le ⟨ι, inferInstance, rfl, decomp_separated D⟩

/-- **THEOREM**. Some whole over `K` has exactly `R(n)` terms. -/
theorem exists_rankOptimal (K : Type*) [CommRing K] (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = Whole.separatedRank K n ∧
      Nonempty (Decomp K n ι) := by
  have hne : {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧
      Whole.Separated K (Whole.matMul n K) ι}.Nonempty :=
    ⟨_, Triple n, inferInstance, rfl, decomp_separated (schoolbook K n)⟩
  obtain ⟨ι, hι, hcard, hsep⟩ := Nat.sInf_mem hne
  exact ⟨ι, hι, hcard, separated_decomp hsep⟩

end Separated

/-! ## The record of the whole's terms -/

section Record

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **NAMED HYPOTHESIS: the record of the whole.** Each history (index triple) is registered in
the one term of the whole that covers it, and every term of the whole registers some history. -/
structure WholeRecord (D : Decomp S n ι) : Prop where
  /-- Each history lies in exactly one term. -/
  once : ∀ x, ∃! t, Covers D t x
  /-- Every term registers some history. -/
  covers : ∀ t, (covSet D t).Nonempty

omit [DecidableEq ι] in
theorem UniformCover.wholeRecord {D : Decomp S n ι} {T : ℕ} (hU : UniformCover D T)
    (hT : 0 < T) : WholeRecord D :=
  ⟨hU.once, fun t => Finset.card_pos.1 (by rw [hU.fibre t]; exact hT)⟩

/-- **THEOREM**. The record of the whole has exactly one cell per term of the whole. -/
theorem WholeRecord.registrations_eq {D : Decomp S n ι} (h : WholeRecord D) :
    registrations (cellOf D h.once) = Fintype.card ι := by
  rw [registrations, ← Finset.card_univ]
  congr 1
  ext c
  simp only [Finset.mem_univ, iff_true]
  rw [mem_written_iff, fibre_cellOf]
  exact h.covers c

/-- **THEOREM** (no record of a whole over `ℝ` has an exponent below `9/4`). For `n ≥ 1`, the
record of a whole over `ℝ` has at least `R(n)` cells, and `R(n) ≥ n ^ (9/4)`. -/
theorem WholeRecord.cells_ge {ι : Type} [Fintype ι] [DecidableEq ι] {D : Decomp ℝ n ι}
    (h : WholeRecord D) (hn : 1 ≤ n) :
    Whole.separatedRank ℝ n ≤ registrations (cellOf D h.once) ∧
      (n : ℝ) ^ ((9 : ℝ) / 4) ≤ registrations (cellOf D h.once) := by
  rw [h.registrations_eq]
  refine ⟨separatedRank_le_card D, ?_⟩
  have h1 := OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ hn
  rw [OmegaNetworks.separatedOmega_real] at h1
  exact h1.trans (by exact_mod_cast separatedRank_le_card D)

/-- **THEOREM** (the product readout is not the record of the whole). For `n ≥ 2` and every whole
over `ℝ` whose record is `WholeRecord`:
1. the product readout `C_ij` has `n²` cells, fewer than the whole's record;
2. it puts two histories that the whole registers in different terms into one cell. -/
theorem productReadout_not_wholeRecord {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : Decomp ℝ n ι} (h : WholeRecord D) (hn : 2 ≤ n) :
    registrations (productReadout n) < registrations (cellOf D h.once) ∧
      ∃ x y : Triple n, cellOf D h.once x ≠ cellOf D h.once y ∧
        productReadout n x = productReadout n y := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlt : (n : ℝ) ^ (2 : ℝ) < (n : ℝ) ^ ((9 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
  have hge := (h.cells_ge (by omega)).2
  have hcard : n ^ 2 < Fintype.card ι := by
    rw [h.registrations_eq] at hge
    have : ((n ^ 2 : ℕ) : ℝ) < Fintype.card ι := by
      push_cast
      rw [← Real.rpow_natCast]
      push_cast
      linarith
    exact_mod_cast this
  refine ⟨by rw [productReadout_registrations, h.registrations_eq]; exact hcard, ?_⟩
  -- One history from each term; two terms land in one output cell.
  let rep : ι → Triple n := fun t => (h.covers t).choose
  have hrep : ∀ t, cellOf D h.once (rep t) = t := fun t => by
    have h1 := (h.covers t).choose_spec
    have h2 : rep t ∈ fibre (cellOf D h.once) t := by rw [fibre_cellOf]; exact h1
    exact mem_fibre.1 h2
  have hlt' : Fintype.card (Fin n × Fin n) < Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]; exact hcard
  obtain ⟨t, t', htt, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t => productReadout n (rep t)) hlt'
  exact ⟨rep t, rep t', by rw [hrep, hrep]; exact htt, he⟩

end Record

/-! ## Heat per collapse -/

section Heat

variable {n : ℕ} {s : Finset Nat.Primes}

/-- **THEOREM** (heat into a record of `|R|` states). Absorbing the uniform label of the
triple-coupled whole into a record of `|R|` states costs every second-law process at least
`k_B T (3 ln n − ln |R|)`, whatever the record held. -/
theorem TripleCoupling.absorb_heat_ge_card [NeZero n] (T : TripleCoupling n s) {bath : ThermalBath}
    {R : Type*} [Fintype R] [DecidableEq R]
    (J : ProbDist (R × Set.range (modeLabel s T.mode))) (absorb : R × _ → R) (slot)
    (proc : ThermodynamicProcess (Ω := R × Set.range (modeLabel s T.mode)) bath)
    (hJ : sndDist J = labelDist s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty))
    (hinit : proc.initial = J)
    (hfinal : proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot)) :
    bath.kT * (3 * Real.log (n : ℝ) - Real.log (Fintype.card R : ℝ)) ≤ proc.heat := by
  have h := absorb_heat_ge_label J absorb slot proc hinit hfinal
  rwa [hJ, ← labelInfo, T.labelInfo_uniform] at h

theorem bestTicks_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bestTicks ℝ n := by
  have hR := separatedRank_pos ℝ hn
  unfold bestTicks
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem log_bestTicks {n : ℕ} (hn : 1 ≤ n) :
    Real.log (bestTicks ℝ n) =
      3 * Real.log (n : ℝ) - Real.log (Whole.separatedRank ℝ n : ℝ) := by
  have hR := separatedRank_pos ℝ hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold bestTicks
  rw [Real.log_div (by positivity) hR.ne', Real.log_pow]
  push_cast; ring

/-- **THEOREM** (the record of the cheapest whole). Let the record have one state per term of a
whole over `ℝ` with `R(n)` terms (`exists_rankOptimal`). Absorbing the uniform triple label into it
costs at least `k_B T ln (n³ / R(n))`, and for every `ε > 0` there is `C > 0` with
`ln (n³ / R(n)) ≥ (3/4 − ε) ln n − ln C`; also `ln (n³ / R(n)) ≤ (3/4) ln n`. -/
theorem rankRecord_heat_ge [NeZero n] (T : TripleCoupling n s) {bath : ThermalBath}
    {ι : Type} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = Whole.separatedRank ℝ n)
    (J : ProbDist (ι × Set.range (modeLabel s T.mode))) (absorb : ι × _ → ι) (slot)
    (proc : ThermodynamicProcess (Ω := ι × Set.range (modeLabel s T.mode)) bath)
    (hJ : sndDist J = labelDist s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty))
    (hinit : proc.initial = J)
    (hfinal : proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot)) :
    bath.kT * Real.log (bestTicks ℝ n) ≤ proc.heat ∧
      Real.log (bestTicks ℝ n) ≤ (3 / 4) * Real.log (n : ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        (3 / 4 - ε) * Real.log (n : ℝ) - Real.log C ≤ Real.log (bestTicks ℝ n) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := bestTicks_pos hn
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · have h := T.absorb_heat_ge_card J absorb slot proc hJ hinit hfinal
    rwa [hcard, ← log_bestTicks hn] at h
  · have h := (bestTicks_real_bounds).1 n hn
    have := Real.log_le_log hpos h
    rwa [Real.log_rpow hn0] at this
  · obtain ⟨C, hC, hb⟩ := (bestTicks_real_bounds).2 ε hε
    refine ⟨C, hC, ?_⟩
    have h := hb n hn
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_div (Real.rpow_pos_of_pos hn0 _).ne' hC.ne', Real.log_rpow hn0] at this

/-- **THEOREM** (the exponent of the forced heat). `ln (n³ / R(n)) / ln n → 3/4`: the forced heat
per collapse into the record of the cheapest whole over `ℝ` is `k_B T (3/4 + o(1)) ln n`. -/
theorem log_bestTicks_div_log_tendsto :
    Tendsto (fun n : ℕ => Real.log (bestTicks ℝ n) / Real.log (n : ℝ)) atTop (𝓝 (3 / 4)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set ε := (3 / 4 - a) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    obtain ⟨C, hC, hb⟩ := (bestTicks_real_bounds).2 ε hε
    filter_upwards [eventually_ge_atTop 1,
      hlog.eventually (eventually_gt_atTop (max (|Real.log C| / ε) 1))] with n hn hL
    have hL1 : 1 < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL
    have hL0 : 0 < Real.log (n : ℝ) := by linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hlow : (3 / 4 - ε) * Real.log (n : ℝ) - Real.log C ≤ Real.log (bestTicks ℝ n) := by
      have := Real.log_le_log (by positivity) (hb n hn)
      rwa [Real.log_div (Real.rpow_pos_of_pos hn0 _).ne' hC.ne', Real.log_rpow hn0] at this
    have hCε : Real.log C < ε * Real.log (n : ℝ) := by
      have h1 : |Real.log C| / ε < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL
      rw [div_lt_iff₀ hε] at h1
      linarith [le_abs_self (Real.log C)]
    rw [lt_div_iff₀ hL0]
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h := Real.log_le_log (bestTicks_pos hn1) ((bestTicks_real_bounds).1 n hn1)
    rw [Real.log_rpow hn0] at h
    rw [div_lt_iff₀ hL0]
    nlinarith

/-- **THEOREM** (free `ω`). Under `MatMulExponent ω`, `ln (n³ / R(n)) / ln n → 3 − ω`. The library
discharges `MatMulExponent` only at `ω = 9/4` (`matMulExponent_iff`). -/
theorem log_bestTicks_tendsto_of_matMulExponent {ω : ℝ} (hω : MatMulExponent ω) :
    Tendsto (fun n : ℕ => Real.log (bestTicks ℝ n) / Real.log (n : ℝ)) atTop (𝓝 (3 - ω)) := by
  rw [matMulExponent_iff.1 hω]
  convert log_bestTicks_div_log_tendsto using 2
  norm_num

/-- **THEOREM** (the product record's heat). Absorbing the uniform triple label into the `n²` cells
of the product readout costs at least `k_B T ln n`. -/
theorem productRecord_heat_ge [NeZero n] (T : TripleCoupling n s) {bath : ThermalBath}
    (J : ProbDist ((Fin n × Fin n) × Set.range (modeLabel s T.mode)))
    (absorb : (Fin n × Fin n) × _ → Fin n × Fin n) (slot)
    (proc : ThermodynamicProcess (Ω := (Fin n × Fin n) × Set.range (modeLabel s T.mode)) bath)
    (hJ : sndDist J = labelDist s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty))
    (hinit : proc.initial = J)
    (hfinal : proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot)) :
    bath.kT * Real.log (n : ℝ) ≤ proc.heat := by
  have h := T.absorb_heat_ge_card J absorb slot proc hJ hinit hfinal
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.log_mul] at h
  · linarith
  all_goals exact_mod_cast NeZero.ne n

/-- **THEOREM** (the product record is forced to pay more). For `n ≥ 2`, the forced heat per
collapse into the record of the cheapest whole, `k_B T ln (n³ / R(n))`, is below the product
record's `k_B T ln n`. -/
theorem rankRecord_floor_lt_product (hn : 2 ≤ n) :
    Real.log (bestTicks ℝ n) < Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h := Real.log_le_log (bestTicks_pos hn1) ((bestTicks_real_bounds).1 n hn1)
  rw [Real.log_rpow hn0] at h
  linarith

end Heat

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.decomp_separated
#print axioms Unification.RegistrationCore.separated_decomp
#print axioms Unification.RegistrationCore.separatedRank_le_card
#print axioms Unification.RegistrationCore.exists_rankOptimal
#print axioms Unification.RegistrationCore.UniformCover.wholeRecord
#print axioms Unification.RegistrationCore.WholeRecord.registrations_eq
#print axioms Unification.RegistrationCore.WholeRecord.cells_ge
#print axioms Unification.RegistrationCore.productReadout_not_wholeRecord
#print axioms Unification.RegistrationCore.TripleCoupling.absorb_heat_ge_card
#print axioms Unification.RegistrationCore.rankRecord_heat_ge
#print axioms Unification.RegistrationCore.log_bestTicks_div_log_tendsto
#print axioms Unification.RegistrationCore.log_bestTicks_tendsto_of_matMulExponent
#print axioms Unification.RegistrationCore.productRecord_heat_ge
#print axioms Unification.RegistrationCore.rankRecord_floor_lt_product
