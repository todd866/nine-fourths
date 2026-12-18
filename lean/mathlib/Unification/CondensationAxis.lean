import Unification.Primes
import Unification.Folds
import Unification.PrimeOrbitStates
import Unification.CriticalClockSectors
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# The condensation axis of the prime system

The prime system has one level `log n` for every `n ≥ 1`; the level of `n` is the sum of the prime
levels `log p` given by its factorisation (`Primes.gasEnergy_factorization`). Its partition
function is `Z(β) = Σ n^{-β}`. Written at a complex point `s = β + i t`, the real coordinate `β`
weights the levels (the measurement axis) and the imaginary coordinate `t` rotates them (the
resonance axis).

**THEOREMS.**

*Partition function.*
* `partition_summable_iff`: `Σ n^{-β}` converges exactly when `β > 1`.
* `partition_eq_zeta`: there it equals `ζ(β)`.
* `partition_residue`, `partition_tendsto_atTop`: `(β − 1) Z(β) → 1` and `Z(β) → ∞` as `β → 1⁺`.
* `zeta_weight_rotation`: for `β > 1`, `ζ(β + i t) = Σ n^{-β} e^{-i t log n}`.
* `phase_factorisation`: the phase `t log n` of level `n` is the integer combination of the prime
  phases `TimeInfiniteD.primeFlow t p` given by the factorisation of `n`.
* `rotation_factorisation`: the same for the complex phase factors `e^{-i t log n}`.

*Factorisation is valid exactly on the cold side.*
* `mode_summable_iff`: one prime oscillator (occupation numbers `k`, weights `p^{-kβ}`) has a
  convergent partition function exactly when `β > 0`; it is then `(1 − p^{-β})⁻¹`.
* `partial_products_unbounded`: for `0 < β ≤ 1` the partial products over primes are unbounded.
* `euler_multipliable_iff`: for `β > 0`, the product of the single-mode partition functions
  converges exactly when `β > 1`, and then to `Z(β) = ζ(β)` (`cold_split`).
* `splits_iff`: for every real `β`, the whole splits into independent prime oscillators (each mode
  summable, the product over primes convergent) exactly when `β > 1`.

*The mirror of the measurement axis.*
* `mirror_completed`: Mathlib's functional equation `Λ(1 − s) = Λ(s)`.
* `mirror_fixed_iff`: the thermal map `β ↦ 1 − β` fixes exactly `β = 1/2`.
* `zero_mirror`, `zero_reflect`: a zero in the strip `0 < β < 1` has mirror zeros at `1 − ρ`
  and `1 − ρ̄`; `1 − ρ̄` has the same resonance coordinate and the mirrored thermal one.
* `zero_hot`: every zero of `ζ` has `β < 1`.
* `nontrivial_zero_strip`: every nontrivial zero has `0 < β < 1`.
* `nontrivial_zero_no_split`: at the thermal coordinate of every nontrivial zero the product over
  primes does not converge.
* `rh_zero_on_mirror_line` (with `RiemannHypothesis` as a named hypothesis, never proved): every
  nontrivial zero then sits on the fixed line of the mirror, `β = 1/2`, on the hot side.

*Equilibrium on the levels.*
* `gibbs_exists_iff`, `gibbs_unique`, `gibbs_eq`: a normalised Gibbs distribution on the levels
  (weights in the ratio `n^{-β}`) exists exactly when `β > 1`; it is unique and equals `n^{-β}/ζ(β)`.
* `gibbs_divisible`, `gibbs_independent`: under it, the event "`d` divides the level" has weight
  `d^{-β}`, and these events for coprime `d`, `e` are independent; for prime powers of distinct
  primes this is the independence of the two prime oscillators.
* `gibbs_dyadic`, `gibbsTail`: the dyadic tail weights of the Gibbs distribution are `(2^{-β})^k`,
  the Bost–Connes tail law that `CriticalClockSectors.KMSTail` takes as its input.

**READING** (not proved here). The first fold is the first axis of condensation: `β` is the
measurement axis, `t` the reversible resonance axis. The primes as separate parts (the second fold)
exist only where the product over primes converges, `β > 1`. The zeros lie where it does not; under
RH they lie on the line the mirror fixes.

**CITED MATHEMATICS** (not formalised here). Bost and Connes (Selecta Math. 1, 1995): the
`C*`-dynamical system with partition function `ζ(β)` has a unique KMS state for `0 < β ≤ 1`; for
`β > 1` the extremal KMS states are the Gibbs states twisted by `Ẑ*`, so the symmetry group `Ẑ*`
acts freely on them. The type-I Gibbs part of that statement is `gibbs_exists_iff` here.
-/

namespace Unification.CondensationAxis

open Unification.Primes Filter Complex
open scoped Topology BigOperators ComplexConjugate

/-! ## 1. The partition function -/

/-- **THEOREM.** The partition function `Σ_{n ≥ 1} e^{-β log n}` converges exactly when `β > 1`. -/
theorem partition_summable_iff (β : ℝ) : Summable (boltzmannWeight β) ↔ 1 < β := by
  have h : boltzmannWeight β = fun n : ℕ+ => (fun m : ℕ => ((m : ℝ) ^ β)⁻¹) n := by
    funext n
    rw [boltzmannWeight_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [h, summable_pnat_iff_summable_succ (f := fun m : ℕ => ((m : ℝ) ^ β)⁻¹),
    summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ β)⁻¹) 1]
  exact Real.summable_nat_rpow_inv

/-- **THEOREM.** On the cold side the partition function is `ζ(β)`. -/
theorem partition_eq_zeta {β : ℝ} (hβ : 1 < β) : (gasPartition β : ℂ) = riemannZeta β :=
  ofReal_gasPartition_eq_riemannZeta hβ

private theorem ofReal_tendsto_punctured :
    Tendsto (fun β : ℝ => (β : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · simpa [Set.mem_compl_iff, Complex.ofReal_eq_one] using (ne_of_gt (Set.mem_Ioi.mp hx))

/-- **THEOREM** (the limiting temperature). `(β − 1) Z(β) → 1` as `β → 1⁺`. -/
theorem partition_residue :
    Tendsto (fun β : ℝ => (β - 1) * gasPartition β) (𝓝[>] 1) (𝓝 1) := by
  have h := riemannZeta_residue_one.comp ofReal_tendsto_punctured
  have hre := (Complex.continuous_re.tendsto _).comp h
  simp only [Complex.one_re] at hre
  refine hre.congr' (eventually_nhdsWithin_of_forall fun β hβ => ?_)
  simp only [Function.comp_apply]
  rw [← partition_eq_zeta (Set.mem_Ioi.mp hβ), ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **THEOREM** (the limiting temperature). The partition function diverges as `β → 1⁺`. -/
theorem partition_tendsto_atTop : Tendsto gasPartition (𝓝[>] 1) atTop := by
  have hinv : Tendsto (fun β : ℝ => (β - 1)⁻¹) (𝓝[>] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun β : ℝ => β - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => Set.mem_Ioi.mpr (sub_pos.mpr hx)
  refine (partition_residue.pos_mul_atTop one_pos hinv).congr' ?_
  refine eventually_nhdsWithin_of_forall fun β hβ => ?_
  have : (β - 1) ≠ 0 := (sub_pos.mpr hβ).ne'
  field_simp

/-- **THEOREM** (weight and rotation). For `β > 1`, `ζ(β + i t)` is the sum over levels of the
thermal weight `e^{-β log n}` times the phase factor `e^{-i t log n}`. -/
theorem zeta_weight_rotation {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    riemannZeta (β + t * I) =
      ∑' n : ℕ+, (boltzmannWeight β n : ℂ) * PrimeOrbitStates.rotation t n := by
  have hs : 1 < ((β : ℂ) + t * I).re := by simpa using hβ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← (Equiv.pnatEquivNat.symm).tsum_eq]
  congr 1
  funext n
  rw [boltzmannWeight, gasEnergy_factorization, PrimeOrbitStates.rotation]
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : Complex.log ((n : ℂ) + 1) = (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hn.le]
    push_cast
    rfl
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.cpow_def_of_ne_zero hne, hlog, one_div, ← Complex.exp_neg,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **THEOREM** (the phase of a level is a combination tone). On the circle of phases, the phase
`t log n` of level `n` is the sum over primes of `v_p(n)` copies of the prime phase
`primeFlow t p`. -/
theorem phase_factorisation (t : ℝ) (n : ℕ+) :
    ((t * Real.log (n : ℕ) : ℝ) : TimeInfiniteD.Phase) =
      (primeFactorization n).sum fun p e => e • TimeInfiniteD.primeFlow t p := by
  rw [← gasEnergy_factorization n, gasEnergy, Finsupp.mul_sum]
  let φ : ℝ →+ TimeInfiniteD.Phase := QuotientAddGroup.mk' _
  change φ _ = _
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun p _ => ?_
  change φ _ = _ • φ _
  rw [← map_nsmul, nsmul_eq_mul, modeEnergy]
  ring_nf

/-- **THEOREM** (the complex phase factor factorises). `e^{-i t log n} = Π_p (e^{-i t log p})^{v_p(n)}`. -/
theorem rotation_factorisation (t : ℝ) (n : ℕ+) :
    PrimeOrbitStates.rotation t n =
      (primeFactorization n).prod fun p e => PrimeOrbitStates.rotation t p.val ^ e := by
  have h1 : PrimeOrbitStates.rotation t n =
      Complex.exp ((-(t * gasEnergy (primeFactorization n)) : ℝ) * I) := by
    rw [gasEnergy_factorization]; rfl
  rw [h1, gasEnergy, Finsupp.prod, Finsupp.sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [PrimeOrbitStates.rotation, ← Complex.exp_nat_mul]
  congr 1
  simp only [modeEnergy]
  push_cast
  ring

/-! ## 2. Factorisation is valid exactly on the cold side -/

/-- The weight of occupation number `k` of the oscillator of prime `p`: `e^{-β k log p}`. -/
noncomputable def occupation (β : ℝ) (p : Nat.Primes) (k : ℕ) : ℝ :=
  Real.exp (-β * ((k : ℝ) * modeEnergy p))

theorem modePartition_eq_tsum (β : ℝ) (p : Nat.Primes) :
    modePartition β p = ∑' k, occupation β p k := rfl

/-- **THEOREM.** One prime oscillator has a convergent partition function exactly when `β > 0`.
Its value there is the geometric sum `(1 − p^{-β})⁻¹`, proved as `Primes.modePartition_eq`. -/
theorem mode_summable_iff (β : ℝ) (p : Nat.Primes) : Summable (occupation β p) ↔ 0 < β := by
  refine ⟨fun h => ?_, fun h => summable_modeBoltzmann h p⟩
  by_contra hβ
  push Not at hβ
  obtain ⟨k, hk⟩ := (h.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  have hE : 0 ≤ (k : ℝ) * modeEnergy p := mul_nonneg (Nat.cast_nonneg _) (modeEnergy_pos p).le
  have : 1 ≤ occupation β p k := Real.one_le_exp (by nlinarith)
  linarith

private theorem one_add_sum_le_prod {s : Finset Nat.Primes} {x : Nat.Primes → ℝ}
    (hx : ∀ p, 0 ≤ x p) : 1 + ∑ p ∈ s, x p ≤ ∏ p ∈ s, (1 + x p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg fun p _ => hx p
    nlinarith [hx a]

private theorem one_add_le_modePartition {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) :
    1 + (p.val : ℝ) ^ (-β) ≤ modePartition β p := by
  rw [modePartition_eq hβ p]
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_gt : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hr0 : 0 ≤ (p.val : ℝ) ^ (-β) := Real.rpow_nonneg hp_pos.le _
  have hr1 : (p.val : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt hβ)
  rw [le_inv_comm₀ (by linarith) (by linarith)]
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- **THEOREM.** For `0 < β ≤ 1` the partial products of the single-mode partition functions over
finite sets of primes are unbounded. -/
theorem partial_products_unbounded {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ¬ BddAbove (Set.range fun s : Finset Nat.Primes => ∏ p ∈ s, modePartition β p) := by
  rintro ⟨C, hC⟩
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := C) (fun p => by positivity) fun s => ?_
  have hpow : ∀ p : Nat.Primes, (1 / p : ℝ) ≤ (p.val : ℝ) ^ (-β) := by
    intro p
    have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_lt.le
    calc (1 / p : ℝ) = (p.val : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hnn : ∀ p : Nat.Primes, 0 ≤ (p.val : ℝ) ^ (-β) := fun p =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∑ p ∈ s, (1 / p : ℝ) ≤ ∑ p ∈ s, (p.val : ℝ) ^ (-β) := Finset.sum_le_sum fun p _ => hpow p
    _ ≤ ∏ p ∈ s, (1 + (p.val : ℝ) ^ (-β)) := by linarith [one_add_sum_le_prod (s := s) hnn]
    _ ≤ ∏ p ∈ s, modePartition β p :=
        Finset.prod_le_prod₀ (fun p _ => by linarith [hnn p]) fun p _ =>
          one_add_le_modePartition hβ0 p
    _ ≤ C := hC ⟨s, rfl⟩

private theorem prod_mono_of_one_le {f : Nat.Primes → ℝ} (hf : ∀ p, 1 ≤ f p)
    {s t : Finset Nat.Primes} (h : s ⊆ t) : ∏ p ∈ s, f p ≤ ∏ p ∈ t, f p := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ p ∈ t \ s, f p := by
    simpa using Finset.prod_le_prod₀ (s := t \ s) (fun _ _ => zero_le_one) fun p _ => hf p
  have h0 : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p _ => by linarith [hf p]
  nlinarith

/-- **THEOREM** (the product over primes converges exactly on the cold side). For `β > 0`, the
product of the single-mode partition functions converges exactly when `β > 1`. -/
theorem euler_multipliable_iff {β : ℝ} (hβ : 0 < β) :
    Multipliable (modePartition β) ↔ 1 < β := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨_, gasPartition_hasProd h⟩⟩
  by_contra h1
  apply partial_products_unbounded hβ (not_lt.mp h1)
  refine ⟨a + 1, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht, hst⟩ :=
    ((ha.eventually (gt_mem_nhds (lt_add_one a))).and (eventually_ge_atTop s)).exists
  exact (prod_mono_of_one_le (fun p => (modePartition_gt_one hβ p).le) hst).trans ht.le

/-- **THEOREM.** On the cold side the product of the single-mode partition functions converges to
the partition function of the whole, `Z(β) = ζ(β)`. -/
theorem cold_split {β : ℝ} (hβ : 1 < β) :
    HasProd (modePartition β) (gasPartition β) ∧ (gasPartition β : ℂ) = riemannZeta β :=
  ⟨gasPartition_hasProd hβ, partition_eq_zeta hβ⟩

/-- **THEOREM** (the whole splits into independent prime oscillators exactly when `β > 1`). For
every real `β`: every single prime oscillator has a convergent partition function and the product
of these over all primes converges, exactly when `β > 1`. -/
theorem splits_iff (β : ℝ) :
    ((∀ p, Summable (occupation β p)) ∧ Multipliable (modePartition β)) ↔ 1 < β := by
  constructor
  · rintro ⟨hm, hp⟩
    have hβ : 0 < β := (mode_summable_iff β ⟨2, Nat.prime_two⟩).mp (hm _)
    exact (euler_multipliable_iff hβ).mp hp
  · intro h
    have hβ : 0 < β := by linarith
    exact ⟨fun p => (mode_summable_iff β p).mpr hβ, (euler_multipliable_iff hβ).mpr h⟩

/-! ## 3. The mirror of the measurement axis -/

/-- **THEOREM** (Mathlib's functional equation). The completed zeta function is invariant under
`s ↦ 1 − s`. -/
theorem mirror_completed (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- **THEOREM.** The mirror acts on the thermal coordinate as `β ↦ 1 − β`. -/
theorem mirror_thermal (s : ℂ) : (1 - s).re = 1 - s.re := by simp

/-- **THEOREM.** The thermal mirror `β ↦ 1 − β` fixes exactly `β = 1/2`. -/
theorem mirror_fixed_iff (β : ℝ) : 1 - β = β ↔ β = 1 / 2 := by
  constructor <;> intro h <;> linarith

/-- **THEOREM.** Every zero of `ζ` lies on the hot side, `β < 1`. -/
theorem zero_hot {ρ : ℂ} (hz : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz

private theorem ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ n : ℕ, s ≠ -n := by
  intro n h
  have : s.re = -(n : ℝ) := by rw [h]; simp
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **THEOREM** (zeros come in mirror pairs). A zero in the strip `0 < β < 1` has a mirror zero at
`1 − ρ`. -/
theorem zero_mirror {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  have hne1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
  rw [riemannZeta_one_sub (ne_neg_nat_of_re_pos h0) hne1, hz, mul_zero]

/-- **THEOREM** (reflection in the mirror line). A zero in the strip `0 < β < 1` has a zero at
`1 − ρ̄`: same resonance coordinate, thermal coordinate `1 − β`. -/
theorem zero_reflect {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - conj ρ) = 0 ∧ (1 - conj ρ).re = 1 - ρ.re ∧ (1 - conj ρ).im = ρ.im := by
  refine ⟨?_, by simp, by simp⟩
  have hc : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
  exact zero_mirror hc (by simpa using h0) (by simpa using h1)

/-- **THEOREM.** Every nontrivial zero of `ζ` lies in the open strip `0 < β < 1`. -/
theorem nontrivial_zero_strip {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) : 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, zero_hot hz⟩
  by_contra hneg
  push Not at hneg
  set s := 1 - ρ with hs_def
  have hρ : ρ = 1 - s := by rw [hs_def]; ring
  have hsre : 1 ≤ s.re := by rw [hs_def]; simp; linarith
  have hs1 : s ≠ 1 := by
    intro h
    have : ρ = 0 := by rw [hρ, h]; ring
    rw [this, riemannZeta_zero] at hz
    norm_num at hz
  have hsn : ∀ n : ℕ, s ≠ -n := ne_neg_nat_of_re_pos (by linarith)
  have hfe := riemannZeta_one_sub hsn hs1
  rw [← hρ, hz] at hfe
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h.1
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsn
  have hZ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hcos : Complex.cos (Real.pi * s / 2) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact absurd h hpow
        · exact absurd h hG
      · exact h
    · exact absurd h hZ
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsk : s = 2 * k + 1 := by
    have := hk
    field_simp at this
    linear_combination this
  have hk0 : 0 ≤ k := by
    have : s.re = 2 * k + 1 := by rw [hsk]; simp
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  rcases m with _ | m
  · apply hs1; rw [hsk]; simp
  · apply htriv
    refine ⟨m, ?_⟩
    rw [hρ, hsk]
    push_cast
    ring

/-- **THEOREM** (the zeros are where the primes do not split). At the thermal coordinate of every
nontrivial zero of `ζ`, the product over primes of the single-mode partition functions does not
converge. -/
theorem nontrivial_zero_no_split {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) : ¬ Multipliable (modePartition ρ.re) := by
  obtain ⟨h0, h1⟩ := nontrivial_zero_strip hz htriv
  rw [euler_multipliable_iff h0]
  exact not_lt.mpr h1.le

/-- **CONDITIONAL THEOREM** (with Mathlib's `RiemannHypothesis` as a named hypothesis). Every
nontrivial zero then has thermal coordinate `1/2`, the fixed point of the mirror, on the hot side
where the product over primes does not converge. -/
theorem rh_zero_on_mirror_line (hRH : RiemannHypothesis) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) :
    ρ.re = 1 / 2 ∧ 1 - ρ.re = ρ.re ∧ ¬ Multipliable (modePartition ρ.re) := by
  have hne1 : ρ ≠ 1 := fun h => by have := zero_hot hz; rw [h] at this; simp at this
  have hre := hRH ρ hz htriv hne1
  exact ⟨hre, (mirror_fixed_iff _).mpr hre, nontrivial_zero_no_split hz htriv⟩

/-! ## 4. Equilibrium on the levels -/

/-- A normalised Gibbs distribution on the levels `log n` at inverse temperature `β`: nonnegative
weights summing to `1`, in the ratio `P m · m^β = P n · n^β`. -/
def IsGibbs (β : ℝ) (P : ℕ+ → ℝ) : Prop :=
  (∀ n, 0 ≤ P n) ∧ HasSum P 1 ∧ ∀ m n : ℕ+, P m * (m : ℝ) ^ β = P n * (n : ℝ) ^ β

private theorem gibbs_form {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (n : ℕ+) :
    P n = P 1 * boltzmannWeight β n := by
  have h := hP.2.2 n 1
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rw [boltzmannWeight_eq_rpow, Real.rpow_neg hn.le]
  simp only [PNat.one_coe, Nat.cast_one, Real.one_rpow, mul_one] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn β).ne', mul_one]

/-- **THEOREM.** On the cold side the Gibbs distribution is `n^{-β} / ζ(β)`. -/
theorem gibbs_eq {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β) (n : ℕ+) :
    P n = boltzmannWeight β n / gasPartition β := by
  have hsum : HasSum P (P 1 * gasPartition β) := by
    have := (summable_boltzmannWeight hβ).hasSum.mul_left (P 1)
    convert this using 1
    · exact funext (gibbs_form hP)
    · rfl
  have hc : P 1 * gasPartition β = 1 := hsum.unique hP.2.1
  have hZ : 0 < gasPartition β := lt_trans one_pos (gasPartition_gt_one hβ)
  rw [gibbs_form hP n, eq_div_iff hZ.ne', mul_comm (P 1), mul_assoc, hc, mul_one]

/-- **THEOREM.** A normalised Gibbs distribution on the levels exists exactly when `β > 1`. -/
theorem gibbs_exists_iff (β : ℝ) : (∃ P, IsGibbs β P) ↔ 1 < β := by
  constructor
  · rintro ⟨P, hP⟩
    have hP1 : P 1 ≠ 0 := by
      intro h0
      have : P = 0 := funext fun n => by rw [gibbs_form hP n, h0, zero_mul]; rfl
      have h := hP.2.1
      rw [this] at h
      exact zero_ne_one (hasSum_zero.unique h)
    have hs : Summable fun n => P 1 * boltzmannWeight β n :=
      hP.2.1.summable.congr (gibbs_form hP)
    exact (partition_summable_iff β).mp ((summable_mul_left_iff hP1).mp hs)
  · intro hβ
    have hZ : 0 < gasPartition β := lt_trans one_pos (gasPartition_gt_one hβ)
    refine ⟨fun n => boltzmannWeight β n / gasPartition β, fun n => ?_, ?_, fun m n => ?_⟩
    · exact div_nonneg (Real.exp_nonneg _) hZ.le
    · have := (summable_boltzmannWeight hβ).hasSum.div_const (gasPartition β)
      rwa [← gasPartition, div_self hZ.ne'] at this
    · have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      dsimp only
      rw [boltzmannWeight_eq_rpow, boltzmannWeight_eq_rpow, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← Real.rpow_add hm, ← Real.rpow_add hn]
      simp

/-- **THEOREM.** The Gibbs distribution is unique. -/
theorem gibbs_unique {β : ℝ} {P Q : ℕ+ → ℝ} (hP : IsGibbs β P) (hQ : IsGibbs β Q) : P = Q := by
  have hβ := (gibbs_exists_iff β).mp ⟨P, hP⟩
  funext n
  rw [gibbs_eq hP hβ, gibbs_eq hQ hβ]

/-- **THEOREM.** Under the Gibbs distribution, the levels divisible by `d` carry weight `d^{-β}`. -/
theorem gibbs_divisible {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β) (d : ℕ+) :
    ∑' n : ℕ+, (if (d : ℕ) ∣ n then P n else 0) = (d : ℝ) ^ (-β) := by
  classical
  have hZ : 0 < gasPartition β := lt_trans one_pos (gasPartition_gt_one hβ)
  have hinj : Function.Injective fun m : ℕ+ => d * m := fun a b h => mul_left_cancel h
  rw [← hinj.tsum_eq]
  · have hterm : ∀ m : ℕ+, (if (d : ℕ) ∣ (d * m : ℕ+) then P (d * m) else 0) =
        (d : ℝ) ^ (-β) * (boltzmannWeight β m / gasPartition β) := by
      intro m
      simp only [PNat.mul_coe, Nat.dvd_mul_right, ↓reduceIte]
      rw [gibbs_eq hP hβ, boltzmannWeight_mul, boltzmannWeight_eq_rpow β d,
        mul_div_assoc]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_div_const, ← gasPartition, div_self hZ.ne', mul_one]
  · intro n hn
    by_contra hnr
    apply hn
    simp only [ite_eq_right_iff]
    rintro ⟨k, hk⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; exact absurd hk n.ne_zero
      · exact h
    exact absurd ⟨⟨k, hk0⟩, PNat.eq (by rw [hk]; exact PNat.mul_coe d ⟨k, hk0⟩)⟩ hnr

/-- **THEOREM** (divisibility by coprime numbers is independent). For coprime `d` and `e`, the
weight of "`d` and `e` both divide the level" is the product of the weights of "`d` divides" and
"`e` divides". With `d = p^a` and `e = q^b` for distinct primes, the joint tail of the two
exponents factorises: the oscillators of `p` and `q` are independent under the cold-side state. -/
theorem gibbs_independent {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β) (d e : ℕ+)
    (hde : Nat.Coprime d e) :
    ∑' n : ℕ+, (if (d : ℕ) ∣ n ∧ (e : ℕ) ∣ n then P n else 0) =
      (∑' n : ℕ+, if (d : ℕ) ∣ n then P n else 0) *
        ∑' n : ℕ+, if (e : ℕ) ∣ n then P n else 0 := by
  classical
  have hiff : ∀ n : ℕ+, ((d : ℕ) ∣ n ∧ (e : ℕ) ∣ n) ↔ ((d * e : ℕ+) : ℕ) ∣ n := fun n =>
    ⟨fun h => by simpa using hde.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(Dvd.intro _ rfl).trans (by simpa using h),
        (Dvd.intro_left _ rfl).trans (by simpa using h)⟩⟩
  simp_rw [hiff]
  rw [gibbs_divisible hP hβ, gibbs_divisible hP hβ, gibbs_divisible hP hβ, PNat.mul_coe,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- **THEOREM.** Under the cold-side Gibbs distribution, the levels divisible by `2^k` carry weight
`(2^{-β})^k`. -/
theorem gibbs_dyadic {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β) (k : ℕ) :
    ∑' n : ℕ+, (if ((2 ^ k : ℕ+) : ℕ) ∣ n then P n else 0) = CriticalClockSectors.ratio β ^ k := by
  rw [gibbs_divisible hP hβ, CriticalClockSectors.ratio, ← Real.exp_nat_mul]
  have h2 : (0 : ℝ) < 2 := two_pos
  simp only [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, Real.rpow_def_of_pos h2]
  congr 1
  ring

/-- **THEOREM** (the cold-side Gibbs state satisfies the Bost–Connes tail law). The weights of the
nested events "`2^k` divides the level" form a `CriticalClockSectors.KMSTail`: `φ(P₀) = 1` and
`φ(Pₖ₊₁) = 2^{-β} φ(Pₖ)`. -/
noncomputable def gibbsTail {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β) :
    CriticalClockSectors.KMSTail β where
  tail k := ∑' n : ℕ+, if ((2 ^ k : ℕ+) : ℕ) ∣ n then P n else 0
  normalized := by rw [gibbs_dyadic hP hβ, pow_zero]
  step k := by rw [gibbs_dyadic hP hβ, gibbs_dyadic hP hβ, pow_succ, mul_comm]

end Unification.CondensationAxis

#print axioms Unification.CondensationAxis.partition_summable_iff
#print axioms Unification.CondensationAxis.partition_tendsto_atTop
#print axioms Unification.CondensationAxis.zeta_weight_rotation
#print axioms Unification.CondensationAxis.phase_factorisation
#print axioms Unification.CondensationAxis.rotation_factorisation
#print axioms Unification.CondensationAxis.mode_summable_iff
#print axioms Unification.CondensationAxis.euler_multipliable_iff
#print axioms Unification.CondensationAxis.splits_iff
#print axioms Unification.CondensationAxis.mirror_fixed_iff
#print axioms Unification.CondensationAxis.zero_reflect
#print axioms Unification.CondensationAxis.nontrivial_zero_strip
#print axioms Unification.CondensationAxis.nontrivial_zero_no_split
#print axioms Unification.CondensationAxis.rh_zero_on_mirror_line
#print axioms Unification.CondensationAxis.gibbs_exists_iff
#print axioms Unification.CondensationAxis.gibbs_unique
#print axioms Unification.CondensationAxis.gibbs_independent
#print axioms Unification.CondensationAxis.gibbsTail
