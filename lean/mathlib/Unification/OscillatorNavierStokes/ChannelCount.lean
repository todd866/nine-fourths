import Unification.OscillatorNavierStokes.EnergyClock
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Counting the bath channels that register a state

In the oscillator whole every resolved wavevector `k` has its own bath, and in the Markov limit that
bath drains the mode at the leak rate `γₖ = ν |k|²` (`Viscosity.viscousRate`, here `leak`). A
*channel clock* counts the channels that fire, each weighted by its leak rate:

    w_C = Σ_{k ∈ S} γₖ,

where `S` is the set of modes that must be registered. This module proves lower bounds on `w_C`
from two facts: Cauchy–Schwarz on a finite set (capacity) and the sparsity of the lattice `ℤ³`
(few lattice points sit at small `|k|`). It also proves two upper bounds that show which
definitions of "active" fail.

## What is proved

* `capacity` (B1): if a finite set `S` of modes carries ℓ¹ amplitude at least `R ≥ 0` and energy at
  most `E > 0`, then `|S| ≥ R² / E`.
* `one_le_waveNormSq`, `card_sub_one_le_sum_waveNormSq` (B2, weak form): every nonzero lattice
  vector has `|k|² ≥ 1`, so `Σ_{k ∈ S} |k|² ≥ |S| − 1`.
* `card_box`, `packing` (B2, lattice packing): at most `(2r + 1)³` lattice points have
  `max_j |kⱼ| ≤ r`, so `Σ_{k ∈ S} |k|² ≥ (r + 1)² (|S| − (2r + 1)³)` for every `r : ℕ`.
* `sum_waveNormSq_ge_pow_five`, `sum_waveNormSq_ge` (B2, the exponent): for every finite
  `S ⊆ ℤ³`, `Σ_{k ∈ S} |k|² ≥ |S|^{5/3} / 50 − 5`.
* `registration_cost_ge` (B3, one state): a finite set of modes that carries ℓ¹ amplitude `R` with
  energy at most `E` has total leak rate `Σ_{k ∈ S} ν |k|² ≥ ν ((R² / E)^{5/3} / 50 − 5)`.
* `channelClock`, `channelClock_ge`: the channel clock of an amplitude profile `a ≥ 0` at relative
  precision `θ ∈ (0, 1)` is the least total leak rate of a finite set of modes that carries a
  fraction `θ` of the ℓ¹ readout `Σₖ aₖ`. If `0 ≤ P ≤ Σₖ aₖ` and every finite energy sum is at most
  `E₀`, it is at least `ν (((θ P)² / E₀)^{5/3} / 50 − 5)`.
* `sum_filter_le_div`, `galerkin_thresholdClock_le`, `thresholdClock_integral_le` (**obstruction
  for a fixed energy threshold**): if "active" means "mode energy at least a fixed `δ > 0`", the
  channel clock is at most `viscousLoss / (2δ)`. Along a Galerkin Navier–Stokes solution, every
  clock rate it dominates has registered time at most `E(0) / (2δ)`. A fixed-threshold channel
  clock is an energy-cost clock with quantum `2δ`, and converges by `EnergyClock`.
* `channelClock_le_truncation`, `galerkinAmplitude`, `galerkin_channelClock_le`,
  `truncated_clock_integral_le` (**no divergence in a fixed truncation**): a profile supported in a
  Galerkin truncation `T` has channel clock at most `ν Σ_{k ∈ T.K} |k|²`, a constant. A clock
  dominated by it registers at most a constant times `t` by time `t`. The divergence needs the
  number of resolved channels to grow without bound: it belongs to the continuum limit.
* `galerkin_channel_energy_le`: along a physical path of the Galerkin whole, the energy hypothesis
  of `channelClock_ge` holds with `E₀` the conserved total energy of shadow plus bath.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Finset Filter MeasureTheory intervalIntegral Unification.Triads
open scoped Topology

/-! ## Leak rates -/

/-- The leak rate `γₖ = ν |k|²` of the bath channel of lattice wavevector `k`. -/
def leak (ν : ℝ) (k : WaveVec) : ℝ := ν * (waveNormSq k : ℝ)

/-- The bath coupling density of the Galerkin whole is the leak rate of its wavevector. -/
theorem viscousRate_eq_leak (ν : ℝ) {T : Truncation} (k : T.K) :
    viscousRate ν k = leak ν k.1 := rfl

theorem waveNormSq_nonneg (k : WaveVec) : 0 ≤ waveNormSq k :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (k j)

theorem mul_self_le_waveNormSq (k : WaveVec) (j : Fin 3) : k j * k j ≤ waveNormSq k :=
  Finset.single_le_sum (f := fun j => k j * k j) (fun j _ => mul_self_nonneg (k j))
    (Finset.mem_univ j)

theorem leak_nonneg {ν : ℝ} (hν : 0 ≤ ν) (k : WaveVec) : 0 ≤ leak ν k :=
  mul_nonneg hν (by exact_mod_cast waveNormSq_nonneg k)

/-- A nonzero lattice wavevector has `|k|² ≥ 1`. -/
theorem one_le_waveNormSq {k : WaveVec} (hk : k ≠ 0) : 1 ≤ waveNormSq k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : 1 ≤ |k j| := Int.one_le_abs hj
  have h2 : 1 ≤ k j * k j := by
    rw [← abs_mul_abs_self]
    nlinarith
  exact h2.trans (mul_self_le_waveNormSq k j)

/-! ## (B1) Capacity -/

/-- **Capacity (B1).** A finite set of modes that carries ℓ¹ amplitude at least `R ≥ 0` with energy
at most `E > 0` has at least `R² / E` elements (Cauchy–Schwarz). -/
theorem capacity {α : Type*} {S : Finset α} {a : α → ℝ} {R E : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ ∑ k ∈ S, a k) (hE0 : 0 < E) (hE : ∑ k ∈ S, a k ^ 2 ≤ E) :
    R ^ 2 / E ≤ S.card := by
  rw [div_le_iff₀ hE0]
  calc R ^ 2 ≤ (∑ k ∈ S, a k) ^ 2 := pow_le_pow_left₀ hR0 hR 2
    _ ≤ S.card * ∑ k ∈ S, a k ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * E := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

/-! ## (B2) Lattice sparsity -/

/-- **(B2), weak form.** At most one element of `S` is the zero wavevector, and every other has
`|k|² ≥ 1`, so `Σ_{k ∈ S} |k|² ≥ |S| − 1`. -/
theorem card_sub_one_le_sum_waveNormSq (S : Finset WaveVec) :
    (S.card : ℝ) - 1 ≤ ∑ k ∈ S, (waveNormSq k : ℝ) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun k : WaveVec => k = 0)
  have hz : (S.filter fun k : WaveVec => k = 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    rw [Finset.mem_filter] at hx hy
    rw [hx.2, hy.2]
  have hsum : ((S.filter fun k : WaveVec => ¬ k = 0).card : ℝ) ≤ ∑ k ∈ S, (waveNormSq k : ℝ) := by
    calc ((S.filter fun k : WaveVec => ¬ k = 0).card : ℝ)
        = ∑ k ∈ S.filter (fun k : WaveVec => ¬ k = 0), (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ S.filter (fun k : WaveVec => ¬ k = 0), (waveNormSq k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact_mod_cast one_le_waveNormSq (Finset.mem_filter.1 hk).2
      _ ≤ ∑ k ∈ S, (waveNormSq k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => by exact_mod_cast waveNormSq_nonneg k
  have hcast : (S.card : ℝ) = (S.filter fun k : WaveVec => k = 0).card +
      (S.filter fun k : WaveVec => ¬ k = 0).card := by exact_mod_cast hsplit.symm
  have hz' : ((S.filter fun k : WaveVec => k = 0).card : ℝ) ≤ 1 := by exact_mod_cast hz
  linarith

/-- The lattice box `max_j |kⱼ| ≤ r`. -/
def box (r : ℕ) : Finset WaveVec := Finset.Icc (fun _ => -(r : ℤ)) (fun _ => (r : ℤ))

/-- The box `max_j |kⱼ| ≤ r` holds `(2r + 1)³` lattice points. -/
theorem card_box (r : ℕ) : (box r).card = (2 * r + 1) ^ 3 := by
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem mem_box {r : ℕ} {k : WaveVec} : k ∈ box r ↔ ∀ j, -(r : ℤ) ≤ k j ∧ k j ≤ r := by
  rw [box, Finset.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- A lattice vector outside the box of radius `r` has `|k|² ≥ (r + 1)²`. -/
theorem sq_le_waveNormSq_of_not_mem_box {r : ℕ} {k : WaveVec} (hk : k ∉ box r) :
    ((r : ℝ) + 1) ^ 2 ≤ waveNormSq k := by
  rw [mem_box] at hk
  push Not at hk
  obtain ⟨j, hj⟩ := hk
  have hsq : ((r : ℤ) + 1) * ((r : ℤ) + 1) ≤ k j * k j := by
    by_cases h : -(r : ℤ) ≤ k j
    · have := hj h
      nlinarith
    · push Not at h
      nlinarith
  have := hsq.trans (mul_self_le_waveNormSq k j)
  have : (((r : ℤ) + 1) * ((r : ℤ) + 1) : ℤ) ≤ waveNormSq k := this
  rw [sq]
  exact_mod_cast this

/-- **Lattice packing (B2).** For every `r : ℕ`, `Σ_{k ∈ S} |k|² ≥ (r + 1)² (|S| − (2r + 1)³)`:
at most `(2r + 1)³` points of `S` lie in the box of radius `r`, and each of the others has
`|k|² ≥ (r + 1)²`. -/
theorem packing (S : Finset WaveVec) (r : ℕ) :
    ((r : ℝ) + 1) ^ 2 * ((S.card : ℝ) - (2 * (r : ℝ) + 1) ^ 3) ≤
      ∑ k ∈ S, (waveNormSq k : ℝ) := by
  set L := S.filter fun k => k ∈ box r
  set H := S.filter fun k => k ∉ box r
  have hsplit : (S.card : ℝ) = L.card + H.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun k => k ∈ box r)).symm
  have hL : (L.card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 3 := by
    have h1 : L.card ≤ (box r).card :=
      Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2
    rw [card_box] at h1
    exact_mod_cast h1
  have hH : ((r : ℝ) + 1) ^ 2 * H.card ≤ ∑ k ∈ H, (waveNormSq k : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk =>
      sq_le_waveNormSq_of_not_mem_box (Finset.mem_filter.1 hk).2
  have hsub : ∑ k ∈ H, (waveNormSq k : ℝ) ≤ ∑ k ∈ S, (waveNormSq k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ => by exact_mod_cast waveNormSq_nonneg k
  have hr : 0 ≤ ((r : ℝ) + 1) ^ 2 := by positivity
  have : ((S.card : ℝ) - (2 * (r : ℝ) + 1) ^ 3) ≤ H.card := by linarith
  nlinarith

/-- **The exponent 5/3 (B2).** If `S` has at least `m³` elements, `m ≥ 3`, then
`Σ_{k ∈ S} |k|² ≥ m⁵ / 50`. -/
theorem sum_waveNormSq_ge_pow_five (S : Finset WaveVec) {m : ℝ} (hm : 3 ≤ m)
    (hcard : m ^ 3 ≤ S.card) : m ^ 5 / 50 ≤ ∑ k ∈ S, (waveNormSq k : ℝ) := by
  set r := ⌊m / 5⌋₊
  have hm0 : 0 ≤ m := by linarith
  have hr1 : (r : ℝ) ≤ m / 5 := Nat.floor_le (by positivity)
  have hr2 : m / 5 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : 2 * (r : ℝ) + 1 ≤ 11 * m / 15 := by linarith
  have hcube : (2 * (r : ℝ) + 1) ^ 3 ≤ (11 * m / 15) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hb 3
  have hm3 : 0 ≤ m ^ 3 := by positivity
  have hfrac : (11 * m / 15) ^ 3 ≤ m ^ 3 / 2 := by
    have : (11 * m / 15) ^ 3 = 1331 / 3375 * m ^ 3 := by ring
    rw [this]
    linarith
  have hdiff : m ^ 3 / 2 ≤ (S.card : ℝ) - (2 * (r : ℝ) + 1) ^ 3 := by linarith
  have hsq : (m / 5) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hr2.le 2
  have hprod : (m / 5) ^ 2 * (m ^ 3 / 2) ≤
      ((r : ℝ) + 1) ^ 2 * ((S.card : ℝ) - (2 * (r : ℝ) + 1) ^ 3) :=
    mul_le_mul hsq hdiff (by positivity) (by positivity)
  have heq : m ^ 5 / 50 = (m / 5) ^ 2 * (m ^ 3 / 2) := by ring
  rw [heq]
  exact hprod.trans (packing S r)

theorem rpow_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem rpow_third_pow_five {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 5 = x ^ (5 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Lattice sparsity, global form (B2).** For every finite set of lattice wavevectors,
`Σ_{k ∈ S} |k|² ≥ |S|^{5/3} / 50 − 5`. -/
theorem sum_waveNormSq_ge (S : Finset WaveVec) :
    (S.card : ℝ) ^ (5 / 3 : ℝ) / 50 - 5 ≤ ∑ k ∈ S, (waveNormSq k : ℝ) := by
  have hN : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  set m := (S.card : ℝ) ^ (1 / 3 : ℝ)
  have hm0 : 0 ≤ m := Real.rpow_nonneg hN _
  rw [← rpow_third_pow_five hN]
  by_cases hm : 3 ≤ m
  · have := sum_waveNormSq_ge_pow_five S hm (rpow_third_cube hN).le
    linarith
  · push Not at hm
    have h5 : m ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ hm hm0 (by norm_num)
    have hs : 0 ≤ ∑ k ∈ S, (waveNormSq k : ℝ) :=
      Finset.sum_nonneg fun k _ => by exact_mod_cast waveNormSq_nonneg k
    have : m ^ 5 / 50 - 5 < 0 := by
      have : (3 : ℝ) ^ 5 = 243 := by norm_num
      linarith
    linarith

/-! ## (B3) The cost of registering one state -/

/-- **Registration cost (B3, one state).** A finite set of modes `S` that carries ℓ¹ amplitude at
least `R ≥ 0` with energy at most `E > 0` has total leak rate
`Σ_{k ∈ S} ν |k|² ≥ ν ((R² / E)^{5/3} / 50 − 5)`. -/
theorem registration_cost_ge {ν : ℝ} (hν : 0 ≤ ν) {S : Finset WaveVec} {a : WaveVec → ℝ}
    {R E : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ ∑ k ∈ S, a k) (hE0 : 0 < E)
    (hE : ∑ k ∈ S, a k ^ 2 ≤ E) :
    ν * ((R ^ 2 / E) ^ (5 / 3 : ℝ) / 50 - 5) ≤ ∑ k ∈ S, leak ν k := by
  have hcap := capacity hR0 hR hE0 hE
  have hpow : (R ^ 2 / E) ^ (5 / 3 : ℝ) ≤ (S.card : ℝ) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hcap (by norm_num)
  have hsum := sum_waveNormSq_ge S
  simp only [leak, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith) hν

/-! ## The channel clock -/

/-- The ℓ¹ readout `Σₖ aₖ` of an amplitude profile: on the torus it bounds the peak speed,
`‖u‖_∞ ≤ Σₖ |ûₖ|`. -/
def readout (a : WaveVec → ℝ) : ℝ := ∑' k, a k

/-- A finite set `S` of modes registers the profile `a` to relative precision `θ` if it carries at
least the fraction `θ` of the readout. -/
def Registers (θ : ℝ) (a : WaveVec → ℝ) (S : Finset WaveVec) : Prop :=
  θ * readout a ≤ ∑ k ∈ S, a k

/-- **The channel clock.** The least total leak rate `Σ_{k ∈ S} ν |k|²` of a finite set of bath
channels that registers the profile `a` to relative precision `θ`. -/
def channelClock (ν θ : ℝ) (a : WaveVec → ℝ) : ℝ :=
  sInf ((fun S => ∑ k ∈ S, leak ν k) '' {S | Registers θ a S})

theorem readout_nonneg {a : WaveVec → ℝ} (ha : ∀ k, 0 ≤ a k) : 0 ≤ readout a :=
  tsum_nonneg ha

/-- A summable nonnegative profile is registered, to any relative precision `θ < 1`, by some
finite set of modes. -/
theorem exists_registers {θ : ℝ} (hθ : θ < 1) {a : WaveVec → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : Summable a) : ∃ S, Registers θ a S := by
  rcases (readout_nonneg ha).eq_or_lt with h | h
  · exact ⟨∅, by simp [Registers, ← h]⟩
  · have hlt : θ * readout a < readout a := by nlinarith
    obtain ⟨S, hS⟩ := (hs.hasSum.eventually (lt_mem_nhds hlt)).exists
    exact ⟨S, hS.le⟩

theorem channelClock_nonneg {ν : ℝ} (hν : 0 ≤ ν) (θ : ℝ) (a : WaveVec → ℝ) :
    0 ≤ channelClock ν θ a := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨S, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => leak_nonneg hν k

/-- The channel clock is at most the leak rate of any registering set. -/
theorem channelClock_le {ν : ℝ} (hν : 0 ≤ ν) {θ : ℝ} {a : WaveVec → ℝ} {S : Finset WaveVec}
    (hS : Registers θ a S) : channelClock ν θ a ≤ ∑ k ∈ S, leak ν k := by
  refine csInf_le ⟨0, ?_⟩ ⟨S, hS, rfl⟩
  rintro _ ⟨S', _, rfl⟩
  exact Finset.sum_nonneg fun k _ => leak_nonneg hν k

/-- **The channel clock lower bound.** Let `a ≥ 0` be summable with every finite energy sum
`Σ_{k ∈ S} aₖ²` at most `E₀ > 0`, and let `0 ≤ P ≤ Σₖ aₖ`. At relative precision `θ ∈ (0, 1)` the
channel clock is at least `ν (((θ P)² / E₀)^{5/3} / 50 − 5)`. -/
theorem channelClock_ge {ν θ P E₀ : ℝ} (hν : 0 ≤ ν) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : WaveVec → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) (hP0 : 0 ≤ P)
    (hP : P ≤ readout a) (hE0 : 0 < E₀) (hE : ∀ S : Finset WaveVec, ∑ k ∈ S, a k ^ 2 ≤ E₀) :
    ν * (((θ * P) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 - 5) ≤ channelClock ν θ a := by
  obtain ⟨S₀, hS₀⟩ := exists_registers hθ1 ha hs
  refine le_csInf ⟨_, S₀, hS₀, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  refine registration_cost_ge hν (by positivity) ?_ hE0 (hE S)
  exact (mul_le_mul_of_nonneg_left hP hθ0.le).trans hS

/-! ## Obstruction: a fixed energy threshold -/

/-- Counting only the channels whose weight `e` reaches a fixed threshold `δ > 0` costs at most
`Σ γ e / δ`. -/
theorem sum_filter_le_div {α : Type*} (s : Finset α) {γ e : α → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (he : ∀ k, 0 ≤ e k) {δ : ℝ} (hδ : 0 < δ) :
    ∑ k ∈ s.filter (fun k => δ ≤ e k), γ k ≤ (∑ k ∈ s, γ k * e k) / δ := by
  rw [le_div_iff₀ hδ, Finset.sum_mul]
  calc ∑ k ∈ s.filter (fun k => δ ≤ e k), γ k * δ
      ≤ ∑ k ∈ s.filter (fun k => δ ≤ e k), γ k * e k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hk).2 (hγ k)
    _ ≤ ∑ k ∈ s, γ k * e k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => mul_nonneg (hγ k) (he k)

variable {T : Truncation}

/-- The energy `Σₐ |ûₖₐ|²` of the retained wavevector `k` of a resolved state. -/
def modeEnergy (x : Coord T → ℂ) (k : T.K) : ℝ := ∑ a : Fin 3, ‖x (k, a)‖ ^ 2

theorem modeEnergy_nonneg (x : Coord T → ℂ) (k : T.K) : 0 ≤ modeEnergy x k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_modeEnergy (x : Coord T → ℂ) : ∑ k, modeEnergy x k = shadowEnergy x := by
  rw [shadowEnergy, Fintype.sum_prod_type]
  rfl

/-- The fixed-threshold channel clock of a resolved state: the leak rates of the wavevectors whose
energy is at least `δ`. -/
def galerkinThresholdClock (ν δ : ℝ) (x : Coord T → ℂ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : T.K => δ ≤ modeEnergy x k), viscousRate ν k

/-- **A fixed threshold is an energy quantum.** The fixed-threshold channel clock is at most
`viscousLoss / (2δ)`, the bath's gain rate in the Markov limit counted in quanta `2δ`. -/
theorem galerkin_thresholdClock_le {ν δ : ℝ} (hν : 0 ≤ ν) (hδ : 0 < δ) (x : Coord T → ℂ) :
    galerkinThresholdClock ν δ x ≤ viscousLoss ν x / (2 * δ) := by
  have h := sum_filter_le_div (Finset.univ : Finset T.K) (γ := viscousRate ν)
    (e := modeEnergy x) (fun k => leak_nonneg hν k.1) (modeEnergy_nonneg x) hδ
  have hv : viscousLoss ν x = 2 * ∑ k, viscousRate ν k * modeEnergy x k := by
    rw [viscousLoss, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modeEnergy, Finset.mul_sum]
  rw [hv, mul_div_mul_left _ _ (two_ne_zero)]
  exact h

/-- **Obstruction for a fixed threshold.** Along a solenoidal real solution of Galerkin
Navier–Stokes, every interval-integrable clock rate bounded by the fixed-threshold channel clock
has registered time at most `E(0) / (2δ)` at every `t ≥ 0`. -/
theorem thresholdClock_integral_le {ν δ : ℝ} (hν : 0 ≤ ν) (hδ : 0 < δ) {x : ℝ → Coord T → ℂ}
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) {w : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t)
    (hle : ∀ s ∈ Set.Icc 0 t, w s ≤ galerkinThresholdClock ν δ (x s)) :
    ∫ s in (0 : ℝ)..t, w s ≤ shadowEnergy (x 0) / (2 * δ) := by
  have hx : ∀ p, Continuous fun s => x s p := fun p =>
    continuous_iff_continuousAt.2 fun s => (hNS s p).continuousAt
  have hδ2 : 0 < 2 * δ := by positivity
  calc ∫ s in (0 : ℝ)..t, w s ≤ ∫ s in (0 : ℝ)..t, viscousLoss ν (x s) / (2 * δ) :=
        intervalIntegral.integral_mono_on ht hw
          (((continuous_viscousLoss ν hx).div_const _).intervalIntegrable 0 t)
          fun s hs => (hle s hs).trans (galerkin_thresholdClock_le hν hδ (x s))
    _ ≤ shadowEnergy (x 0) / (2 * δ) := (viscousClock_integral_le ν hNS hp hδ2 t).2

/-! ## No divergence in a fixed truncation -/

/-- A profile supported in `T.K` is registered by `T.K` at every precision `θ ≤ 1`, so its channel
clock is at most `ν Σ_{k ∈ T.K} |k|²`. -/
theorem channelClock_le_truncation {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : θ ≤ 1) (T : Truncation)
    {a : WaveVec → ℝ} (ha : ∀ k, 0 ≤ a k) (hsupp : ∀ k ∉ T.K, a k = 0) :
    channelClock ν θ a ≤ ∑ k ∈ T.K, leak ν k := by
  refine channelClock_le hν ?_
  have hr : readout a = ∑ k ∈ T.K, a k := tsum_eq_sum (fun k hk => hsupp k hk)
  have h0 : 0 ≤ ∑ k ∈ T.K, a k := Finset.sum_nonneg fun k _ => ha k
  rw [Registers, hr]
  nlinarith

/-- The amplitude profile `|ûₖ| = (Σₐ |ûₖₐ|²)^{1/2}` of a resolved state, extended by zero off the
truncation. -/
def galerkinAmplitude (x : Coord T → ℂ) (k : WaveVec) : ℝ :=
  if h : k ∈ T.K then Real.sqrt (modeEnergy x ⟨k, h⟩) else 0

theorem galerkinAmplitude_nonneg (x : Coord T → ℂ) (k : WaveVec) : 0 ≤ galerkinAmplitude x k := by
  unfold galerkinAmplitude
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem galerkinAmplitude_supp (x : Coord T → ℂ) {k : WaveVec} (hk : k ∉ T.K) :
    galerkinAmplitude x k = 0 := by
  simp [galerkinAmplitude, hk]

/-- Every finite energy sum of the amplitude profile is at most the shadow energy. -/
theorem galerkinAmplitude_energy_le (x : Coord T → ℂ) (S : Finset WaveVec) :
    ∑ k ∈ S, galerkinAmplitude x k ^ 2 ≤ shadowEnergy x := by
  have hnn : ∀ k, 0 ≤ galerkinAmplitude x k ^ 2 := fun k => sq_nonneg _
  calc ∑ k ∈ S, galerkinAmplitude x k ^ 2 ≤ ∑ k ∈ S ∪ T.K, galerkinAmplitude x k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ => hnn k
    _ = ∑ k ∈ T.K, galerkinAmplitude x k ^ 2 := by
        refine (Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_).symm
        rw [galerkinAmplitude_supp x hk]
        norm_num
    _ = ∑ k : T.K, galerkinAmplitude x k.1 ^ 2 := (Finset.sum_coe_sort T.K _).symm
    _ = shadowEnergy x := by
        rw [← sum_modeEnergy]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : galerkinAmplitude x k.1 = Real.sqrt (modeEnergy x k) := by
          simp [galerkinAmplitude, k.2]
        rw [hk, Real.sq_sqrt (modeEnergy_nonneg x _)]

/-- **The bath model supplies the energy bound.** Along a physical path of the Galerkin whole,
every finite energy sum of the amplitude profile is at most the conserved total energy of shadow
plus bath. -/
theorem galerkin_channel_energy_le {J : Type*} [Fintype J] {ω : T.K → ℝ} {Ω : T.K → J → ℝ}
    {c : T.K → J → ℂ} {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hp : PhysicalPath u) (t : ℝ)
    (S : Finset WaveVec) :
    ∑ k ∈ S, galerkinAmplitude (u t) k ^ 2 ≤ shadowEnergy (u 0) + bathEnergy (b 0) := by
  have hc := galerkin_energy_conserved h hp t
  have hb : 0 ≤ bathEnergy (b t) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := galerkinAmplitude_energy_le (u t) S
  linarith

/-- **No divergence in a fixed truncation.** The channel clock of a resolved state of `T` is at
most the constant `ν Σ_{k ∈ T.K} |k|²`. -/
theorem galerkin_channelClock_le {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : θ ≤ 1) (x : Coord T → ℂ) :
    channelClock ν θ (galerkinAmplitude x) ≤ ∑ k ∈ T.K, leak ν k :=
  channelClock_le_truncation hν hθ T (galerkinAmplitude_nonneg x)
    fun _ hk => galerkinAmplitude_supp x hk

/-- **A truncated channel clock registers linearly.** If a clock rate `w` is interval-integrable
and at most `channelClock + w₀` along a path of resolved states of `T`, its registered time by
`t ≥ 0` is at most `(ν Σ_{k ∈ T.K} |k|² + w₀) t`, which stays finite as `t → T★` for every finite
`T★`. -/
theorem truncated_clock_integral_le {ν θ w₀ : ℝ} (hν : 0 ≤ ν) (hθ : θ ≤ 1)
    {x : ℝ → Coord T → ℂ} {w : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t)
    (hle : ∀ s ∈ Set.Icc 0 t, w s ≤ channelClock ν θ (galerkinAmplitude (x s)) + w₀) :
    ∫ s in (0 : ℝ)..t, w s ≤ (∑ k ∈ T.K, leak ν k + w₀) * t := by
  calc ∫ s in (0 : ℝ)..t, w s ≤ ∫ _ in (0 : ℝ)..t, (∑ k ∈ T.K, leak ν k + w₀) :=
        intervalIntegral.integral_mono_on ht hw intervalIntegrable_const fun s hs =>
          (hle s hs).trans (by linarith [galerkin_channelClock_le hν hθ (x s)])
    _ = (∑ k ∈ T.K, leak ν k + w₀) * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

#print axioms viscousRate_eq_leak
#print axioms waveNormSq_nonneg
#print axioms mul_self_le_waveNormSq
#print axioms leak_nonneg
#print axioms one_le_waveNormSq
#print axioms capacity
#print axioms card_sub_one_le_sum_waveNormSq
#print axioms card_box
#print axioms mem_box
#print axioms sq_le_waveNormSq_of_not_mem_box
#print axioms packing
#print axioms sum_waveNormSq_ge_pow_five
#print axioms rpow_third_cube
#print axioms rpow_third_pow_five
#print axioms sum_waveNormSq_ge
#print axioms registration_cost_ge
#print axioms readout_nonneg
#print axioms exists_registers
#print axioms channelClock_nonneg
#print axioms channelClock_le
#print axioms channelClock_ge
#print axioms sum_filter_le_div
#print axioms modeEnergy_nonneg
#print axioms sum_modeEnergy
#print axioms galerkin_thresholdClock_le
#print axioms thresholdClock_integral_le
#print axioms channelClock_le_truncation
#print axioms galerkinAmplitude_nonneg
#print axioms galerkinAmplitude_supp
#print axioms galerkinAmplitude_energy_le
#print axioms galerkin_channel_energy_le
#print axioms galerkin_channelClock_le
#print axioms truncated_clock_integral_le

end Unification.OscillatorNavierStokes
