import Unification.RegistrationHeat.UnboundedModes
import Mathlib.NumberTheory.SumPrimeReciprocals
import Unification.Geometry.SmallBall

/-!
# A small ball's matter is on the hot side

Section AL of `docs/REGISTRATION_HEAT.md`. Rung: finite cuts (density matrices on finite index
types), Y's prime cuts and `M` copies of one finite system; the ball of Z/AH with its link sector
and matter sector. The infinite prime system is not built.

**The unit (step 1).** The ball's conformal Killing field `ζ = ((ℓ² − r² − t²)/2ℓ) ∂_t − (rt/ℓ) ∂_r`
solves the conformal Killing equations (`ckv_equations`), is `(ℓ/2) ∂_t` at the centre, vanishes on
the edge with unit surface gravity (`ckv_centre_edge`), and `∫_ball ζ^t dV` is exactly Z's
`BallModularEnergy` coefficient `Ω_{d−2} ℓ^d/(d² − 1)` (`coef_eq_integral`): the normalisation is
fixed, no new freedom. For matter whose energy `ε₀ H` (`H = Σ n_p log p`) is spread through the ball,
`BallModularEnergy` forces the boost charge per unit `H` to be `u = ε₀ coef/V = ε₀ ℓ/(d + 1)`
(`ball_unit`, `ballUnit_unique`, `coef_div_vol`), so `β(ℓ) = 2π ε₀ ℓ/((d + 1) ħ)`; matter held at
the centre would give `ε₀ ℓ/2` (`ballUnit_lt_centre`). `β(ℓ) ≤ 1` exactly when
`ℓ ≤ ℓ₁ = (d + 1) ħ/(2π ε₀)` (`hot_iff_small`).

**Hot side (step 2).** On the qubit prime cuts at `0 ≤ b ≤ 1`: `ln Z ≥ (1/2) Σ_{p∈S} 1/p`
(`logPartition_cut_ge`, any `N ≥ 1`), `Var ≥ ((ln 2)²/4) Σ_{p∈S} 1/p` (`varE_cut_ge`), reference
energy `⟨H⟩ ≥ (ln 2/2) Σ_{p∈S} 1/p` (`meanE_cut_ge`); `Σ 1/p` is unbounded (`exists_recipSum_ge`).
`logPartition_bounded_iff`: `ln Z_{S,N}(β)` is bounded over all cuts exactly when `β > 1`. A hotter
Gibbs state is a witness with no window (`gibbs_witness`: `D ≤ ((β − b)/β) Q`), so on the hot side
every `Q` is moved with `D ≤ r Q` (`hot_side_room`), and with exactly `k` whole links and
`D = Q − e k ≤ r Q + e` (`hot_side_whole_links`).

**Many systems (step 3).** `ln Z`, `⟨H⟩`, `Var` and the Gibbs relative entropy add over independent
parts (`logPartition_sum`, `meanE_sum`, `varE_sum`, `relEnt_gibbs_sum`; `copies`); for `M` copies
of any nonconstant system at any `β > 0`, `D ≤ r Q` once `M` is large (`many_systems`).

**The window (step 4).** The signal `Q(ℓ) = (2π/ħ) coef(ℓ) q`; with one link's rounding the
relative rounding is exactly `E/Q`, one over the links moved (`rounding_relative`); links stop as
the ball shrinks (`links_stop`); a ball with `β(ℓ) ≤ 1` and `Q/E ≥ K` exists iff `Q(ℓ₁)/E ≥ K`
(`window`, `window_four`); equivalently the first-fold ball holds at least `K E` quanta `ε₀` of
matter energy (`signal_eq_beta_quanta`, `window_quanta`). In the ball: `D = Q − E k` (`remainder_eq`) and the relative error of
Einstein's time–time equation is at most `E/Q + r` (`einstein_relative`). Capstone:
`small_ball_hot_side`.

Named hypotheses used (none new): `ModularIsBoost` (field of `gibbsBoost`), `SectorIsArea`,
`LinkDeficit`, `BallModularEnergy` (AH).
-/

namespace Unification.RegistrationCore.HotSide

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open Unification.RegistrationCore.UnboundedModes
open Unification.EntanglementEquilibrium

set_option linter.unusedSectionVars false

noncomputable section

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem hasDerivAt_logPartition (E : ι → ℝ) (b : ℝ) :
    HasDerivAt (fun x => Real.log (partition E x)) (-meanE E b) b := by
  have := (hasDerivAt_partition E b).log (partition_pos E b).ne'
  convert this using 1
  rw [meanE_eq]; ring

theorem continuous_meanE (E : ι → ℝ) : Continuous (meanE E) :=
  continuous_iff_continuousAt.mpr fun b => (hasDerivAt_meanE E b).continuousAt

theorem meanE_antitone' (E : ι → ℝ) : Antitone (meanE E) :=
  antitone_of_hasDerivAt_nonpos (fun b => hasDerivAt_meanE _ b)
    (fun b => neg_nonpos.mpr (varE_nonneg _ b))

/-- **THEOREM**. `D(ρ_b ‖ ρ_β) = (β − b) ⟨H⟩_b + ln Z(β) − ln Z(b)`. -/
theorem relEnt_gibbs_gibbs (E : ι → ℝ) (b β : ℝ) :
    quantumRelEnt (gibbs E b) (gibbs E β) =
      (β - b) * meanE E b + Real.log (partition E β) - Real.log (partition E b) := by
  have h := first_law_gibbs E β (gibbs E b)
  rw [energy_gibbs, energy_gibbs, entropy_gibbs, entropy_gibbs] at h
  linarith

/-- **THEOREM** (tangent line of `ln Z`). For `b ≤ β`: `ln Z(β) − ln Z(b) ≤ −(β − b) ⟨H⟩_β`. -/
theorem logPartition_tangent (E : ι → ℝ) {b β : ℝ} (hb : b ≤ β) :
    Real.log (partition E β) - Real.log (partition E b) ≤ -(β - b) * meanE E β := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun x => Real.log (partition E x))
    (fun x => -meanE E x) h
    (fun x _ => (hasDerivAt_logPartition E x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_logPartition E x)
  have hm : meanE E β ≤ meanE E ξ := meanE_antitone' E hξ.2.le
  have hpos : 0 < β - b := by linarith
  rw [eq_div_iff hpos.ne'] at hs
  nlinarith

/-- **THEOREM** (the hotter Gibbs state as a witness). For `b ≤ β`,
`0 ≤ D(ρ_b ‖ ρ_β) ≤ (β − b)(⟨H⟩_b − ⟨H⟩_β)`. -/
theorem relEnt_gibbs_le (E : ι → ℝ) {b β : ℝ} (hb : b ≤ β) :
    quantumRelEnt (gibbs E b) (gibbs E β) ≤ (β - b) * (meanE E b - meanE E β) := by
  rw [relEnt_gibbs_gibbs]
  have := logPartition_tangent E hb
  nlinarith

/-- **THEOREM** (step 2's witness on any cut). Let `0 < β`, `b ≤ β`, and
`0 ≤ Q ≤ β (⟨H⟩_b − ⟨H⟩_β)`. Some Gibbs state `ρ_{b'}` with `b ≤ b' ≤ β` moves modular energy
exactly `β Δ⟨H⟩ = Q`, with `0 ≤ D(ρ_{b'} ‖ ρ_β) ≤ ((β − b)/β) Q`. No window: the bound holds for
every `Q` up to the energy the hotter state holds. -/
theorem gibbs_witness (E : ι → ℝ) {β b Q : ℝ} (hβ : 0 < β) (hb : b ≤ β) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ β * (meanE E b - meanE E β)) :
    ∃ b' ∈ Set.Icc b β, β * (energy E (gibbs E b') - meanE E β) = Q ∧
      0 ≤ quantumRelEnt (gibbs E b') (gibbs E β) ∧
      quantumRelEnt (gibbs E b') (gibbs E β) ≤ (β - b) / β * Q := by
  set g : ℝ → ℝ := fun s => β * (meanE E s - meanE E β)
  have hg : ContinuousOn g (Set.Icc b β) :=
    (continuous_const.mul ((continuous_meanE E).sub continuous_const)).continuousOn
  have hmem : Q ∈ Set.Icc (g β) (g b) := ⟨by simp [g, hQ0], hQ⟩
  obtain ⟨b', hb', hgb'⟩ := intermediate_value_Icc' hb hg hmem
  refine ⟨b', hb', by rw [energy_gibbs]; exact hgb', relEnt_nonneg (gibbs_faithful E β) _, ?_⟩
  have hD := relEnt_gibbs_le E hb'.2
  have hQe : meanE E b' - meanE E β = Q / β := by
    rw [eq_div_iff hβ.ne']; simp only [g] at hgb'; linarith
  rw [hQe] at hD
  calc quantumRelEnt (gibbs E b') (gibbs E β) ≤ (β - b') * (Q / β) := hD
    _ ≤ (β - b) * (Q / β) :=
        mul_le_mul_of_nonneg_right (by linarith [hb'.1]) (div_nonneg hQ0 hβ.le)
    _ = (β - b) / β * Q := by ring

end General

/-! ## Independent parts: additivity -/

section Sum

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- The energy of independent parts `j ∈ J`, each with configurations `κ` and energies `E j`. -/
def sumEnergy (E : J → κ → ℝ) (c : J → κ) : ℝ := ∑ j, E j (c j)

theorem weight_sum (E : J → κ → ℝ) (b : ℝ) (c : J → κ) :
    weight (sumEnergy E) b c = ∏ j, weight (E j) b (c j) := by
  rw [weight, sumEnergy, Finset.mul_sum, Real.exp_sum]; rfl

/-- **THEOREM**. `Z = Π_j Z_j`. -/
theorem partition_sum (E : J → κ → ℝ) (b : ℝ) :
    partition (sumEnergy E) b = ∏ j, partition (E j) b := by
  simp_rw [partition, weight_sum]
  exact (Fintype.prod_sum fun j k => weight (E j) b k).symm

/-- **THEOREM**. `ln Z = Σ_j ln Z_j`. -/
theorem logPartition_sum (E : J → κ → ℝ) (b : ℝ) :
    Real.log (partition (sumEnergy E) b) = ∑ j, Real.log (partition (E j) b) := by
  rw [partition_sum, Real.log_prod (fun j _ => (partition_pos _ _).ne')]

/-- **THEOREM**. `⟨H⟩ = Σ_j ⟨H_j⟩`. -/
theorem meanE_sum (E : J → κ → ℝ) (b : ℝ) : meanE (sumEnergy E) b = ∑ j, meanE (E j) b := by
  have h1 := hasDerivAt_logPartition (sumEnergy E) b
  have hfun : (fun x => Real.log (partition (sumEnergy E) x)) =
      fun x => ∑ j, Real.log (partition (E j) x) := funext (logPartition_sum E)
  rw [hfun] at h1
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hasDerivAt_logPartition (E j) b
  have := h1.unique h2
  rw [Finset.sum_neg_distrib] at this
  linarith

/-- **THEOREM**. `Var(H) = Σ_j Var(H_j)`. -/
theorem varE_sum (E : J → κ → ℝ) (b : ℝ) : varE (sumEnergy E) b = ∑ j, varE (E j) b := by
  have h1 := hasDerivAt_meanE (sumEnergy E) b
  have hfun : (fun x => meanE (sumEnergy E) x) = fun x => ∑ j, meanE (E j) x :=
    funext (meanE_sum E)
  rw [hfun] at h1
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hasDerivAt_meanE (E j) b
  have := h1.unique h2
  rw [Finset.sum_neg_distrib] at this
  linarith

/-- **THEOREM**. `D(ρ_b ‖ ρ_β) = Σ_j D(ρ^j_b ‖ ρ^j_β)` for the Gibbs states of independent parts. -/
theorem relEnt_gibbs_sum (E : J → κ → ℝ) (b β : ℝ) :
    quantumRelEnt (gibbs (sumEnergy E) b) (gibbs (sumEnergy E) β) =
      ∑ j, quantumRelEnt (gibbs (E j) b) (gibbs (E j) β) := by
  simp_rw [relEnt_gibbs_gibbs, meanE_sum, logPartition_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

end Sum


/-! ## The prime cuts on the hot side -/

section Prime

open Unification.Primes Unification.CondensationAxis

variable (S : Finset Nat.Primes) (N : ℕ)

/-- One prime oscillator's energies `k log p`, `k ≤ N`. -/
def modeE (p : S) (k : Fin (N + 1)) : ℝ := ((k : ℕ) : ℝ) * modeEnergy p.1

/-- The prime cut is a sum of independent prime oscillators. -/
theorem cutEnergy_eq_sum : cutEnergy S N = sumEnergy (modeE S N) := rfl

/-- `Σ_{p ∈ S} 1/p`. -/
def recipSum : ℝ := ∑ p ∈ S, (1 : ℝ) / ((p : ℕ) : ℝ)

theorem recipSum_eq : recipSum S = ∑ p : S, (1 : ℝ) / ((p.1 : ℕ) : ℝ) := by
  rw [recipSum, ← Finset.sum_coe_sort S]

/-- **THEOREM** (Euler). `Σ_{p ∈ S} 1/p` is unbounded over finite sets of primes. -/
theorem exists_recipSum_ge (R : ℝ) : ∃ S : Finset Nat.Primes, R ≤ recipSum S := by
  by_contra h
  push Not at h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := R) (fun p => by positivity) fun u => (h u).le

variable {S}

theorem log_two_le_modeEnergy (p : Nat.Primes) : Real.log 2 ≤ modeEnergy p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)

/-- `p^{−b} = e^{−b log p}` lies in `[1/p, 1]` for `0 ≤ b ≤ 1`. -/
theorem occ_bounds (p : Nat.Primes) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 : ℝ) / ((p : ℕ) : ℝ) ≤ Real.exp (-b * modeEnergy p) ∧
      Real.exp (-b * modeEnergy p) ≤ 1 := by
  have hL := modeEnergy_pos p
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  constructor
  · have : Real.exp (-modeEnergy p) = 1 / ((p : ℕ) : ℝ) := by
      rw [Real.exp_neg, modeEnergy, Real.exp_log hp, one_div]
    rw [← this]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem meanE_qubit (p : S) (b : ℝ) :
    meanE (modeE S 1 p) b = modeEnergy p.1 * Real.exp (-b * modeEnergy p.1) /
      (1 + Real.exp (-b * modeEnergy p.1)) := by
  simp only [meanE, prob, partition, weight, modeE]
  simp
  field_simp

theorem varE_qubit (p : S) (b : ℝ) :
    varE (modeE S 1 p) b = modeEnergy p.1 ^ 2 * Real.exp (-b * modeEnergy p.1) /
      (1 + Real.exp (-b * modeEnergy p.1)) ^ 2 := by
  rw [varE, meanE_qubit]
  simp only [prob, partition, weight, modeE]
  simp
  field_simp
  ring

/-- **THEOREM**. For `0 ≤ b ≤ 1`, one prime qubit has `Var ≥ (log 2)²/(4p)` and
`⟨H⟩ ≥ log 2/(2p)`. -/
theorem qubit_bounds (p : S) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.log 2 ^ 2 / 4 * (1 / ((p.1 : ℕ) : ℝ)) ≤ varE (modeE S 1 p) b ∧
      Real.log 2 / 2 * (1 / ((p.1 : ℕ) : ℝ)) ≤ meanE (modeE S 1 p) b := by
  obtain ⟨h1, h2⟩ := occ_bounds p.1 hb0 hb1
  set x := Real.exp (-b * modeEnergy p.1)
  set L := modeEnergy p.1
  have hL := log_two_le_modeEnergy p.1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < x := Real.exp_pos _
  have hq : 0 ≤ 1 / ((p.1 : ℕ) : ℝ) := by positivity
  rw [varE_qubit, meanE_qubit]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hsq : Real.log 2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl2.le hL 2
    have : (1 + x) ^ 2 ≤ 4 := by nlinarith
    calc Real.log 2 ^ 2 / 4 * (1 / ((p.1 : ℕ) : ℝ)) * (1 + x) ^ 2
        ≤ Real.log 2 ^ 2 / 4 * x * 4 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) this (by positivity)
            (by positivity)
      _ = Real.log 2 ^ 2 * x := by ring
      _ ≤ L ^ 2 * x := mul_le_mul_of_nonneg_right hsq hx.le
  · rw [le_div_iff₀ (by positivity)]
    calc Real.log 2 / 2 * (1 / ((p.1 : ℕ) : ℝ)) * (1 + x) ≤ Real.log 2 / 2 * x * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
            (by positivity) (by positivity)
      _ = Real.log 2 * x := by ring
      _ ≤ L * x := mul_le_mul_of_nonneg_right hL hx.le

variable (S)

/-- **THEOREM** (hot side: the heat capacity grows without bound). For `0 ≤ b ≤ 1`, the qubit
prime cut (`N = 1`) has `Var_b(H) ≥ ((log 2)²/4) Σ_{p ∈ S} 1/p`, so its heat capacity in nats is
`C = b² Var ≥ b² ((log 2)²/4) Σ_{p∈S} 1/p`. -/
theorem varE_cut_ge {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.log 2 ^ 2 / 4 * recipSum S ≤ varE (cutEnergy S 1) b := by
  rw [cutEnergy_eq_sum, varE_sum, recipSum_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (qubit_bounds p hb0 hb1).1

/-- **THEOREM** (hot side: the reference energy grows without bound). For `0 ≤ b ≤ 1`, the qubit
prime cut has `⟨H⟩_b ≥ (log 2/2) Σ_{p ∈ S} 1/p`. -/
theorem meanE_cut_ge {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.log 2 / 2 * recipSum S ≤ meanE (cutEnergy S 1) b := by
  rw [cutEnergy_eq_sum, meanE_sum, recipSum_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (qubit_bounds p hb0 hb1).2

/-- **THEOREM** (hot side: `ln Z` grows without bound). For `N ≥ 1` and `0 ≤ b ≤ 1`,
`ln Z_{S,N}(b) ≥ (1/2) Σ_{p ∈ S} 1/p`. -/
theorem logPartition_cut_ge {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    recipSum S / 2 ≤ Real.log (partition (cutEnergy S N) b) := by
  rw [partition_cut, Real.log_prod (fun p _ => (truncMode_pos N b p).ne'), recipSum,
    Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨h1, h2⟩ := occ_bounds p hb0 hb1
  have hocc : occupation b p 1 = Real.exp (-b * modeEnergy p) := by simp [occupation]
  have htr : 1 + Real.exp (-b * modeEnergy p) ≤ truncMode N b p := by
    rw [truncMode]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k => occupation b p k) fun k _ _ => (Real.exp_pos _).le
    rw [Finset.sum_pair (by norm_num)] at this
    simpa [occupation, hocc] using this
  set x := Real.exp (-b * modeEnergy p)
  have hx : 0 < x := Real.exp_pos _
  have hlog : Real.log (1 + x) ≤ Real.log (truncMode N b p) :=
    Real.log_le_log (by linarith) htr
  have hl := Real.one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
  have : (1 : ℝ) / ((p : ℕ) : ℝ) / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **THEOREM** (the first fold as a statement about thermal room). For `β > 0`, `ln Z_{S,N}(β)` is
bounded uniformly over all prime cuts exactly when `β > 1`: on the cold side by `ln ζ(β)`
(`UnboundedModes.partition_cut_le_zeta`), on the hot side not at all (`logPartition_cut_ge`). -/
theorem logPartition_bounded_iff {β : ℝ} (hβ : 0 < β) :
    (∃ C : ℝ, ∀ (S : Finset Nat.Primes) (N : ℕ), Real.log (partition (cutEnergy S N) β) ≤ C) ↔
      1 < β := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push Not at h
    obtain ⟨S, hS⟩ := exists_recipSum_ge (2 * C + 2)
    have := logPartition_cut_ge S le_rfl hβ.le h
    have := hC S 1
    linarith
  · intro h
    exact ⟨Real.log (gasPartition β), fun S N =>
      Real.log_le_log (partition_pos _ _) (partition_cut_le_zeta S N h)⟩

/-- **THEOREM** (the energy a hotter state holds, hot side). For `0 ≤ b ≤ β ≤ 1`, the qubit prime
cut has `⟨H⟩_b − ⟨H⟩_β ≥ (β − b) ((log 2)²/4) Σ_{p ∈ S} 1/p`. -/
theorem meanE_drop_ge {b β : ℝ} (hb0 : 0 ≤ b) (hbβ : b ≤ β) (hβ1 : β ≤ 1) :
    (β - b) * (Real.log 2 ^ 2 / 4 * recipSum S) ≤
      meanE (cutEnergy S 1) b - meanE (cutEnergy S 1) β := by
  rcases hbβ.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun x => meanE (cutEnergy S 1) x)
    (fun x => -varE (cutEnergy S 1) x) h
    (fun x _ => (hasDerivAt_meanE _ x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_meanE _ x)
  have hv := varE_cut_ge S (b := ξ) (by linarith [hξ.1]) (by linarith [hξ.2])
  have hpos : 0 < β - b := by linarith
  rw [eq_div_iff hpos.ne'] at hs
  nlinarith

/-- **THEOREM** (step 2: on the hot side the remainder can be made as small as wanted). For
`0 < β ≤ 1`, every `0 < r ≤ 1` and every `Q ≥ 0` there is a qubit prime cut `S` (the proof takes
any `S` with `Σ_{p∈S} 1/p ≥ 4Q/(r β² (log 2)²)`) and a state `σ` of it that moves modular energy
exactly `β Δ⟨H⟩ = Q` with `0 ≤ D(σ ‖ ρ_β) ≤ r Q`. -/
theorem hot_side_room {β r Q : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hQ : 0 ≤ Q) :
    ∃ (S : Finset Nat.Primes) (σ : DensityMatrix (Config S 1)),
      β * (energy (cutEnergy S 1) σ - meanE (cutEnergy S 1) β) = Q ∧
      0 ≤ quantumRelEnt σ (gibbs (cutEnergy S 1) β) ∧
      quantumRelEnt σ (gibbs (cutEnergy S 1) β) ≤ r * Q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := r * β ^ 2 * (Real.log 2 ^ 2 / 4)
  have hc : 0 < c := by positivity
  obtain ⟨S, hS⟩ := exists_recipSum_ge (Q / c)
  set b := (1 - r) * β
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) hβ0.le
  have hbβ : b ≤ β := by nlinarith
  have hdrop := meanE_drop_ge S hb0 hbβ hβ1
  have hQle : Q ≤ β * (meanE (cutEnergy S 1) b - meanE (cutEnergy S 1) β) := by
    have h1 : Q ≤ c * recipSum S := by rwa [div_le_iff₀ hc, mul_comm] at hS
    have h2 : c * recipSum S = β * ((β - b) * (Real.log 2 ^ 2 / 4 * recipSum S)) := by
      simp only [c, b]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdrop hβ0.le)
  obtain ⟨b', _, he, h0, hD⟩ := gibbs_witness (cutEnergy S 1) hβ0 hbβ hQ hQle
  refine ⟨S, gibbs (cutEnergy S 1) b', he, h0, ?_⟩
  have : (β - b) / β = r := by simp only [b]; field_simp; ring
  rwa [this] at hD

end Prime

/-! ## Many independent systems -/

section Copies

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- `M` independent copies of one system with energies `E`. -/
def copies (E : κ → ℝ) (M : ℕ) : (Fin M → κ) → ℝ := sumEnergy fun _ : Fin M => E

theorem logPartition_copies (E : κ → ℝ) (M : ℕ) (b : ℝ) :
    Real.log (partition (copies E M) b) = M * Real.log (partition E b) := by
  simp [copies, logPartition_sum]

theorem meanE_copies (E : κ → ℝ) (M : ℕ) (b : ℝ) :
    meanE (copies E M) b = M * meanE E b := by
  simp [copies, meanE_sum]

theorem varE_copies (E : κ → ℝ) (M : ℕ) (b : ℝ) : varE (copies E M) b = M * varE E b := by
  simp [copies, varE_sum]

theorem relEnt_copies (E : κ → ℝ) (M : ℕ) (b β : ℝ) :
    quantumRelEnt (gibbs (copies E M) b) (gibbs (copies E M) β) =
      M * quantumRelEnt (gibbs E b) (gibbs E β) := by
  simp [copies, relEnt_gibbs_sum]

theorem varE_pos (E : κ → ℝ) (hE : ∃ c d, E c ≠ E d) (b : ℝ) : 0 < varE E b := by
  rcases (varE_nonneg E b).eq_or_lt with h | h
  · exfalso
    obtain ⟨c, d, hcd⟩ := hE
    rw [varE_eq] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (prob_pos E b x).le (sq_nonneg (E x - meanE E b))).mp h.symm
    have hc := hz c (Finset.mem_univ _)
    have hd := hz d (Finset.mem_univ _)
    rcases mul_eq_zero.mp hc with h1 | h1
    · exact (prob_pos E b c).ne' h1
    rcases mul_eq_zero.mp hd with h2 | h2
    · exact (prob_pos E b d).ne' h2
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact hcd (by linarith)
  · exact h

/-- **THEOREM** (step 3: many systems, any `β`). Let one system's energies be nonconstant and
`β > 0`. For every `r > 0` and `Q ≥ 0` there is `M₀` such that for every `M ≥ M₀` some state of
`M` independent copies moves modular energy exactly `β Δ⟨H⟩ = Q` with `0 ≤ D ≤ r Q`. The modular
energy per copy is `Q/M → 0`: AH's escape (i), on the cold side as on the hot. -/
theorem many_systems (E : κ → ℝ) (hE : ∃ c d, E c ≠ E d) {β r Q : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hQ : 0 ≤ Q) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∃ σ : DensityMatrix (Fin M → κ),
      β * (energy (copies E M) σ - meanE (copies E M) β) = Q ∧
      0 ≤ quantumRelEnt σ (gibbs (copies E M) β) ∧
      quantumRelEnt σ (gibbs (copies E M) β) ≤ r * Q := by
  set V := varE E β
  have hV : 0 < V := varE_pos E hE β
  have ho := (hasDerivAt_iff_isLittleO.mp (hasDerivAt_meanE E β)).def (c := V / 2) (by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ho
  set w := min (ε / 2) (r * β)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  set b₀ := β - w
  have hdist : dist b₀ β < ε := by
    rw [Real.dist_eq, show b₀ - β = -w by simp [b₀], abs_neg, abs_of_pos hw]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hb := hball hdist
  simp only [Real.norm_eq_abs, smul_eq_mul, show b₀ - β = -w by simp [b₀]] at hb
  have hdrop : V / 2 * w ≤ meanE E b₀ - meanE E β := by
    rw [abs_neg, abs_of_pos hw] at hb
    have := (abs_le.mp hb).1
    nlinarith
  set g := β * (V / 2 * w)
  have hg : 0 < g := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Q / g)
  refine ⟨M₀, fun M hM => ?_⟩
  have hb₀β : b₀ ≤ β := by simp [b₀]; exact hw.le
  have hQle : Q ≤ β * (meanE (copies E M) b₀ - meanE (copies E M) β) := by
    rw [meanE_copies, meanE_copies]
    have h1 : Q ≤ M * g := by
      rw [div_le_iff₀ hg] at hM₀
      exact hM₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hg.le)
    have h2 : (M : ℝ) * g ≤ β * (M * meanE E b₀ - M * meanE E β) := by
      have := mul_le_mul_of_nonneg_left hdrop (by positivity : (0 : ℝ) ≤ β * M)
      simp only [g]; nlinarith
    linarith
  obtain ⟨b', _, he, h0, hD⟩ := gibbs_witness (copies E M) hβ hb₀β hQ hQle
  refine ⟨gibbs (copies E M) b', he, h0, hD.trans ?_⟩
  have : (β - b₀) / β ≤ r := by
    rw [div_le_iff₀ hβ, show β - b₀ = w by simp [b₀]]
    exact min_le_right _ _
  exact mul_le_mul_of_nonneg_right this hQ

end Copies

/-! ## The unit from the ball -/

section Unit

/-- Time component of the ball's conformal Killing field at time `t` and radius `r`,
`ζ^t = (ℓ² − r² − t²)/(2ℓ)` (Jacobson 2016; Casini–Huerta–Myers 2011), normalised to unit surface
gravity on the ball's edge. -/
def ckvTime (ℓ t r : ℝ) : ℝ := (ℓ ^ 2 - r ^ 2 - t ^ 2) / (2 * ℓ)

/-- Radial component `ζ^r = −r t/ℓ`. -/
def ckvRadial (ℓ t r : ℝ) : ℝ := -(r * t) / ℓ

/-- The conformal factor `ψ = (∇·ζ)/d = −t/ℓ`. -/
def ckvConf (ℓ t : ℝ) : ℝ := -t / ℓ

/-- **THEOREM** (the conformal Killing equations). For `ζ = A ∂_t + B ∂_r` in
`−dt² + dr² + r² dΩ²`, `L_ζ η = 2ψ η` reads `∂_t A = ψ`, `∂_r B = ψ`, `B = r ψ` and
`∂_t B = ∂_r A` (the reduction to spherical symmetry is standard and not formalised here); the
ball's field satisfies all four, with `ψ = −t/ℓ`. -/
theorem ckv_equations {ℓ : ℝ} (hℓ : ℓ ≠ 0) (t r : ℝ) :
    HasDerivAt (fun s => ckvTime ℓ s r) (ckvConf ℓ t) t ∧
    HasDerivAt (fun s => ckvRadial ℓ t s) (ckvConf ℓ t) r ∧
    ckvRadial ℓ t r = r * ckvConf ℓ t ∧
    HasDerivAt (fun s => ckvRadial ℓ s r) (-r / ℓ) t ∧
    HasDerivAt (fun s => ckvTime ℓ t s) (-r / ℓ) r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_pow 2 t).const_sub (ℓ ^ 2 - r ^ 2)).div_const (2 * ℓ)
    simp only [ckvTime, ckvConf]
    convert h using 1
    field_simp; push_cast; ring
  · have h := ((hasDerivAt_id r).mul_const (-t)).div_const ℓ
    simp only [ckvRadial, ckvConf]
    convert h using 1
    · funext s; simp
    · simp
  · simp only [ckvRadial, ckvConf]; ring
  · have h := ((hasDerivAt_id t).const_mul (-r)).div_const ℓ
    simp only [ckvRadial]
    convert h using 1
    · funext s; simp
    · simp
  · have h := (((hasDerivAt_pow 2 r).const_sub (ℓ ^ 2)).sub_const (t ^ 2)).div_const (2 * ℓ)
    simp only [ckvTime]
    convert h using 1
    norm_num
    field_simp

/-- **THEOREM** (centre, edge, normalisation). At `t = 0` the field is `(ℓ/2) ∂_t` at the centre,
vanishes on the edge `r = ℓ` (the bifurcation sphere), and has unit surface gravity there:
`∂_r ζ^t = −1` and `∂_t ζ^r = −1` at `r = ℓ`. For `0 ≤ r ≤ ℓ`, `0 ≤ ζ^t ≤ ℓ/2`. -/
theorem ckv_centre_edge {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ckvTime ℓ 0 0 = ℓ / 2 ∧ (∀ t, ckvRadial ℓ t 0 = 0) ∧ ckvTime ℓ 0 ℓ = 0 ∧ ckvRadial ℓ 0 ℓ = 0 ∧
      HasDerivAt (fun s => ckvTime ℓ 0 s) (-1) ℓ ∧ HasDerivAt (fun s => ckvRadial ℓ s ℓ) (-1) 0 ∧
      ∀ r, 0 ≤ r → r ≤ ℓ → 0 ≤ ckvTime ℓ 0 r ∧ ckvTime ℓ 0 r ≤ ℓ / 2 := by
  have hℓ0 := hℓ.ne'
  have h := ckv_equations hℓ0 0 ℓ
  have e : -ℓ / ℓ = -1 := by field_simp
  refine ⟨by simp [ckvTime]; field_simp, fun t => by simp [ckvRadial], by simp [ckvTime],
    by simp [ckvRadial], e ▸ h.2.2.2.2, e ▸ h.2.2.2.1, fun r hr0 hrℓ => ⟨?_, ?_⟩⟩
  · simp only [ckvTime]; apply div_nonneg <;> nlinarith
  · simp only [ckvTime]; rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The volume of a flat ball of radius `ℓ` in `d − 1` space dimensions, `Ω_{d−2} ℓ^{d−1}/(d − 1)`. -/
def ballVol (d : ℕ) (ℓ : ℝ) : ℝ := unitSphereArea (d - 1) * ℓ ^ (d - 1) / ((d : ℝ) - 1)

/-- **THEOREM** (`BallModularEnergy`'s coefficient is the ball's conformal Killing energy). The
coefficient `Ω_{d−2} ℓ^d/(d² − 1)` of Z's `BallModularEnergy` is exactly
`∫_ball ζ^t dV = ∫₀^ℓ Ω_{d−2} r^{d−2} ζ^t(0, r) dr` for the field normalised to unit surface
gravity. So the normalisation of `ζ` is already fixed by `BallModularEnergy`: no new freedom. -/
theorem coef_eq_integral {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ r in (0 : ℝ)..ℓ, unitSphereArea (d - 1) * r ^ (d - 2) * ckvTime ℓ 0 r =
      areaDeficitCoefficient d ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [areaDeficitCoefficient, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  generalize unitSphereArea (n + 1) = Ω
  have hfun : (fun r : ℝ => Ω * r ^ n * ckvTime ℓ 0 r) =
      fun r => Ω * ℓ / 2 * r ^ n - Ω / (2 * ℓ) * r ^ (n + 2) := by
    funext r; simp only [ckvTime]; field_simp; ring
  rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · have e : (((n + 2 : ℕ) : ℝ)) ^ 2 - 1 = ((n : ℝ) + 1) * ((n : ℝ) + 3) := by push_cast; ring
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    rw [e]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero, OfNat.ofNat_ne_zero]
    push_cast
    field_simp
    ring
  · exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow (n + 2))).intervalIntegrable _ _

/-- **THEOREM**. `ballVol d ℓ = ∫₀^ℓ Ω_{d−2} r^{d−2} dr`. -/
theorem ballVol_eq_integral {d : ℕ} (hd : 2 ≤ d) (ℓ : ℝ) :
    ∫ r in (0 : ℝ)..ℓ, unitSphereArea (d - 1) * r ^ (d - 2) = ballVol d ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [intervalIntegral.integral_const_mul, integral_pow, ballVol,
    show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  have e : (((n + 2 : ℕ) : ℝ)) - 1 = (n : ℝ) + 1 := by push_cast; ring
  rw [e]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero]
  ring

/-- **THEOREM**. `coef / V = ℓ/(d + 1)`: the mean of `ζ^t` over the ball. -/
theorem coef_div_vol {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    areaDeficitCoefficient d ℓ / ballVol d ℓ = ℓ / (d + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hΩ : 0 < unitSphereArea (n + 1) := unitSphereArea_pos (by omega)
  rw [areaDeficitCoefficient, ballVol, show n + 2 - 1 = n + 1 by omega]
  have e : (((n + 2 : ℕ) : ℝ)) ^ 2 - 1 = ((n : ℝ) + 1) * ((n : ℝ) + 3) := by push_cast; ring
  have e2 : (((n + 2 : ℕ) : ℝ)) - 1 = (n : ℝ) + 1 := by push_cast; ring
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
  rw [e, e2]
  push_cast
  field_simp
  ring

theorem ballVol_pos {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < ballVol d ℓ := by
  have hΩ : 0 < unitSphereArea (d - 1) := unitSphereArea_pos (by omega)
  have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  unfold ballVol
  exact div_pos (mul_pos hΩ (pow_pos hℓ _)) (by linarith)

/-- The boost charge per unit of the oscillators' energy, for matter whose energy `ε₀ H`
(`H = Σ n_p log p`, `ε₀` the one dimensionful unit) is spread evenly through the ball:
`u = ε₀ · coef/V`. -/
def ballUnit (d : ℕ) (ℓ ε₀ : ℝ) : ℝ := ε₀ * (areaDeficitCoefficient d ℓ / ballVol d ℓ)

theorem ballUnit_eq {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (ε₀ : ℝ) :
    ballUnit d ℓ ε₀ = ε₀ * ℓ / (d + 1) := by
  rw [ballUnit, coef_div_vol hd hℓ]; ring

/-- The matter's inverse temperature in the ball's own flow: `β(ℓ) = 2π u/ħ`. -/
def ballBeta (d : ℕ) (ℓ ε₀ ħ : ℝ) : ℝ := 2 * Real.pi * ballUnit d ℓ ε₀ / ħ

theorem ballBeta_eq {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) (ε₀ ħ : ℝ) :
    ballBeta d ℓ ε₀ ħ = 2 * Real.pi * ε₀ * ℓ / ((d + 1) * ħ) := by
  rw [ballBeta, ballUnit_eq hd hℓ]
  rcases eq_or_ne ħ 0 with h | h
  · simp [h]
  · field_simp

/-- **THEOREM** (step 1: the unit from the ball). Let the cut's energies be `E` (in units of `ε₀`)
and set `u = ballUnit d ℓ ε₀`. Then `gibbsBoost` is `ModularIsBoost` for the cut's state at
`β(ℓ) = 2π ε₀ ℓ/((d + 1) ħ)`, and for every state `σ` the boost charge it moves is exactly
`BallModularEnergy`'s, `coef · ΔT_tt`, with `ΔT_tt = ε₀ Δ⟨H⟩/V` the energy density of the change
spread through the ball. The identification of the ball's modular flow with its conformal boost
stays `ModularIsBoost` / `BallModularEnergy` (named). -/
theorem ball_unit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : ι → ℝ) {d : ℕ}
    (hd : 2 ≤ d) {ℓ ħ : ℝ} (hℓ : 0 < ℓ) (hħ : 0 < ħ) (ε₀ : ℝ) (σ : DensityMatrix ι) :
    2 * Real.pi * ballUnit d ℓ ε₀ / ħ = 2 * Real.pi * ε₀ * ℓ / ((d + 1) * ħ) ∧
    boostCharge (gibbsBoost E hħ (ballUnit d ℓ ε₀)) σ -
        boostCharge (gibbsBoost E hħ (ballUnit d ℓ ε₀)) (gibbs E (ballBeta d ℓ ε₀ ħ)) =
      areaDeficitCoefficient d ℓ *
        (ε₀ * (energy E σ - energy E (gibbs E (ballBeta d ℓ ε₀ ħ))) / ballVol d ℓ) := by
  refine ⟨ballBeta_eq hd hℓ ε₀ ħ, ?_⟩
  rw [boostCharge_gibbsBoost, boostCharge_gibbsBoost, ballUnit]
  have := (ballVol_pos hd hℓ).ne'
  field_simp

/-- **THEOREM** (the unit is not free). If a boost charge per unit energy `u` reproduces
`BallModularEnergy` for one change with `Δ⟨H⟩ ≠ 0`, then `u = ballUnit d ℓ ε₀`. -/
theorem ballUnit_unique {d : ℕ} {ℓ ε₀ u x : ℝ} (hx : x ≠ 0)
    (h : u * x = areaDeficitCoefficient d ℓ * (ε₀ * x / ballVol d ℓ)) : u = ballUnit d ℓ ε₀ := by
  rw [ballUnit]
  apply mul_right_cancel₀ hx
  rw [h]; ring

/-- **THEOREM** (the lead's factor as a bound). The even spread gives `u = ε₀ ℓ/(d + 1)`; matter
held at the centre would give `ε₀ ζ^t(0,0) = ε₀ ℓ/2`; since `0 ≤ ζ^t ≤ ℓ/2` on the ball (`ckv_centre_edge`), any
average of `ζ^t` over a radial profile lies in between (not formalised as an average). For `d ≥ 2`, `ε₀ > 0`: the even spread is strictly
below the centre value. -/
theorem ballUnit_lt_centre {d : ℕ} (hd : 2 ≤ d) {ℓ ε₀ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε₀) :
    ballUnit d ℓ ε₀ < ε₀ * ckvTime ℓ 0 0 := by
  rw [ballUnit_eq hd hℓ, (ckv_centre_edge hℓ).1]
  have : (2 : ℝ) < d + 1 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hε hℓ]

/-- The radius of the first fold: the ball whose matter sits at `β = 1`. -/
def foldRadius (d : ℕ) (ε₀ ħ : ℝ) : ℝ := (d + 1) * ħ / (2 * Real.pi * ε₀)

/-- **THEOREM** (a small ball's matter is on the hot side). `β(ℓ) ≤ 1` exactly when
`ℓ ≤ ℓ₁ = (d + 1) ħ/(2π ε₀)`; `β(ℓ₁) = 1`; and `β(ℓ) < ε` whenever `ℓ < ε ℓ₁`, so `β → 0` with the
ball. -/
theorem hot_iff_small {d : ℕ} (hd : 2 ≤ d) {ℓ ε₀ ħ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε₀) (hħ : 0 < ħ) :
    (ballBeta d ℓ ε₀ ħ ≤ 1 ↔ ℓ ≤ foldRadius d ε₀ ħ) ∧
      ballBeta d (foldRadius d ε₀ ħ) ε₀ ħ = 1 ∧
      ∀ ε > 0, ℓ < ε * foldRadius d ε₀ ħ → ballBeta d ℓ ε₀ ħ < ε := by
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hπ := Real.pi_pos
  have hR : 0 < foldRadius d ε₀ ħ := by unfold foldRadius; positivity
  refine ⟨?_, ?_, fun ε hε0 hlt => ?_⟩
  · rw [ballBeta_eq hd hℓ, div_le_one (by positivity), foldRadius, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · rw [ballBeta_eq hd hR, foldRadius]; field_simp
  · rw [ballBeta_eq hd hℓ, div_lt_iff₀ (by positivity)]
    rw [foldRadius] at hlt
    have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * Real.pi * ε₀)
    have e : 2 * Real.pi * ε₀ * (ε * ((d + 1) * ħ / (2 * Real.pi * ε₀))) = ε * ((d + 1) * ħ) := by
      field_simp
    linarith

end Unit

/-! ## Step 4: the window -/

section Window

/-- The signal of a ball in a rest frame: the modular energy `Q = (2π/ħ) coef q`,
`q = T_ab u^a u^b + X`. -/
def signal (d : ℕ) (ℓ ħ q : ℝ) : ℝ := 2 * Real.pi / ħ * areaDeficitCoefficient d ℓ * q

/-- **THEOREM** (the rounding, relative to the signal). With one link's rounding `τ = a` and
`8πG = 2πa/(ħE)` (`WholeLinkBall.eightPiG`), the rounding term of `einstein_remainder` is the
signal `8πG q` divided by `k = Q/E`, the number of whole links the signal moves:
`a/coef = (E/Q) · (2πa/(ħE)) q`. -/
theorem rounding_relative {d : ℕ} (hd : 2 ≤ d) {ℓ ħ q a E : ℝ} (hℓ : 0 < ℓ) (hħ : 0 < ħ)
    (hq : 0 < q) (hE : 0 < E) :
    a / areaDeficitCoefficient d ℓ = E / signal d ℓ ħ q * (2 * Real.pi * a / (ħ * E) * q) := by
  have hc := areaDeficitCoefficient_pos hd hℓ
  have hπ := Real.pi_pos
  rw [signal]
  field_simp

/-- **THEOREM** (as the ball shrinks the links stop). For `q > 0` there is `ℓ₀ > 0` such that every
ball with `ℓ < ℓ₀` has signal below one link, `Q(ℓ) < E`: no whole link moves (AD's rounding). -/
theorem links_stop {d : ℕ} (hd : 2 ≤ d) {ħ q E : ℝ} (hħ : 0 < ħ) (hq : 0 < q) (hE : 0 < E) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ → signal d ℓ ħ q < E := by
  set A := 2 * Real.pi / ħ * areaDeficitCoefficient d 1 * q
  have hA : 0 < A := by
    have := areaDeficitCoefficient_pos hd one_pos
    have := Real.pi_pos
    positivity
  have hsig : ∀ ℓ, signal d ℓ ħ q = A * ℓ ^ d := by
    intro ℓ; simp only [signal, A, areaDeficitCoefficient]; ring
  refine ⟨min 1 (E / A), lt_min one_pos (div_pos hE hA), fun ℓ hℓ hlt => ?_⟩
  rw [hsig]
  have h1 : ℓ < 1 := hlt.trans_le (min_le_left _ _)
  have h2 : ℓ < E / A := hlt.trans_le (min_le_right _ _)
  have hp : ℓ ^ d ≤ ℓ := by
    calc ℓ ^ d ≤ ℓ ^ 1 := pow_le_pow_of_le_one hℓ.le h1.le (by omega)
      _ = ℓ := pow_one ℓ
  rw [lt_div_iff₀ hA] at h2
  nlinarith

theorem signal_mono {d : ℕ} (hd : 2 ≤ d) {ℓ ℓ' ħ q : ℝ} (hℓ : 0 < ℓ) (hle : ℓ ≤ ℓ') (hħ : 0 < ħ)
    (hq : 0 ≤ q) : signal d ℓ ħ q ≤ signal d ℓ' ħ q := by
  have hΩ : 0 < unitSphereArea (d - 1) := unitSphereArea_pos (by omega)
  have hden : 0 < (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hπ := Real.pi_pos
  simp only [signal, areaDeficitCoefficient]
  have := pow_le_pow_left₀ hℓ.le hle d
  have h2 : unitSphereArea (d - 1) * ℓ ^ d / ((d : ℝ) ^ 2 - 1) ≤
      unitSphereArea (d - 1) * ℓ' ^ d / ((d : ℝ) ^ 2 - 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hΩ.le) hden.le
  have h3 : 0 ≤ 2 * Real.pi / ħ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) hq

/-- **THEOREM** (step 4: the window). A ball whose matter is on the hot side (`β(ℓ) ≤ 1`) and whose
signal moves at least `K` whole links (`Q/E ≥ K`, relative rounding `≤ 1/K`) exists exactly when
the ball of the first fold already does: `K ≤ Q(ℓ₁)/E`. -/
theorem window {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q E K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀) (hq : 0 < q)
    (hE : 0 < E) :
    (∃ ℓ > 0, K ≤ signal d ℓ ħ q / E ∧ ballBeta d ℓ ε₀ ħ ≤ 1) ↔
      K ≤ signal d (foldRadius d ε₀ ħ) ħ q / E := by
  have hR : 0 < foldRadius d ε₀ ħ := by
    unfold foldRadius; have := Real.pi_pos; positivity
  constructor
  · rintro ⟨ℓ, hℓ, hK, hβ⟩
    have hle := ((hot_iff_small hd hℓ hε hħ).1).mp hβ
    exact hK.trans (div_le_div_of_nonneg_right (signal_mono hd hℓ hle hħ hq.le) hE.le)
  · intro h
    exact ⟨_, hR, h, ((hot_iff_small hd hR hε hħ).2.1).le⟩

/-- **THEOREM** (step 4 in `d = 4`). With `coef = 4π ℓ⁴/15` and `ℓ₁ = 5ħ/(2π ε₀)`, the window is
nonempty exactly when `15 K E ħ (2π ε₀)⁴ ≤ 8π² q (5ħ)⁴`, i.e.
`q ≥ (15 K E/(8π²)) (2π/5)⁴ ε₀⁴/ħ³` (units with `c = 1`). -/
theorem window_four {ħ ε₀ q E K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀) (hq : 0 < q) (hE : 0 < E) :
    (∃ ℓ > 0, K ≤ signal 4 ℓ ħ q / E ∧ ballBeta 4 ℓ ε₀ ħ ≤ 1) ↔
      15 * K * E * ħ * (2 * Real.pi * ε₀) ^ 4 ≤ 8 * Real.pi ^ 2 * q * (5 * ħ) ^ 4 := by
  rw [window (by norm_num) hħ hε hq hE, signal, foldRadius,
    Unification.Geometry.SmallBall.areaDeficitCoefficient_four]
  have hπ := Real.pi_pos
  rw [le_div_iff₀ hE]
  have e : 2 * Real.pi / ħ * (4 * Real.pi * (((4 : ℕ) + 1 : ℝ) * ħ / (2 * Real.pi * ε₀)) ^ 4 / 15) *
      q = 8 * Real.pi ^ 2 * q * (5 * ħ) ^ 4 / (15 * ħ * (2 * Real.pi * ε₀) ^ 4) := by
    push_cast; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **THEOREM** (the signal is `β` times the ball's energy in quanta). For `ε₀ ≠ 0`,
`Q(ℓ) = β(ℓ) · (q V(ℓ)/ε₀)`: the modular energy the ball's signal moves is its inverse temperature
times the matter energy in the ball counted in units of `ε₀`. At the first fold (`β = 1`) one nat
of modular energy is one quantum `ε₀`. -/
theorem signal_eq_beta_quanta {d : ℕ} (hd : 2 ≤ d) {ℓ ħ ε₀ q : ℝ} (hℓ : 0 < ℓ) (hε : ε₀ ≠ 0) :
    signal d ℓ ħ q = ballBeta d ℓ ε₀ ħ * (q * ballVol d ℓ / ε₀) := by
  have hV := (ballVol_pos hd hℓ).ne'
  rw [signal, ballBeta, ballUnit]
  field_simp

/-- **THEOREM** (step 4, the window in plain terms). A ball whose matter is on the hot side and
whose signal moves at least `K` links exists exactly when the first-fold ball `ℓ₁` holds at least
`K E` quanta of matter energy: `K E ≤ q V(ℓ₁)/ε₀`. -/
theorem window_quanta {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q E K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hE : 0 < E) :
    (∃ ℓ > 0, K ≤ signal d ℓ ħ q / E ∧ ballBeta d ℓ ε₀ ħ ≤ 1) ↔
      K * E ≤ q * ballVol d (foldRadius d ε₀ ħ) / ε₀ := by
  have hR : 0 < foldRadius d ε₀ ħ := by
    unfold foldRadius; have := Real.pi_pos; positivity
  rw [window hd hħ hε hq hE, signal_eq_beta_quanta hd hR hε.ne',
    (hot_iff_small hd hR hε hħ).2.1, one_mul, le_div_iff₀ hE]

end Window

/-! ## Whole links: the matter state that moves exactly `k` links -/

section WholeLinks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **THEOREM** (entropy at fixed energy runs continuously). Two diagonal laws `w₀`, `w₁` with the
same mean energy `x`: every entropy between theirs is the entropy of a diagonal state of energy `x`
(a mixture of the two). -/
theorem exists_entropy_between (E : ι → ℝ) (w₀ w₁ : ι → ℝ) (h0 : ∀ c, 0 ≤ w₀ c)
    (h1 : ∀ c, 0 ≤ w₁ c) (s0 : ∑ c, w₀ c = 1) (s1 : ∑ c, w₁ c = 1)
    (hx : ∑ c, w₀ c * E c = ∑ c, w₁ c * E c) {s : ℝ}
    (hs0 : ∑ c, Real.negMulLog (w₀ c) ≤ s) (hs1 : s ≤ ∑ c, Real.negMulLog (w₁ c)) :
    ∃ σ : DensityMatrix ι, energy E σ = ∑ c, w₁ c * E c ∧ vonNeumannEntropy σ = s := by
  set mix : ℝ → ι → ℝ := fun t c => (1 - t) * w₀ c + t * w₁ c
  set f : ℝ → ℝ := fun t => ∑ c, Real.negMulLog (mix t c)
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum _ fun c _ => Real.continuous_negMulLog.comp (by fun_prop)
  have hmem : s ∈ Set.Icc (f 0) (f 1) := ⟨by simpa [f, mix] using hs0, by simpa [f, mix] using hs1⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
  have hq : ∀ c, 0 ≤ mix t c := fun c => by
    have := h0 c; have := h1 c
    simp only [mix]; nlinarith [ht.1, ht.2]
  have hs : ∑ c, mix t c = 1 := by
    simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, s0, s1]; ring
  refine ⟨diagState (mix t) hq hs, ?_, ?_⟩
  · rw [energy_diagState]
    simp only [mix, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hx]; ring
  · rw [Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal _ (mix t) rfl]
    exact hft

end WholeLinks

section PrimeLinks

open Unification.Primes Unification.CondensationAxis

/-- **THEOREM** (step 2 with whole links, hot side). For `0 < β ≤ 1`, `0 < r ≤ 1`, `Q ≥ 0` and a
link entanglement `e > 0` there is a qubit prime cut `S`, a number of links `k`, and a state `σ` of
the cut that moves modular energy exactly `β Δ⟨H⟩ = Q`, takes exactly `k` links' entanglement,
`ΔS = e k`, and so (first law) has remainder `D(σ ‖ ρ_β) = Q − e k`, with `Q − e k ≤ r Q + e`. -/
theorem hot_side_whole_links {β r Q e : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hQ : 0 ≤ Q) (he : 0 < e) :
    ∃ (S : Finset Nat.Primes) (k : ℕ) (σ : DensityMatrix (Config S 1)),
      β * (energy (cutEnergy S 1) σ - meanE (cutEnergy S 1) β) = Q ∧
      vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S 1) β) = e * k ∧
      quantumRelEnt σ (gibbs (cutEnergy S 1) β) = Q - e * k ∧
      Q - e * k ≤ r * Q + e := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := r * β ^ 2 * (Real.log 2 ^ 2 / 4)
  have hc : 0 < c := by positivity
  obtain ⟨S, hS⟩ := exists_recipSum_ge (max (Q / c) (2 * Real.log 2 + 1))
  have hS1 : Q / c ≤ recipSum S := (le_max_left _ _).trans hS
  have hS2 : 2 * Real.log 2 + 1 ≤ recipSum S := (le_max_right _ _).trans hS
  -- the Gibbs witness
  set b := (1 - r) * β
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) hβ0.le
  have hbβ : b ≤ β := by nlinarith
  have hdrop := meanE_drop_ge S hb0 hbβ hβ1
  have hQle : Q ≤ β * (meanE (cutEnergy S 1) b - meanE (cutEnergy S 1) β) := by
    have h1 : Q ≤ c * recipSum S := by rwa [div_le_iff₀ hc, mul_comm] at hS1
    have h2 : c * recipSum S = β * ((β - b) * (Real.log 2 ^ 2 / 4 * recipSum S)) := by
      simp only [c, b]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdrop hβ0.le)
  obtain ⟨b', hb', he', h0, hD⟩ := gibbs_witness (cutEnergy S 1) hβ0 hbβ hQ hQle
  have hrb : (β - b) / β = r := by simp only [b]; field_simp; ring
  rw [hrb] at hD
  set E := cutEnergy S 1
  set ρ := gibbs E β
  set dS := vonNeumannEntropy (gibbs E b') - vonNeumannEntropy ρ
  have hfl := first_law_gibbs E β (gibbs E b')
  have hdS : dS = Q - quantumRelEnt (gibbs E b') ρ := by
    simp only [dS, ρ]; rw [hfl, energy_gibbs E β, he']
  have hdS0 : 0 ≤ dS := by rw [hdS]; nlinarith
  -- whole links
  set k := ⌊dS / e⌋₊
  have hk1 : e * k ≤ dS := by
    have := Nat.floor_le (div_nonneg hdS0 he.le)
    rw [le_div_iff₀ he] at this; linarith
  have hk2 : dS < e * (k + 1) := by
    have := Nat.lt_floor_add_one (dS / e)
    rw [div_lt_iff₀ he] at this; linarith
  -- the cut's own entropy is at least `ln 2`
  have hSρ : Real.log 2 ≤ vonNeumannEntropy ρ := by
    have := logPartition_cut_ge S (N := 1) le_rfl hβ0.le hβ1
    have hm := meanE_nonneg E (cutEnergy_nonneg S 1) β
    rw [entropy_gibbs]
    nlinarith
  -- two configurations: empty and top
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [recipSum, hne] at hS2
    linarith
  set g : Config S 1 := fun _ => 0
  set tp : Config S 1 := top S 1
  have hθ : 0 < logSum S := by
    have := logSum_ge S
    have : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
    nlinarith
  have hgt : g ≠ tp := by
    intro h
    obtain ⟨p, hp⟩ := hSne
    have := congrFun h ⟨p, hp⟩
    simp [g, tp, top] at this
  have hEg : E g = 0 := by simp [E, g, cutEnergy]
  have hEt : E tp = logSum S := by simpa using cutEnergy_top S 1
  set x := meanE E b'
  have hx0 : 0 ≤ x := meanE_nonneg E (cutEnergy_nonneg S 1) b'
  have hxθ : x ≤ logSum S := by
    have := meanE_le_half S 1 (le_trans hb0 hb'.1)
    simp only [Nat.cast_one, one_mul] at this
    linarith
  set lam := x / logSum S
  have hl0 : 0 ≤ lam := div_nonneg hx0 hθ.le
  have hl1 : lam ≤ 1 := (div_le_one hθ).mpr hxθ
  set w₀ : Config S 1 → ℝ := fun d =>
    lam * (if d = tp then 1 else 0) + (1 - lam) * (if d = g then 1 else 0)
  have hw0 : ∀ d, 0 ≤ w₀ d := fun d => by
    simp only [w₀]; split_ifs <;> nlinarith
  have hs0 : ∑ d, w₀ d = 1 := by
    simp only [w₀, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]; ring
  have hx0' : ∑ d, w₀ d * E d = x := by
    simp only [w₀, add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hEg, hEt, mul_zero,
      add_zero]
    simp only [lam]; field_simp
  have hH0 : ∑ d, Real.negMulLog (w₀ d) = Real.binEntropy lam := by
    rw [Finset.sum_eq_add tp g hgt.symm]
    · simp only [w₀, ite_eq_right hgt.symm, ite_eq_right hgt, mul_zero, add_zero, zero_add, ite_true, mul_one]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    · intro d _ hd
      simp [w₀, hd.1, hd.2]
    · simp
    · simp
  have hx1 : ∑ d, prob E b' d * E d = x := rfl
  have hH1 : ∑ d, Real.negMulLog (prob E b' d) = vonNeumannEntropy (gibbs E b') :=
    (Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ rfl).symm
  obtain ⟨σ, hσE, hσS⟩ := exists_entropy_between E w₀ (prob E b') hw0 (fun d => (prob_pos E b' d).le)
    hs0 (sum_prob E b') (by rw [hx0', hx1]) (s := vonNeumannEntropy ρ + e * k)
    (by
      rw [hH0]
      have := Real.binEntropy_le_log_two (p := lam)
      have := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)
      linarith)
    (by rw [hH1]; simp only [dS] at hk1; linarith)
  have hEσ : energy E σ = x := by rw [hσE, hx1]
  have hQσ : β * (energy E σ - meanE E β) = Q := by
    rw [hEσ]; rwa [energy_gibbs] at he'
  have hflσ := first_law_gibbs E β σ
  rw [energy_gibbs] at hflσ
  refine ⟨S, k, σ, hQσ, by rw [hσS]; ring, ?_, ?_⟩
  · rw [hσS] at hflσ; simp only [ρ] at hflσ ⊢; linarith
  · rw [hdS] at hk2; linarith

end PrimeLinks

/-! ## In the ball -/

section InBall

open UnboundedModes.WholeLinkBall

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
  (B : WholeLinkBall d A ι)

/-- **THEOREM** (the remainder is fixed by the links). Under `SectorIsArea` and `BallModularEnergy`
the remainder in a rest frame is the signal less the links' entanglement:
`D(σ_u ‖ ρ) = Q_u − E k`, `Q_u = (2π/ħ) coef (T(u,u) + X)`, `k = −linkGain`. -/
theorem remainder_eq (hA : B.SectorIsArea) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) :
    B.remainder u = signal d B.ℓ B.ħ (u ⬝ᵥ (B.stress *ᵥ u) + B.X) - B.E * (-(B.linkGain u : ℝ)) := by
  have h := B.whole_link_equation hA hu
  rw [hK u hu] at h
  rw [signal]; linarith

/-- **THEOREM** (Einstein's time–time equation, relative error). Under `SectorIsArea`,
`LinkDeficit a` (one link's rounding) and `BallModularEnergy`, in a rest frame with
`q = T(u,u) + X > 0` and remainder `D ≤ r Q_u`:
`|(G + λg)(u,u) − 8πG q| ≤ 8πG q (E/Q_u + r)`. `E/Q_u` is one over the number of whole links the
signal moves; `r` is the matter's share. -/
theorem einstein_relative (hd : 2 ≤ d) (hA : B.SectorIsArea) (hD : B.LinkDeficit B.a)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hq : 0 < u ⬝ᵥ (B.stress *ᵥ u) + B.X) {r : ℝ}
    (hr : B.remainder u ≤ r * signal d B.ℓ B.ħ (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) *
        (B.E / signal d B.ℓ B.ħ (u ⬝ᵥ (B.stress *ᵥ u) + B.X) + r) := by
  have h := B.einstein_remainder hd hA hD hK hu
  set q := u ⬝ᵥ (B.stress *ᵥ u) + B.X
  have hc : 0 < areaDeficitCoefficient d B.ℓ := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hE := B.E_pos
  have ha := B.a_pos
  have hħ := B.ħ_pos
  have hπ := Real.pi_pos
  have hmono : (B.a + B.a / B.E * B.remainder u) / areaDeficitCoefficient d B.ℓ ≤
      (B.a + B.a / B.E * (r * signal d B.ℓ B.ħ q)) / areaDeficitCoefficient d B.ℓ := by
    apply div_le_div_of_nonneg_right _ hc.le
    have := mul_le_mul_of_nonneg_left hr (div_pos ha hE).le
    linarith
  refine h.trans (hmono.trans (le_of_eq ?_))
  rw [B.eightPiG, signal]
  field_simp

end InBall

/-! ## Capstone: a small ball's matter is on the hot side -/

/-- **THEOREM** (steps 1, 2 and 4 together). Let `d ≥ 2`, `ħ, ε₀ > 0`, `q = T(u,u) + X > 0`, a link
entanglement `e > 0`, `K > 0` and `0 < r ≤ 1`. If the window is open, `K ≤ Q(ℓ₁)/e`, then there is a
ball radius `ℓ` with the ball's matter on the hot side (`β(ℓ) ≤ 1`) and signal moving at least `K`
links, and a qubit prime cut `S`, a number of links `k` and a matter state `σ` such that: the
modular energy moved is exactly the ball's signal `Q(ℓ) = (2π/ħ) coef q` (`BallModularEnergy`'s
charge, with the unit `ballUnit`), the entanglement taken is exactly `k` links, `ΔS = e k`, and the
remainder `D = Q − e k` is at most `(r + 1/K) Q`. -/
theorem small_ball_hot_side {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q e K r : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (he : 0 < e) (hK : 0 < K) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hwin : K ≤ signal d (foldRadius d ε₀ ħ) ħ q / e) :
    ∃ ℓ > 0, ballBeta d ℓ ε₀ ħ ≤ 1 ∧ K ≤ signal d ℓ ħ q / e ∧
      ∃ (S : Finset Nat.Primes) (k : ℕ) (σ : DensityMatrix (Config S 1)),
        ballBeta d ℓ ε₀ ħ * (energy (cutEnergy S 1) σ - meanE (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) =
          signal d ℓ ħ q ∧
        vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) =
          e * k ∧
        quantumRelEnt σ (gibbs (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) = signal d ℓ ħ q - e * k ∧
        signal d ℓ ħ q - e * k ≤ (r + 1 / K) * signal d ℓ ħ q := by
  obtain ⟨ℓ, hℓ, hKℓ, hβ⟩ := (window hd hħ hε hq he).mpr hwin
  have hβ0 : 0 < ballBeta d ℓ ε₀ ħ := by
    rw [ballBeta_eq hd hℓ]; have := Real.pi_pos; positivity
  have hQ : 0 < signal d ℓ ħ q := by
    have := areaDeficitCoefficient_pos hd hℓ; have := Real.pi_pos
    unfold signal; positivity
  obtain ⟨S, k, σ, h1, h2, h3, h4⟩ := hot_side_whole_links hβ0 hβ hr0 hr1 hQ.le he
  refine ⟨ℓ, hℓ, hβ, hKℓ, S, k, σ, h1, h2, h3, h4.trans ?_⟩
  have : e ≤ signal d ℓ ħ q / K := by
    rw [le_div_iff₀ hK]; rw [le_div_iff₀ he] at hKℓ; linarith
  have h5 : signal d ℓ ħ q / K = 1 / K * signal d ℓ ħ q := by ring
  nlinarith

end

end Unification.RegistrationCore.HotSide

#print axioms Unification.RegistrationCore.HotSide.hasDerivAt_logPartition
#print axioms Unification.RegistrationCore.HotSide.continuous_meanE
#print axioms Unification.RegistrationCore.HotSide.meanE_antitone'
#print axioms Unification.RegistrationCore.HotSide.relEnt_gibbs_gibbs
#print axioms Unification.RegistrationCore.HotSide.logPartition_tangent
#print axioms Unification.RegistrationCore.HotSide.relEnt_gibbs_le
#print axioms Unification.RegistrationCore.HotSide.gibbs_witness
#print axioms Unification.RegistrationCore.HotSide.weight_sum
#print axioms Unification.RegistrationCore.HotSide.partition_sum
#print axioms Unification.RegistrationCore.HotSide.logPartition_sum
#print axioms Unification.RegistrationCore.HotSide.meanE_sum
#print axioms Unification.RegistrationCore.HotSide.varE_sum
#print axioms Unification.RegistrationCore.HotSide.relEnt_gibbs_sum
#print axioms Unification.RegistrationCore.HotSide.cutEnergy_eq_sum
#print axioms Unification.RegistrationCore.HotSide.recipSum_eq
#print axioms Unification.RegistrationCore.HotSide.exists_recipSum_ge
#print axioms Unification.RegistrationCore.HotSide.log_two_le_modeEnergy
#print axioms Unification.RegistrationCore.HotSide.occ_bounds
#print axioms Unification.RegistrationCore.HotSide.meanE_qubit
#print axioms Unification.RegistrationCore.HotSide.varE_qubit
#print axioms Unification.RegistrationCore.HotSide.qubit_bounds
#print axioms Unification.RegistrationCore.HotSide.varE_cut_ge
#print axioms Unification.RegistrationCore.HotSide.meanE_cut_ge
#print axioms Unification.RegistrationCore.HotSide.logPartition_cut_ge
#print axioms Unification.RegistrationCore.HotSide.logPartition_bounded_iff
#print axioms Unification.RegistrationCore.HotSide.meanE_drop_ge
#print axioms Unification.RegistrationCore.HotSide.hot_side_room
#print axioms Unification.RegistrationCore.HotSide.logPartition_copies
#print axioms Unification.RegistrationCore.HotSide.meanE_copies
#print axioms Unification.RegistrationCore.HotSide.varE_copies
#print axioms Unification.RegistrationCore.HotSide.relEnt_copies
#print axioms Unification.RegistrationCore.HotSide.varE_pos
#print axioms Unification.RegistrationCore.HotSide.many_systems
#print axioms Unification.RegistrationCore.HotSide.ckv_equations
#print axioms Unification.RegistrationCore.HotSide.ckv_centre_edge
#print axioms Unification.RegistrationCore.HotSide.coef_eq_integral
#print axioms Unification.RegistrationCore.HotSide.ballVol_eq_integral
#print axioms Unification.RegistrationCore.HotSide.coef_div_vol
#print axioms Unification.RegistrationCore.HotSide.ballVol_pos
#print axioms Unification.RegistrationCore.HotSide.ballUnit_eq
#print axioms Unification.RegistrationCore.HotSide.ballBeta_eq
#print axioms Unification.RegistrationCore.HotSide.ball_unit
#print axioms Unification.RegistrationCore.HotSide.ballUnit_unique
#print axioms Unification.RegistrationCore.HotSide.ballUnit_lt_centre
#print axioms Unification.RegistrationCore.HotSide.hot_iff_small
#print axioms Unification.RegistrationCore.HotSide.rounding_relative
#print axioms Unification.RegistrationCore.HotSide.links_stop
#print axioms Unification.RegistrationCore.HotSide.signal_mono
#print axioms Unification.RegistrationCore.HotSide.window
#print axioms Unification.RegistrationCore.HotSide.window_four
#print axioms Unification.RegistrationCore.HotSide.signal_eq_beta_quanta
#print axioms Unification.RegistrationCore.HotSide.window_quanta
#print axioms Unification.RegistrationCore.HotSide.exists_entropy_between
#print axioms Unification.RegistrationCore.HotSide.hot_side_whole_links
#print axioms Unification.RegistrationCore.HotSide.remainder_eq
#print axioms Unification.RegistrationCore.HotSide.einstein_relative
#print axioms Unification.RegistrationCore.HotSide.small_ball_hot_side
