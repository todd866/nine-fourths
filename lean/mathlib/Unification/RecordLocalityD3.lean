import Unification.Foundations
import Unification.CrossDomainInterlock
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spatial Dimension `d = 3` from Green's Function Locality & Virial Bound-Record Stability

Formalizes the radial Green's function locality criterion (showing why 1D/2D potentials are
non-decaying and all-to-all) together with virial bound-record stability, interlocking the unique
`d = 3` coexistence dimension directly into `Unification.Foundations` and
`Unification.CrossDomainInterlock`:

1. **Radial Green's Function Locality & 1D Infinite-Dimensionality:**
   - `radialGreen d r`: `r` (`d = 1`), `Real.log r` (`d = 2`), `r ^ (2 - d)` (`d ≥ 3`).
   - `radialGreen_tendsto_zero_iff`: for `1 ≤ d`, `radialGreen d r → 0` as `r → ∞` **iff** `3 ≤ d`.
   - `oneD_all_to_all_constant_force`: in `d = 1`, `deriv (radialGreen 1) r = 1` everywhere —
     every mark couples to every other mark with undiminished, distance-independent force
     (all-to-all mean-field graph, effectively infinite-dimensional).
   - `radialGreen_deriv_decay_ge_two`: explicit spatial force derivative in `d ≥ 2`.

2. **Virial Bound-Record Criterion:**
   - For attractive radial potential `V_d(r) = -κ r^(2-d)` (`κ, r > 0`), the circular-orbit
     total mechanical energy from `2 T_kin = r V_d'(r)` is
     `virialCircularEnergy d κ r = ((d - 4) / 2) κ r^(2 - d)`.
   - `virial_bound_energy_neg_iff`: `virialCircularEnergy d κ r < 0 ↔ d < 4`
     (with marginal scale-invariant `E = 0` collapse at `d = 4` and positive unbound energy
     for `d ≥ 5`).

3. **Unique Coexistence (`d = 3`) & Root Weyl / Horizon Interlock:**
   - `locality_and_binding_unique_d3`: for `1 ≤ d`, locality (`radialGreen d → 0`) AND
     strict Virial binding (`virialCircularEnergy d < 0`) hold **if and only if `d = 3`**.
   - `d3_locality_binding_fixes_nine_fourths_and_ckn`: deriving `d = 3` cleanly from locality +
     binding (with **zero free dimension knob** `d`), `Foundations.kolmogorov_weyl_modeCount_eq_nine_fourths`
     gives **`Re ^ (9 / 4)`**, `Foundations.ckn_weyl_modeCount_and_vacuum_density` gives
     **`(L / ℓ_P) ^ (3 / 2)`**, and `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap`
     gives the **`N_H ^ (1 / 9)`** slice-vs-container Reynolds advantage.
   - Explicit `I2` dimension countermodels (`countermodel_d1_nonlocal`, `countermodel_d2_nonlocal`,
     `countermodel_d4_unbound_and_wrong_weyl_exp`).
-/

namespace Unification.RecordLocalityD3

open Filter Topology

/-! ## Part 1: Radial Green's Function Locality & 1D All-to-All Coupling -/

/-- Radial Green's function (point-source potential up to normalization constant) in `d` spatial
    dimensions: linear growth `r` in `d = 1`, logarithmic growth `log r` in `d = 2`, and
    power-law decay `r^(2 - d)` for `d ≥ 3`. -/
noncomputable def radialGreen : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun r => r
  | 2 => Real.log
  | d => fun r => r ^ (2 - (d : ℝ))

theorem radialGreen_of_ge_three {d : ℕ} (hd : 3 ≤ d) (r : ℝ) :
    radialGreen d r = r ^ (2 - (d : ℝ)) := by
  rcases d with _ | _ | _ | k
  · omega
  · omega
  · omega
  · rfl

/-- **Green's Function Locality Criterion:** For `1 ≤ d`, `radialGreen d r → 0` as `r → ∞`
    **if and only if** `3 ≤ d`. Thus `d = 1` (linear) and `d = 2` (logarithmic) fail spatial
    separability of records. -/
theorem radialGreen_tendsto_zero_iff {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (radialGreen d) atTop (𝓝 0) ↔ 3 ≤ d := by
  constructor
  · intro ht
    by_contra hlt
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with rfl | rfl
    · have hid : Tendsto (radialGreen 1) atTop atTop := tendsto_id
      exact not_tendsto_atTop_of_tendsto_nhds ht hid
    · have hlog : Tendsto (radialGreen 2) atTop atTop := Real.tendsto_log_atTop
      exact not_tendsto_atTop_of_tendsto_nhds ht hlog
  · intro hd3
    have hpos : 0 < (d : ℝ) - 2 := by
      have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hrpow : Tendsto (fun r : ℝ => r ^ (-((d : ℝ) - 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hpos
    refine hrpow.congr fun r => ?_
    rw [radialGreen_of_ge_three hd3]
    congr 1
    ring

/-- **1D Record is Infinite-Dimensional (All-to-All Coupling):**
    In `d = 1`, `radialGreen 1 r = r` has constant derivative `1` everywhere: the force between any
    two marks never decays with distance (`deriv (radialGreen 1) r₁ = deriv (radialGreen 1) r₂`),
    coupling all sites in a complete mean-field graph. -/
theorem oneD_all_to_all_constant_force :
    (∀ r : ℝ, HasDerivAt (radialGreen 1) 1 r ∧ deriv (radialGreen 1) r = 1) ∧
    (∀ r₁ r₂ : ℝ, deriv (radialGreen 1) r₁ = deriv (radialGreen 1) r₂) := by
  have hhas : ∀ r : ℝ, HasDerivAt (radialGreen 1) 1 r := fun r => by
    change HasDerivAt id 1 r
    exact hasDerivAt_id r
  refine ⟨fun r => ⟨hhas r, (hhas r).deriv⟩, fun r₁ r₂ => ?_⟩
  rw [(hhas r₁).deriv, (hhas r₂).deriv]

/-- Explicit derivative formula for `radialGreen d` (`d ≥ 2`, `r > 0`): `1 / r` in `2D` and
    `(2 - d) r^(1 - d)` in `d ≥ 3`. -/
theorem radialGreen_deriv_decay_ge_two {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialGreen d)
      (if d = 2 then r⁻¹ else (2 - (d : ℝ)) * r ^ (1 - (d : ℝ))) r := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · simp only [↓reduceIte]
    exact Real.hasDerivAt_log hr.ne'
  · have hd3 : 3 ≤ d := hgt
    have hne2 : d ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    have hfn : radialGreen d = fun x : ℝ => x ^ (2 - (d : ℝ)) :=
      funext (radialGreen_of_ge_three hd3)
    rw [hfn]
    have hpow := (hasDerivAt_id r).rpow_const (Or.inl hr.ne') (p := 2 - (d : ℝ))
    convert hpow using 1
    · ext x
      rfl
    · rw [one_mul]
      congr 2
      ring

/-! ## Part 2: Virial Bound-Record Criterion & Unique Coexistence at `d = 3` -/

/-- Virial circular-orbit mechanical energy `E_circ = T_kin + V` for attractive potential
    `V(r) = -κ r^(2-d)` (`κ > 0`, `r > 0`): from `2 T_kin = r V'(r) = (d - 2) κ r^(2 - d)`,
    `E_circ = ((d - 4) / 2) κ r^(2 - d)`. -/
noncomputable def virialCircularEnergy (d : ℕ) (κ r : ℝ) : ℝ :=
  (((d : ℝ) - 4) / 2) * κ * r ^ (2 - (d : ℝ))

/-- Exact decomposition `T_kin + V = virialCircularEnergy d κ r`. -/
theorem virialCircularEnergy_eq_kinetic_plus_potential (d : ℕ) (κ r : ℝ) :
    (((d : ℝ) - 2) / 2) * κ * r ^ (2 - (d : ℝ)) + (-(κ * r ^ (2 - (d : ℝ)))) =
      virialCircularEnergy d κ r := by
  unfold virialCircularEnergy
  ring

/-- **Virial Bound-Record Criterion:** A bound circular record has strictly negative energy
    (`virialCircularEnergy d κ r < 0`) **if and only if `d < 4`**.
    At `d = 4` (`virialCircularEnergy 4 κ r = 0`), binding vanishes identically; for `d ≥ 5`,
    energy is strictly positive (unbound). -/
theorem virial_bound_energy_neg_iff (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    virialCircularEnergy d κ r < 0 ↔ d < 4 := by
  have hpow : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hpos : 0 < κ * r ^ (2 - (d : ℝ)) := mul_pos hκ hpow
  unfold virialCircularEnergy
  rw [mul_assoc]
  constructor
  · intro hneg
    by_contra hge
    have hd4 : 4 ≤ d := by omega
    have hcoeff : 0 ≤ ((d : ℝ) - 4) / 2 := by
      have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      linarith
    have hnonneg : 0 ≤ (((d : ℝ) - 4) / 2) * (κ * r ^ (2 - (d : ℝ))) :=
      mul_nonneg hcoeff hpos.le
    linarith
  · intro hlt
    have hcoeff : ((d : ℝ) - 4) / 2 < 0 := by
      have : (d : ℝ) < (4 : ℝ) := by exact_mod_cast hlt
      linarith
    exact mul_neg_of_neg_of_pos hcoeff hpos

@[simp]
theorem virialCircularEnergy_four (κ r : ℝ) : virialCircularEnergy 4 κ r = 0 := by
  simp [virialCircularEnergy]

theorem virialCircularEnergy_gt_four {d : ℕ} (hd : 5 ≤ d) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < virialCircularEnergy d κ r := by
  have hpow : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hd_r : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold virialCircularEnergy
  have hcoeff : 0 < ((d : ℝ) - 4) / 2 := by linarith
  positivity

/-- **Unique Coexistence Dimension (`d = 3`):**
    Among physical integer spatial dimensions `1 ≤ d`, separable local records (Green's function
    decays at infinity: `Tendsto (radialGreen d) atTop (𝓝 0)`) AND strictly bound records
    (`∀ κ r > 0, virialCircularEnergy d κ r < 0`) hold simultaneously **if and only if `d = 3`**. -/
theorem locality_and_binding_unique_d3 {d : ℕ} (hd : 1 ≤ d) :
    (Tendsto (radialGreen d) atTop (𝓝 0) ∧
      ∀ κ r : ℝ, 0 < κ → 0 < r → virialCircularEnergy d κ r < 0) ↔ d = 3 := by
  constructor
  · rintro ⟨hloc, hbind⟩
    have h3 : 3 ≤ d := (radialGreen_tendsto_zero_iff hd).mp hloc
    have h4 : d < 4 := (virial_bound_energy_neg_iff d zero_lt_one zero_lt_one).mp
      (hbind 1 1 zero_lt_one zero_lt_one)
    omega
  · rintro rfl
    exact ⟨(radialGreen_tendsto_zero_iff (by omega)).mpr (le_refl 3),
      fun κ r hκ hr => (virial_bound_energy_neg_iff 3 hκ hr).mpr (by omega)⟩

/-! ## Part 3: Interlocking `d = 3` into `Foundations` & `CrossDomainInterlock` -/

/-- **Zero-Knob `d = 3` Interlock into `Foundations` and `CrossDomainInterlock`:**
    Whenever physical record stability selects `1 ≤ d` via Green's-function locality and Virial
    binding (fixing `d = 3` rather than putting `d = 3` in by hand):
    1. `d = 3` unconditionally;
    2. For ANY K41 rate balance (`A₁ k^(2/3) = A₂ k²`), the `d`-dimensional `Foundations.WeylBand`
       mode count equals `Re ^ (9 / 4)` (`= Turbulence.recordCellsOfRe Re`);
    3. For ANY `BlackHole.PhysicalConstants` and radius `L > 0`, the `d`-dimensional CKN
       `Foundations.WeylBand` mode count equals `(L / ℓ_P) ^ (3 / 2) = S_BH ^ (3 / 4)`;
    4. The horizon-slice Reynolds ratio beats the 4D CKN container by `N_H ^ (1 / 9)`. -/
theorem d3_locality_binding_fixes_nine_fourths_and_ckn {d : ℕ} (hd : 1 ≤ d)
    (hloc : Tendsto (radialGreen d) atTop (𝓝 0))
    (hbind : ∀ κ r : ℝ, 0 < κ → 0 < r → virialCircularEnergy d κ r < 0)
    (pc : BlackHole.PhysicalConstants) {A₁ A₂ kMin L : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hkMin : 0 < kMin) (hL : 0 < L) :
    d = 3 ∧
    (let rb : Foundations.RateBalance := ⟨A₁, A₂, 2 / 3, 2, hA₁, hA₂, by norm_num⟩
     let Re : ℝ := A₁ / (A₂ * kMin ^ ((4 : ℝ) / 3))
     let b : Foundations.WeylBand :=
       ⟨d, kMin, rb.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb⟩
     b.spectralRatio = Re ^ ((3 : ℝ) / 4) ∧
     b.modeCount = Re ^ ((9 : ℝ) / 4) ∧
     b.modeCount = Turbulence.recordCellsOfRe Re) ∧
    (let ℓP := Real.sqrt (BlackHole.planckArea pc)
     let rb : Foundations.RateBalance := ⟨1 / (L ^ 2 * ℓP ^ 2), 1, 0, 4,
       by have := Real.sqrt_pos.mpr (BlackHole.planckArea_pos pc); positivity, one_pos, by norm_num⟩
     let b : Foundations.WeylBand :=
       ⟨d, 1 / L, rb.cutoff, one_div_pos.mpr hL, Foundations.rateBalance_cutoff_pos rb⟩
     b.spectralRatio = (L / ℓP) ^ ((1 : ℝ) / 2) ∧
     b.modeCount = (L / ℓP) ^ ((3 : ℝ) / 2) ∧
     b.modeCount = ((L / ℓP) ^ (2 : ℝ)) ^ ((3 : ℝ) / 4)) ∧
    (∀ NH : ℝ, 0 < NH → NH ^ ((4 : ℝ) / 9) / NH ^ ((1 : ℝ) / 3) = NH ^ ((1 : ℝ) / 9)) := by
  have hd3 : d = 3 := (locality_and_binding_unique_d3 hd).mp ⟨hloc, hbind⟩
  subst hd3
  have hk41 := Foundations.kolmogorov_weyl_modeCount_eq_nine_fourths hA₁ hA₂ hkMin
  have hckn := Foundations.ckn_weyl_modeCount_and_vacuum_density pc hL
  have h19 := (CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap pc).1
  refine ⟨rfl, hk41, ?_, h19⟩
  dsimp only
  exact ⟨hckn.1, hckn.2.1, hckn.2.2.1⟩

/-! ### `I2` Countermodels (`d = 1`, `d = 2`, `d = 4` fail locality, binding, and `9/4`) -/

/-- **I2 Countermodel (`d = 1`):** Nonlocal all-to-all coupling (`deriv = 1` everywhere, does not
    vanish as `r → ∞`) AND its K41 Weyl mode count scales as `Re^(3/4)`, NOT `Re^(9/4)`. -/
theorem countermodel_d1_nonlocal {A₁ A₂ kMin : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hkMin : 0 < kMin) :
    ¬ Tendsto (radialGreen 1) atTop (𝓝 0) ∧
    (∀ r : ℝ, deriv (radialGreen 1) r = 1) ∧
    (let rb : Foundations.RateBalance := ⟨A₁, A₂, 2 / 3, 2, hA₁, hA₂, by norm_num⟩
     let Re : ℝ := A₁ / (A₂ * kMin ^ ((4 : ℝ) / 3))
     let b : Foundations.WeylBand :=
       ⟨1, kMin, rb.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb⟩
     b.modeCount = Re ^ ((3 : ℝ) / 4)) := by
  have hnonloc : ¬ Tendsto (radialGreen 1) atTop (𝓝 0) := by
    rw [radialGreen_tendsto_zero_iff (by omega)]
    omega
  refine ⟨hnonloc, fun r => (oneD_all_to_all_constant_force.1 r).2, ?_⟩
  intro rb Re b
  have hm := (Foundations.rateBalance_weyl_modeCount rb 1 hkMin).2
  change b.modeCount = _ at hm
  rw [hm]
  have hbase : rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) = Re := by
    dsimp [rb, Re]
    rw [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num]
  rw [hbase]
  congr 1
  dsimp [rb]
  norm_num

/-- **I2 Countermodel (`d = 2`):** Marginal logarithmic non-locality (`¬ Tendsto → 0`) AND its
    K41 Weyl mode count scales as `Re^(3/2)`, NOT `Re^(9/4)`. -/
theorem countermodel_d2_nonlocal {A₁ A₂ kMin : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hkMin : 0 < kMin) :
    ¬ Tendsto (radialGreen 2) atTop (𝓝 0) ∧
    (let rb : Foundations.RateBalance := ⟨A₁, A₂, 2 / 3, 2, hA₁, hA₂, by norm_num⟩
     let Re : ℝ := A₁ / (A₂ * kMin ^ ((4 : ℝ) / 3))
     let b : Foundations.WeylBand :=
       ⟨2, kMin, rb.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb⟩
     b.modeCount = Re ^ ((3 : ℝ) / 2)) := by
  have hnonloc : ¬ Tendsto (radialGreen 2) atTop (𝓝 0) := by
    rw [radialGreen_tendsto_zero_iff (by omega)]
    omega
  refine ⟨hnonloc, ?_⟩
  intro rb Re b
  have hm := (Foundations.rateBalance_weyl_modeCount rb 2 hkMin).2
  change b.modeCount = _ at hm
  rw [hm]
  have hbase : rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) = Re := by
    dsimp [rb, Re]
    rw [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num]
  rw [hbase]
  congr 1
  dsimp [rb]
  norm_num

/-- **I2 Countermodel (`d = 4`):** Fails strict Virial binding (`virialCircularEnergy 4 κ r = 0`)
    AND its K41 Weyl mode count scales as `Re^3`, NOT `Re^(9/4)`. -/
theorem countermodel_d4_unbound_and_wrong_weyl_exp {A₁ A₂ kMin : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hkMin : 0 < kMin) :
    (∀ κ r : ℝ, virialCircularEnergy 4 κ r = 0) ∧
    (let rb : Foundations.RateBalance := ⟨A₁, A₂, 2 / 3, 2, hA₁, hA₂, by norm_num⟩
     let Re : ℝ := A₁ / (A₂ * kMin ^ ((4 : ℝ) / 3))
     let b : Foundations.WeylBand :=
       ⟨4, kMin, rb.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb⟩
     b.modeCount = Re ^ (3 : ℝ)) := by
  refine ⟨virialCircularEnergy_four, ?_⟩
  intro rb Re b
  have hm := (Foundations.rateBalance_weyl_modeCount rb 4 hkMin).2
  change b.modeCount = _ at hm
  rw [hm]
  have hbase : rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) = Re := by
    dsimp [rb, Re]
    rw [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num]
  rw [hbase]
  congr 1
  dsimp [rb]
  norm_num

end Unification.RecordLocalityD3

#print axioms Unification.RecordLocalityD3.radialGreen_tendsto_zero_iff
#print axioms Unification.RecordLocalityD3.oneD_all_to_all_constant_force
#print axioms Unification.RecordLocalityD3.radialGreen_deriv_decay_ge_two
#print axioms Unification.RecordLocalityD3.virialCircularEnergy_eq_kinetic_plus_potential
#print axioms Unification.RecordLocalityD3.virial_bound_energy_neg_iff
#print axioms Unification.RecordLocalityD3.locality_and_binding_unique_d3
#print axioms Unification.RecordLocalityD3.d3_locality_binding_fixes_nine_fourths_and_ckn
#print axioms Unification.RecordLocalityD3.countermodel_d1_nonlocal
#print axioms Unification.RecordLocalityD3.countermodel_d2_nonlocal
#print axioms Unification.RecordLocalityD3.countermodel_d4_unbound_and_wrong_weyl_exp
