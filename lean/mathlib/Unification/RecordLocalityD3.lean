import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spatial Dimension `d = 3` from Green's Function Locality & Virial Bound-Record Energy

Formalizes the radial Green's function locality criterion and the circular-orbit virial energy
for the true `d`-dimensional attractive radial Green's potential (`d ≥ 1`):

1. **Radial Green's Function Locality & 1D All-to-All Coupling:**
   - `radialGreen d r`: `r` (`d = 1`), `Real.log r` (`d = 2`), `r ^ (2 - d)` (`d ≥ 3`).
   - `radialGreen_tendsto_zero_iff`: for `1 ≤ d`, `radialGreen d r → 0` as `r → ∞` **iff** `3 ≤ d`.
   - `oneD_all_to_all_constant_force`: in `d = 1`, `deriv (radialGreen 1) r = 1` everywhere —
     the 1D Green's force does not decay with distance.
   - `radialGreen_deriv_decay_ge_two`: explicit radial derivative in `d ≥ 2`.
   - `attractiveGreenPotential d r`: attractive sign convention (`V_d'(r) > 0` on `r > 0` for all
     `d ≥ 1`): `r` (`d = 1`), `Real.log r` (`d = 2`), `-r ^ (2 - d)` (`d ≥ 3`).

2. **Virial Kinetic & Circular-Orbit Energy (Sign-Correct for All `d ≥ 1`):**
   - From the circular-orbit virial relation `2 T_kin = r V_d'(r)` for `V_d(r) = κ · attractiveGreenPotential d r`
     (`κ, r > 0`), the kinetic energy `virialKineticEnergy d κ r` is strictly positive in **every**
     dimension `d ≥ 1` (`κ r / 2` in 1D, `κ / 2` in 2D, `((d - 2) / 2) κ r^(2 - d)` in `d ≥ 3`).
   - Total circular-orbit energy `virialCircularEnergy d κ r = T_kin + V_d`:
     - In `d = 1, 2`, `V_d(r) → +∞` as `r → ∞` (confining potentials; orbits are bound regardless
       of the sign of `E`).
     - For `d ≥ 3` (where `V_d(r) → 0` as `r → ∞`), `virialCircularEnergy d κ r = ((d - 4) / 2) κ r^(2 - d)`
       is strictly negative (bound relative to `V(∞) = 0`) **iff** `d < 4` (`virial_bound_energy_neg_iff`).
   - `locality_and_binding_unique_d3`: for `1 ≤ d`, asymptotic locality (`radialGreen d → 0`) AND
     strictly negative circular-orbit energy (`∀ κ r > 0, virialCircularEnergy d κ r < 0`) hold
     simultaneously **if and only if `d = 3`**.

**CONJECTURE (physical identification):** Reading Green's-function decay (`3 ≤ d`) and negative-energy
bound circular orbits (`d < 4`) as separability and binding criteria for physical records in a
`d`-dimensional spatial record is a **CONJECTURE** (whole-to-record framing: spatial dimension
belongs to the record, not to the whole).
-/

namespace Unification.RecordLocalityD3

open Filter Topology

/-! ## Part 1: Radial Green's Function Locality & Attractive Potential -/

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
    **if and only if** `3 ≤ d`. Thus `d = 1` (linear) and `d = 2` (logarithmic) do not decay
    at spatial infinity. -/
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

/-- **1D Constant Force (All-to-All Coupling):**
    In `d = 1`, `radialGreen 1 r = r` has constant derivative `1` everywhere: the force between any
    two sites never decays with distance (`deriv (radialGreen 1) r₁ = deriv (radialGreen 1) r₂`). -/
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

/-- Attractive radial Green's potential `V_d(r)` on `r > 0` (`V_d'(r) > 0` for all `d ≥ 1`):
    - `d = 1`: linear confining potential `r`,
    - `d = 2`: logarithmic confining potential `Real.log r`,
    - `d ≥ 3`: decaying power-law potential `-r^(2 - d)`. -/
noncomputable def attractiveGreenPotential : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun r => r
  | 2 => Real.log
  | d => fun r => -(r ^ (2 - (d : ℝ)))

theorem attractiveGreenPotential_of_ge_three {d : ℕ} (hd : 3 ≤ d) (r : ℝ) :
    attractiveGreenPotential d r = -(r ^ (2 - (d : ℝ))) := by
  rcases d with _ | _ | _ | k
  · omega
  · omega
  · omega
  · rfl

/-- Attractive radial force `F_d(r) = V_d'(r)` on `r > 0`:
    `1` (`d = 1`), `r⁻¹` (`d = 2`), and `(d - 2) * r^(1 - d)` (`d ≥ 3`). -/
noncomputable def attractiveGreenForce : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | 2 => fun r => r⁻¹
  | d => fun r => ((d : ℝ) - 2) * r ^ (1 - (d : ℝ))

theorem attractiveGreenForce_of_ge_three {d : ℕ} (hd : 3 ≤ d) (r : ℝ) :
    attractiveGreenForce d r = ((d : ℝ) - 2) * r ^ (1 - (d : ℝ)) := by
  rcases d with _ | _ | _ | k
  · omega
  · omega
  · omega
  · rfl

theorem hasDerivAt_attractiveGreenPotential {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (attractiveGreenPotential d) (attractiveGreenForce d r) r := by
  rcases d with _ | _ | _ | k
  · omega
  · change HasDerivAt id 1 r
    exact hasDerivAt_id r
  · exact Real.hasDerivAt_log hr.ne'
  · have hd3 : 3 ≤ k + 3 := by omega
    have hfn : attractiveGreenPotential (k + 3) = fun x : ℝ => -(x ^ (2 - ((k + 3 : ℕ) : ℝ))) :=
      funext (attractiveGreenPotential_of_ge_three hd3)
    rw [hfn, attractiveGreenForce_of_ge_three hd3]
    have hpow := (hasDerivAt_id r).rpow_const (Or.inl hr.ne') (p := 2 - ((k + 3 : ℕ) : ℝ))
    convert hpow.neg using 1
    · ext x
      rfl
    · simp only [id_eq, one_mul]
      have hexp : 2 - ((k + 3 : ℕ) : ℝ) - 1 = 1 - ((k + 3 : ℕ) : ℝ) := by ring
      rw [hexp]
      ring

theorem attractiveGreenForce_pos {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < attractiveGreenForce d r := by
  rcases d with _ | _ | _ | k
  · omega
  · simp [attractiveGreenForce]
  · simp [attractiveGreenForce, inv_pos.mpr hr]
  · rw [attractiveGreenForce_of_ge_three (by omega)]
    have hcoeff : 0 < ((k + 3 : ℕ) : ℝ) - 2 := by
      push_cast
      linarith
    exact mul_pos hcoeff (Real.rpow_pos_of_pos hr _)

/-! ## Part 2: Sign-Correct Virial Kinetic & Circular-Orbit Energy -/

/-- Circular-orbit kinetic energy from the virial relation `T_kin = ½ r V_d'(r)` for the
    attractive radial Green's potential `V_d(r) = κ · attractiveGreenPotential d r` (`κ, r > 0`):
    - `d = 1`: `(1 / 2) * κ * r > 0` (confining linear potential; note 1D has no `SO(1)` circular
      orbits, only radial virial scaling `2 T = r V'`),
    - `d = 2`: `(1 / 2) * κ > 0` (logarithmic potential),
    - `d ≥ 3`: `((d - 2) / 2) * κ * r^(2 - d) > 0` (power-law potential).
    Strictly positive in every spatial dimension `d ≥ 1`. -/
noncomputable def virialKineticEnergy (d : ℕ) (κ r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * r * (κ * attractiveGreenForce d r)

theorem virialKineticEnergy_one (κ r : ℝ) :
    virialKineticEnergy 1 κ r = (1 / 2 : ℝ) * κ * r := by
  simp [virialKineticEnergy, attractiveGreenForce]
  ring

theorem virialKineticEnergy_two (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    virialKineticEnergy 2 κ r = (1 / 2 : ℝ) * κ := by
  simp only [virialKineticEnergy, attractiveGreenForce]
  field_simp [hr.ne']

theorem virialKineticEnergy_of_ge_three {d : ℕ} (hd : 3 ≤ d) (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    virialKineticEnergy d κ r = (((d : ℝ) - 2) / 2) * κ * r ^ (2 - (d : ℝ)) := by
  unfold virialKineticEnergy
  rw [attractiveGreenForce_of_ge_three hd]
  have hrpow : r * r ^ (1 - (d : ℝ)) = r ^ (2 - (d : ℝ)) := by
    calc
      r * r ^ (1 - (d : ℝ)) = r ^ (1 : ℝ) * r ^ (1 - (d : ℝ)) := by rw [Real.rpow_one]
      _ = r ^ ((1 : ℝ) + (1 - (d : ℝ))) := (Real.rpow_add hr _ _).symm
      _ = r ^ (2 - (d : ℝ)) := by congr 1; ring
  calc
    (1 / 2 : ℝ) * r * (κ * (((d : ℝ) - 2) * r ^ (1 - (d : ℝ))))
      = (((d : ℝ) - 2) / 2) * κ * (r * r ^ (1 - (d : ℝ))) := by ring
    _ = (((d : ℝ) - 2) / 2) * κ * r ^ (2 - (d : ℝ)) := by rw [hrpow]

/-- Kinetic energy is strictly positive in every spatial dimension `d ≥ 1` (`κ, r > 0`). -/
theorem virialKineticEnergy_pos {d : ℕ} (hd : 1 ≤ d) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < virialKineticEnergy d κ r := by
  unfold virialKineticEnergy
  have hF : 0 < attractiveGreenForce d r := attractiveGreenForce_pos hd hr
  positivity

/-- Total circular-orbit mechanical energy `E_circ = T_kin + V_d` for the true attractive radial
    Green's potential `V_d(r) = κ · attractiveGreenPotential d r` (`κ, r > 0`):
    - `d = 1`: `(3 / 2) κ r > 0` (confining),
    - `d = 2`: `κ (1 / 2 + log r)` (confining; sign depends on radius `r`),
    - `d ≥ 3`: `((d - 4) / 2) κ r^(2 - d)` (negative iff `d = 3`, zero at `d = 4`, positive for
      `d ≥ 5`). -/
noncomputable def virialCircularEnergy (d : ℕ) (κ r : ℝ) : ℝ :=
  virialKineticEnergy d κ r + κ * attractiveGreenPotential d r

/-- Exact decomposition `T_kin + V_d = virialCircularEnergy d κ r` for all `d : ℕ`. -/
theorem virialCircularEnergy_eq_kinetic_plus_potential (d : ℕ) (κ r : ℝ) :
    virialKineticEnergy d κ r + κ * attractiveGreenPotential d r =
      virialCircularEnergy d κ r :=
  rfl

theorem virialCircularEnergy_of_ge_three {d : ℕ} (hd : 3 ≤ d) (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    virialCircularEnergy d κ r = (((d : ℝ) - 4) / 2) * κ * r ^ (2 - (d : ℝ)) := by
  unfold virialCircularEnergy
  rw [virialKineticEnergy_of_ge_three hd κ hr, attractiveGreenPotential_of_ge_three hd]
  ring

/-- **Virial Bound-Record Energy Criterion (`d ≥ 3`):**
    For decaying potentials `d ≥ 3` (where `V_d(r) → 0` as `r → ∞`, so `E_circ < 0` characterizes
    binding relative to escape at infinity), `virialCircularEnergy d κ r < 0` **if and only if
    `d < 4`**. At `d = 4`, `E_circ = 0` identically; for `d ≥ 5`, `E_circ > 0`.
    (In `d = 1, 2`, `V_d(r) → +∞` is confining regardless of the sign of `E_circ`.) -/
theorem virial_bound_energy_neg_iff {d : ℕ} (hd : 3 ≤ d) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    virialCircularEnergy d κ r < 0 ↔ d < 4 := by
  rw [virialCircularEnergy_of_ge_three hd κ hr]
  have hpow : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hpos : 0 < κ * r ^ (2 - (d : ℝ)) := mul_pos hκ hpow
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

theorem virialCircularEnergy_four (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    virialCircularEnergy 4 κ r = 0 := by
  rw [virialCircularEnergy_of_ge_three (by omega) κ hr]
  norm_num

theorem virialCircularEnergy_gt_four {d : ℕ} (hd : 5 ≤ d) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < virialCircularEnergy d κ r := by
  rw [virialCircularEnergy_of_ge_three (by omega) κ hr]
  have hpow : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hd_r : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcoeff : 0 < ((d : ℝ) - 4) / 2 := by linarith
  positivity

/-- **Unique Coexistence Dimension (`d = 3`):**
    Among integer spatial dimensions `1 ≤ d`, asymptotic locality (`radialGreen d → 0` as `r → ∞`)
    AND strictly negative circular-orbit energy (`∀ κ r > 0, virialCircularEnergy d κ r < 0`) hold
    simultaneously **if and only if `d = 3`**. -/
theorem locality_and_binding_unique_d3 {d : ℕ} (hd : 1 ≤ d) :
    (Tendsto (radialGreen d) atTop (𝓝 0) ∧
      ∀ κ r : ℝ, 0 < κ → 0 < r → virialCircularEnergy d κ r < 0) ↔ d = 3 := by
  constructor
  · rintro ⟨hloc, hbind⟩
    have h3 : 3 ≤ d := (radialGreen_tendsto_zero_iff hd).mp hloc
    have h4 : d < 4 := (virial_bound_energy_neg_iff h3 zero_lt_one zero_lt_one).mp
      (hbind 1 1 zero_lt_one zero_lt_one)
    omega
  · rintro rfl
    exact ⟨(radialGreen_tendsto_zero_iff (by omega)).mpr (le_refl 3),
      fun κ r hκ hr => (virial_bound_energy_neg_iff (le_refl 3) hκ hr).mpr (by omega)⟩

end Unification.RecordLocalityD3

#print axioms Unification.RecordLocalityD3.radialGreen_tendsto_zero_iff
#print axioms Unification.RecordLocalityD3.oneD_all_to_all_constant_force
#print axioms Unification.RecordLocalityD3.radialGreen_deriv_decay_ge_two
#print axioms Unification.RecordLocalityD3.hasDerivAt_attractiveGreenPotential
#print axioms Unification.RecordLocalityD3.attractiveGreenForce_pos
#print axioms Unification.RecordLocalityD3.virialKineticEnergy_pos
#print axioms Unification.RecordLocalityD3.virialCircularEnergy_eq_kinetic_plus_potential
#print axioms Unification.RecordLocalityD3.virial_bound_energy_neg_iff
#print axioms Unification.RecordLocalityD3.locality_and_binding_unique_d3
