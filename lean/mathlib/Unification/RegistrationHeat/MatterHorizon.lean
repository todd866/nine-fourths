import Unification.RegistrationHeat.MatterSubstrate
import Unification.RegistrationHeat.Balance
import Unification.Geometry.ConformalFRW

/-!
# Matter from the substrate at a horizon, and against the metric witness

`RegistrationHeat/MatterSubstrate.lean` builds matter from the substrate: a pattern of prime
modes, its tied-up energy (the energy of the modes the record's cut reads), and the count the record
keeps of it (one tick per turn of a registered mode's phase). Here that matter is carried to the two
places the horizon theorems need it, and checked against an existing geometry.

**§3b. The flux identification for matter built from patterns.**
* `energyIsTickCost_iff_action`: for emitters whose energy is (action per tick) × (ticks per
  label), the **NAMED HYPOTHESIS** `EnergyIsTickCost` at the Unruh temperature holds exactly when
  the action per tick is `ħ ln 2 / 2π`. `landauer_tick_action`: that is the Landauer action
  `ħ ln 2` (Landauer's floor times the thermal tick, `RegistrationHeat.landauer_action`) divided by
  `2π`.
* `tied_energyIsTickCost_iff`: for patterns with a fixed action `J` per mode, whose ticks are the
  turns the record counts (`MatterSubstrate.tied_eq_action_mul_count`), `EnergyIsTickCost` holds
  exactly when `2πJ = ħ ln 2 / 2π`. So for this matter `EnergyIsTickCost` is not an extra
  identification: it is the statement that one turn of a registered mode carries the Landauer
  action over `2π`.
* `one_quantum_ticks`: COMPARISON. A mode carrying one quantum (action `ħ`, energy `ħω`) satisfies
  `EnergyIsTickCost` only if its emitter registers `4π² / ln 2 ≈ 57` ticks per turn.
* `MatterPencils`: continuum pencils whose crossings are patterns (density `N` per unit volume,
  tied-up energy `E` each, own label per pencil label `ℓ·k`, one tick per `τ₀` of own label) on a
  horizon geometry whose `T` is the matter they make, `T = N E ℓℓ`.
* `MatterPencils.covariant`: the count scales as `t²` along every null ray (D″'s `Covariant`).
* `MatterPencils.T_as_count`: `k·T k = A · (n r / τ₀)`: the null–null stress is the action per
  tick times the density of ticks crossing per unit label. `T(k,k)` built as a count.
* `MatterPencils.flux_iff_action`, `MatterPencils.flux_all_iff`: `flux_is_lost_heat` (in its
  continuum form `ContinuumPencils.flux_iff`) holds on a null pencil the patterns cross, or on the
  whole cone, exactly when the action per tick is `ħ ln 2 / 2π`. `FluxIsBoostEnergy` is no longer
  separate: the matter that crosses is the matter that makes `T`.
* `MatterPencils.area_law_iff`, `MatterPencils.balance_not_from_patterns`: the area law
  (equivalently, given the heat law, `CellsAreRegistrars` and the balance) is
  `N (ℓ·k)²/τ₀ = σ k·R k`. The left side is fixed by the patterns, the right by the curvature;
  the same patterns on the geometry with `2R` carry the same count, and at most one of the two
  balances when the count is nonzero. Matter as tied-up amplitude does not supply the balance.

**§4. A non-circular instance against the metric witness `g = e^{2x⁰} η`.** The matter is given
first: patterns at rest, each with conserved tied-up energy `E` (`MatterSubstrate.tied_flowAmp`,
`tied_conserved`), `N₀` of them per unit coordinate volume, so `N₀ e^{−(d−1)x⁰}` per unit frame
volume (`patternFluid`).
* `patternFluid_eq_fluidT_three`, `einstein_of_patterns_three`: in `d = 3` this matter is the metric
  witness's fluid exactly when `α N₀ E = 1`, and then the field equation holds with the
  curvature computed from the metric.
* `no_patterns_fit`: in every `d ≥ 4` no finite family of patterns, at rest or moving, with any
  energies `≥ 0`, gives the witness's stress tensor: patterns have no negative pressure, the
  witness's fluid has `p = −(d − 2)(d − 3) e^{−2x⁰}/(2α) < 0`.
* `null_balance_forces_three`: even the null–null part (all the horizon balance uses) fails for
  conserved patterns at rest unless `d = 3`: on `k = e₀ + e₁` it needs `α N₀ E e^{−(d−1)x⁰} =
  (d − 2) e^{−2x⁰}` at every point.
-/

namespace Unification.MatterSubstrate

open Unification.RegistrationCore Unification.RegistrationCore.HorizonPencil Jacobson Matrix Finset

noncomputable section

/-! ## §3b. `EnergyIsTickCost` for matter built from patterns -/

/-- **THEOREM**. For emitters whose energy is (action per tick `A i`) × (ticks per label `r / τ₀`),
`EnergyIsTickCost` at the Unruh temperature `T = ħ κ / 2π` holds exactly when every action per tick
is `ħ ln 2 / 2π`. -/
theorem energyIsTickCost_iff_action {ι' : Type*} {S : Finset ι'} {ħ κ T r τ₀ : ℝ} (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) (A E : ι' → ℝ) (hE : ∀ i ∈ S, E i = A i * (r / τ₀))
    (hr : r / τ₀ ≠ 0) :
    EnergyIsTickCost S κ T r τ₀ E ↔ ∀ i ∈ S, A i = ħ * Real.log 2 / (2 * Real.pi) := by
  unfold EnergyIsTickCost
  refine forall₂_congr fun i hi => ?_
  rw [hE i hi, hT]
  have hpi := Real.pi_pos
  have key : κ * (A i * (r / τ₀)) - ħ * κ / (2 * Real.pi) * Real.log 2 * (r / τ₀) =
      κ * (r / τ₀) * (A i - ħ * Real.log 2 / (2 * Real.pi)) := by field_simp
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp [hκ.ne', hr]

/-- **THEOREM**. The action per tick `ħ ln 2 / 2π` is the Landauer action divided by `2π`: for every
ledger with that `ħ`, Landauer's floor `k_B T ln 2` times the thermal tick `ħ / k_B T`, over `2π`. -/
theorem landauer_tick_action {P : Type*} [Preorder P] (R : RegistrationHeat P) :
    R.ħ * Real.log 2 / (2 * Real.pi) = R.bitCost * R.thermalTick / (2 * Real.pi) := by
  rw [R.landauer_action]

/-- **THEOREM** (`EnergyIsTickCost` for tied-up patterns). Patterns `a i` on modes `κ` of positive
frequency, each with a fixed action `J i` per mode, whose ticks are the turns the record counts
(`countRate s κ (a i) = r / τ₀ ≠ 0`), with energy their tied-up energy: `EnergyIsTickCost` at the
Unruh temperature holds exactly when `2π J i = ħ ln 2 / 2π` for every `i`. -/
theorem tied_energyIsTickCost_iff {ι ι' : Type*} [Fintype ι] {S : Finset ι'}
    (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι' → ι → ℂ) (J : ι' → ℝ)
    (hJ : ∀ i ∈ S, ∀ j, a i j ≠ 0 → ‖a i j‖ ^ 2 = J i) {ħ κB T r τ₀ : ℝ} (hκ : 0 < κB)
    (hT : T = ħ * κB / (2 * Real.pi)) (hrate : ∀ i ∈ S, countRate s κ (a i) = r / τ₀)
    (hr : r / τ₀ ≠ 0) :
    EnergyIsTickCost S κB T r τ₀ (fun i => tied s κ (a i)) ↔
      ∀ i ∈ S, 2 * Real.pi * J i = ħ * Real.log 2 / (2 * Real.pi) :=
  energyIsTickCost_iff_action hκ hT (fun i => 2 * Real.pi * J i) _
    (fun i hi => by rw [tied_eq_action_mul_count s (hJ i hi), hrate i hi]) hr

/-- **THEOREM** (COMPARISON: one quantum per mode). A mode of energy `ħω = 2πħ ν` (`ν` turns per
label) satisfies `EnergyIsTickCost` at the Unruh temperature exactly when its emitter registers
`r / τ₀ = (4π² / ln 2) ν` ticks per label: about 57 ticks per turn, not one. -/
theorem one_quantum_ticks {ħ κ T r τ₀ ν : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) :
    κ * (2 * Real.pi * ħ * ν) = T * Real.log 2 * (r / τ₀) ↔
      r / τ₀ = 4 * Real.pi ^ 2 / Real.log 2 * ν := by
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hT]
  have key : κ * (2 * Real.pi * ħ * ν) - ħ * κ / (2 * Real.pi) * Real.log 2 * (r / τ₀) =
      ħ * κ * Real.log 2 / (2 * Real.pi) * (4 * Real.pi ^ 2 / Real.log 2 * ν - r / τ₀) := by
    field_simp; ring
  have hne : ħ * κ * Real.log 2 / (2 * Real.pi) ≠ 0 := by positivity
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero, or_iff_right hne, eq_comm]

/-! ### Continuum pencils crossed by patterns -/

variable {d : ℕ}

/-- The stress tensor of patterns of energy density `ρ` moving with covector `ℓ`: `ρ ℓℓ`. -/
def matterT (ρ : ℝ) (ℓ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ρ • vecMulVec ℓ ℓ

theorem matterT_symm (ρ : ℝ) (ℓ : Fin d → ℝ) : (matterT ρ ℓ).IsSymm := by
  ext a b; simp [matterT, vecMulVec_apply, mul_comm]

/-- **THEOREM**. `k·(ρ ℓℓ) k = ρ (ℓ·k)²`. -/
theorem matterT_null (ρ : ℝ) (ℓ k : Fin d → ℝ) : k ⬝ᵥ (matterT ρ ℓ *ᵥ k) = ρ * (ℓ ⬝ᵥ k) ^ 2 := by
  rw [matterT, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm k ℓ]; ring

/-- Continuum pencils whose crossings are patterns, on a horizon geometry whose stress tensor is the
matter those patterns make. `N` patterns per unit volume, each with tied-up energy `E = act / τ₀`
(action `act` per tick, one tick per `τ₀` of its own label); a pattern's own label advances by `ℓ·k`
per unit label of the pencil of `k`. Crossings per unit label per unit cross-section are `N (ℓ·k)`,
own clock per unit label `ℓ·k`. -/
structure MatterPencils (H : HorizonGeometry d) extends ContinuumPencils H where
  N : ℝ
  /-- Action per tick of each pattern. -/
  act : ℝ
  ℓ : Fin d → ℝ
  /-- The geometry's matter is these patterns. -/
  T_eq : H.T = matterT (N * (act / τ₀)) ℓ
  n_eq : ∀ k, n k = N * (ℓ ⬝ᵥ k)
  r_eq : ∀ k, r k = ℓ ⬝ᵥ k

namespace MatterPencils

variable {H : HorizonGeometry d} (P : MatterPencils H)

/-- **THEOREM**. The crossing count is `N (ℓ·k)² / τ₀` per unit label² per unit cross-section. -/
theorem count_eq (k : Fin d → ℝ) : P.n k * P.r k / P.τ₀ = P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀ := by
  rw [P.n_eq, P.r_eq]; ring

/-- **THEOREM**. The count of pencils crossed by patterns is covariant along every null ray. -/
theorem covariant : P.Covariant := by
  intro k _ t _
  rw [P.n_eq, P.r_eq, P.n_eq, P.r_eq, dotProduct_smul, smul_eq_mul]; ring

/-- **THEOREM** (`T(k,k)` is a count). The null–null stress of the patterns is the action per tick
times the density of ticks that cross: `k·T k = A · (n r / τ₀)`. -/
theorem T_as_count (k : Fin d → ℝ) :
    k ⬝ᵥ (H.T *ᵥ k) = P.act * (P.n k * P.r k / P.τ₀) := by
  rw [P.T_eq, matterT_null, P.count_eq]; ring

/-- **THEOREM** (the flux identification for patterns, on one pencil). On a null `k` that the
patterns cross (`N (ℓ·k)² ≠ 0`), the flux is the reversible lost heat of the continuum count,
`δQ = T_U ln 2 · bits`, exactly when the action per tick is `ħ ln 2 / 2π`. -/
theorem flux_iff_action {k : Fin d → ℝ} (hk : IsNull k) (hc : P.N * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0) :
    H.deltaQ k = H.TU * (Real.log 2 * P.bits k) ↔ P.act = H.ħ * Real.log 2 / (2 * Real.pi) := by
  rw [P.flux_iff hk, P.T_as_count, P.count_eq, H.unruh_temp]
  have hpi := Real.pi_pos
  have hτ := P.τ₀_pos.ne'
  have key : H.κ * (P.act * (P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀)) -
      H.ħ * H.κ / (2 * Real.pi) * Real.log 2 * (P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀) =
      H.κ * (P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀) * (P.act - H.ħ * Real.log 2 / (2 * Real.pi)) := by
    field_simp
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp [H.κ_pos.ne', hc, hτ]

/-- **THEOREM** (the flux identification on the whole cone). If the patterns cross some null pencil,
`δQ = T_U ln 2 · bits` holds on every null `k` exactly when the action per tick is `ħ ln 2 / 2π`.
(Where `ℓ·k = 0` both sides vanish.) -/
theorem flux_all_iff {k₀ : Fin d → ℝ} (hk₀ : IsNull k₀) (hc : P.N * (P.ℓ ⬝ᵥ k₀) ^ 2 ≠ 0) :
    (∀ k, IsNull k → H.deltaQ k = H.TU * (Real.log 2 * P.bits k)) ↔
      P.act = H.ħ * Real.log 2 / (2 * Real.pi) := by
  refine ⟨fun h => (P.flux_iff_action hk₀ hc).1 (h k₀ hk₀), fun hA k hk => ?_⟩
  by_cases hck : P.N * (P.ℓ ⬝ᵥ k) ^ 2 = 0
  · rw [P.flux_iff hk, P.T_as_count, P.count_eq, hck]; simp
  · exact (P.flux_iff_action hk hck).2 hA

/-- **THEOREM**. The area law for the patterns' count is `N (ℓ·k)² / τ₀ = σ k·R k`: the left side
is fixed by the patterns, the right by the curvature. -/
theorem area_law_iff (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    P.bits k = σ * H.deltaA k ↔ P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀ = σ * (k ⬝ᵥ (H.R *ᵥ k)) := by
  rw [ContinuumPencils.area_law_iff _ σ hk, P.count_eq]

/-- The same patterns on the geometry with Ricci tensor `2R` (same matter, flux, temperature and
pencil weight). -/
def doubled : MatterPencils (geometryWithRicci H ((2 : ℝ) • H.R) (H.R_symm.smul 2)) where
  n := P.n
  r := P.r
  τ₀ := P.τ₀
  A := P.toContinuumPencils.A
  act := P.act
  ε := P.ε
  τ₀_pos := P.τ₀_pos
  weight_eq := P.weight_eq
  N := P.N
  ℓ := P.ℓ
  T_eq := P.T_eq
  n_eq := P.n_eq
  r_eq := P.r_eq

/-- **THEOREM** (obstruction: tied-up matter does not supply the balance). On a null `k` that the
patterns cross, the area law with density `σ` cannot hold both on `H` and on the geometry with
`2R`, which carries the same patterns, the same `T` and the same count. So `CellsAreRegistrars`
(equivalent to the balance given the heat law, `cells_iff_balance`) is not a consequence of the
matter being tied-up amplitude: it carries the curvature. -/
theorem balance_not_from_patterns (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k)
    (hc : P.N * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0) (hτ : 0 < P.τ₀) :
    ¬ (P.bits k = σ * H.deltaA k ∧ P.doubled.bits k = σ * (geometryWithRicci H ((2 : ℝ) • H.R) (H.R_symm.smul 2)).deltaA k) := by
  rintro ⟨h1, h2⟩
  rw [P.area_law_iff σ hk] at h1
  rw [P.doubled.area_law_iff σ hk] at h2
  change P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀ = σ * (k ⬝ᵥ (((2 : ℝ) • H.R) *ᵥ k)) at h2
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  have : P.N * (P.ℓ ⬝ᵥ k) ^ 2 / P.τ₀ = 0 := by linarith
  exact hc (by
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hτ.ne')

end MatterPencils

/-! ## §4. Patterns against the metric witness `g = e^{2x⁰} η` -/

section Witness

open Unification.Geometry Unification.Geometry.ConformalFRW

variable [NeZero d]

/-- Conserved patterns at rest in the frame of `g = e^{2x⁰} η`: `N₀` per unit coordinate volume,
each with tied-up energy `E`. The frame volume of a coordinate cell is `e^{(d−1)x⁰}`, so the frame
energy density is `N₀ E e^{−(d−1)x⁰}` and `T̂ = N₀ E e^{−(d−1)x⁰} ê₀ê₀`. -/
def patternFluid (N₀ E : ℝ) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => N₀ * E * Real.exp (-((d : ℝ) - 1) * x 0) * (δ a 0 * δ b 0)

/-- **THEOREM**. `patternFluid` is the pattern stress tensor `matterT` with `ℓ = ê₀`. -/
theorem patternFluid_eq_matterT (N₀ E : ℝ) (x : Vec d) :
    patternFluid N₀ E x =
      matterT (N₀ * E * Real.exp (-((d : ℝ) - 1) * x 0)) (Pi.single 0 1) := by
  ext a b
  simp only [patternFluid, matterT, Matrix.of_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.single_apply, δ, smul_eq_mul]

/-- **THEOREM** (the patterns are the witness's fluid in `d = 3`). In `d = 3` the metric witness's
fluid has no pressure, and conserved patterns at rest are that fluid exactly when `α N₀ E = 1`. -/
theorem patternFluid_eq_fluidT_three {α : ℝ} (hα : α ≠ 0) (N₀ E : ℝ) :
    (∀ x : Vec 3, patternFluid N₀ E x = fluidT α x) ↔ α * (N₀ * E) = 1 := by
  constructor
  · intro h
    have := congrFun (congrFun (h 0) 0) 0
    simp only [patternFluid, fluidT, ρ, pr, Matrix.of_apply, δ_self, η_apply, eta] at this
    norm_num at this
    field_simp at this
    linarith
  · intro h x
    ext a b
    simp only [patternFluid, fluidT, ρ, pr, Matrix.of_apply]
    have hNE : N₀ * E = 1 / α := by field_simp; linarith
    norm_num
    left
    rw [hNE]; field_simp

/-- **THEOREM** (the field equation for patterns in `d = 3`). If `α N₀ E = 1`, the conserved
patterns at rest satisfy `α T̂ = R̂ − ½ (tr_η R̂) η` with `R̂` the Ricci tensor computed from the
metric `e^{2x⁰} η`, at every point. -/
theorem einstein_of_patterns_three {α : ℝ} (hα : α ≠ 0) {N₀ E : ℝ} (h : α * (N₀ * E) = 1)
    (x : Vec 3) :
    α • patternFluid N₀ E x = Rhat x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat x)) • minkowskiMatrix 3 := by
  rw [(patternFluid_eq_fluidT_three hα N₀ E).2 h x]
  exact einstein_eq α hα x

/-- **THEOREM** (obstruction in `d ≥ 4`). No finite family of patterns, with energy densities
`ρ j ≥ 0` and any covectors `ℓ j` (at rest or moving), has the metric witness's stress tensor at
any point: its spatial diagonal entry is `Σ ρ j (ℓ j)₁² ≥ 0`, the witness's is the pressure
`p = −(d − 2)(d − 3) e^{−2x⁰}/(2α) < 0`. -/
theorem no_patterns_fit (hd : 4 ≤ d) {α : ℝ} (hα : 0 < α) (x : Vec d) {m : ℕ} (ρs : Fin m → ℝ)
    (hρ : ∀ j, 0 ≤ ρs j) (ℓs : Fin m → Fin d → ℝ) :
    ∑ j, matterT (ρs j) (ℓs j) ≠ fluidT α x := by
  intro h
  set i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := by
    intro h'; have := congrArg Fin.val h'; simp [i1] at this
  have e := congrFun (congrFun h i1) i1
  rw [Matrix.sum_apply] at e
  have hl : 0 ≤ ∑ j, matterT (ρs j) (ℓs j) i1 i1 := sum_nonneg fun j _ => by
    simp only [matterT, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact mul_nonneg (hρ j) (mul_self_nonneg _)
  have hr : fluidT α x i1 i1 < 0 := by
    simp only [fluidT, ρ, pr, Matrix.of_apply, δ_ne hi1, η_apply, δ_self, eta]
    have hv : i1.val ≠ 0 := by simp [i1]
    simp only [hv, ite_false, mul_zero, zero_add, mul_one]
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < ((d : ℝ) - 2) * ((d : ℝ) - 3) / (2 * α) * Real.exp (-2 * x 0) := by
      have : 0 < ((d : ℝ) - 2) * ((d : ℝ) - 3) := by nlinarith
      positivity
    rw [neg_div] ; linarith
  linarith

/-- `k·M k` on `k = e₀ + e₁`. -/
theorem quad_e01 {i1 : Fin d} (M : Matrix (Fin d) (Fin d) ℝ) :
    (Pi.single 0 1 + Pi.single i1 1) ⬝ᵥ (M *ᵥ (Pi.single 0 1 + Pi.single i1 1)) =
      M 0 0 + M 0 i1 + (M i1 0 + M i1 i1) := by
  simp only [add_dotProduct, single_dotProduct, one_mul, mulVec_add, Pi.add_apply]
  simp only [mulVec, dotProduct_single, mul_one]

/-- **THEOREM** (the null–null balance forces `d = 3`). For conserved patterns at rest, if the
null–null part of the field equation, `α k·T̂ k = k·R̂ k`, holds at every point on the null
generator `k = e₀ + e₁`, then `d = 3`. -/
theorem null_balance_forces_three (hd : 3 ≤ d) {α N₀ E : ℝ}
    (h : ∀ x : Vec d, α * ((Pi.single 0 1 + Pi.single ⟨1, by omega⟩ 1) ⬝ᵥ
        (patternFluid N₀ E x *ᵥ (Pi.single 0 1 + Pi.single ⟨1, by omega⟩ 1))) =
      (Pi.single 0 1 + Pi.single ⟨1, by omega⟩ 1) ⬝ᵥ
        (Rhat x *ᵥ (Pi.single 0 1 + Pi.single ⟨1, by omega⟩ 1))) : d = 3 := by
  set i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := by
    intro h'; have := congrArg Fin.val h'; simp [i1] at this
  have hv : i1.val ≠ 0 := by simp [i1]
  have key : ∀ x : Vec d, α * (N₀ * E) * Real.exp (-((d : ℝ) - 1) * x 0) =
      ((d : ℝ) - 2) * Real.exp (-2 * x 0) := by
    intro x
    have := h x
    rw [quad_e01, quad_e01] at this
    simp only [patternFluid, Rhat_apply, Matrix.of_apply, δ_self, δ_ne hi1, δ_ne hi1.symm,
      η_apply, eta, hv, ite_false, Fin.val_zero, ite_true] at this
    linarith
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 := key 0
  have h1 := key (fun _ => 1)
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one] at h0
  rw [h0] at h1
  have hne : (d : ℝ) - 2 ≠ 0 := by linarith
  have he : Real.exp (-((d : ℝ) - 1) * 1) = Real.exp (-2 * 1) := mul_left_cancel₀ hne h1
  have := Real.exp_injective he
  have : (d : ℝ) = 3 := by linarith
  exact_mod_cast this

end Witness

end

end Unification.MatterSubstrate

#print axioms Unification.MatterSubstrate.energyIsTickCost_iff_action
#print axioms Unification.MatterSubstrate.landauer_tick_action
#print axioms Unification.MatterSubstrate.tied_energyIsTickCost_iff
#print axioms Unification.MatterSubstrate.one_quantum_ticks
#print axioms Unification.MatterSubstrate.matterT_symm
#print axioms Unification.MatterSubstrate.matterT_null
#print axioms Unification.MatterSubstrate.MatterPencils.count_eq
#print axioms Unification.MatterSubstrate.MatterPencils.covariant
#print axioms Unification.MatterSubstrate.MatterPencils.T_as_count
#print axioms Unification.MatterSubstrate.MatterPencils.flux_iff_action
#print axioms Unification.MatterSubstrate.MatterPencils.flux_all_iff
#print axioms Unification.MatterSubstrate.MatterPencils.area_law_iff
#print axioms Unification.MatterSubstrate.MatterPencils.balance_not_from_patterns
#print axioms Unification.MatterSubstrate.patternFluid_eq_matterT
#print axioms Unification.MatterSubstrate.patternFluid_eq_fluidT_three
#print axioms Unification.MatterSubstrate.einstein_of_patterns_three
#print axioms Unification.MatterSubstrate.no_patterns_fit
#print axioms Unification.MatterSubstrate.quad_e01
#print axioms Unification.MatterSubstrate.null_balance_forces_three
