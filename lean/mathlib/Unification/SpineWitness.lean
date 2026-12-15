import Unification.Spine

/-!
# A witness for the spine premises (`Unification.SpineWitness`)

`Unification.Spine.emergent_spacetime` takes one argument, a term of the structure
`Unification.Spine.SpinePremises`. This module asks whether such a term exists, that is,
whether the premises can hold together. If they could not, the entry theorem would say nothing.

## What is built

`spineWitness ω : SpinePremises` is an explicit term for every field except one. The one field
that is not built here is `omegaLower`, the lower bound `c * n ^ (9/4) ≤ separatedRank ℝ n` on
the number of products needed to multiply two `n × n` matrices. This library proves the matching
upper bound only; the lower bound is proved in the companion package `lean/omega-bridge`, on a
different toolchain, and cannot be imported here. So the witness takes that bound as its single
argument `ω`.

The model, field group by field group:

* **Constants.** Natural units, horizon mass `1`, all orbit parameters `1`.
* **Spacetime.** The flat vacuum region on `ℝ⁴` (`Geometry.flatRegion`, stress `0`), with a
  measurer field of unit resolution and zero heat flux. Both sides of every horizon ledger are
  `0`, so the ledgers balance.
* **Weak field.** The inverse-distance potential `V r = -G / r` of a unit point source. Its
  radial flux `4π r² V'(r)` is constant, which is the linearised equation in a region whose
  curvature vanishes. The orbit premise then follows from the library's own equivalence
  (`PolyaReturns.ledger_maintenance_bounded_iff_d3_srw`) at `d = 3`.
* **Cascade.** A dyadic shell cascade on a unit bath in which every shell and the cutoff run the
  same reversible one-bit cycle, with cutoff ratio set one above the horizon threshold, so the
  flow number exceeds the threshold.
* **Flow recorder.** The library's own upper sandwich `Whole.record_finite_bounds`, read as a
  recorder with `6 (3K + 1)³` channels that agrees with the resolved vertex everywhere.
* **Marginal cut.** Two registers of `2 ^ m` states, the first uniform and the second blank,
  and the shear `(a, b) ↦ (a, a + b)`. One tick copies the first register into the second and
  so creates exactly `m` bits of correlation.
* **Bounding horizon.** A four-dimensional measurer whose stress and curvature are both
  multiples of the identity, in the ratio the heat balance needs, scaled so the heat crossing
  along one null direction equals the heat of `m` one-bit resets.
* **Expansion history.** Constant expansion rate `1` with no matter.
* **Cosmic web.** Half a unit of mass on the identity tensor and half on its negative.
* **Measured numbers.** Interval end points; an exact inverse-square force; a reversible one-bit
  erasure; a feedback loop that reads the region and extracts no work.
* **Curve-topology premise.** Both carriers are the real line and the curve class is all
  continuous maps, for which the premise is a two-line theorem.

## What this shows, and what it does not

It shows that the premises other than `omegaLower` are jointly consistent:
`nonempty_spinePremises_iff` states that `SpinePremises` is inhabited exactly when the lower
bound holds, and `nonempty_spinePremises_iff_omega` restates that as `separatedOmega ℝ = 9 / 4`.
`emergent_spacetime_witness` is the seven-clause conclusion at the witness.

It does not show that the witness is the physical world. The witness is a flat, empty region
carrying a point-source potential, a toy cascade, and a horizon chosen to balance the books. It
is a consistency model. It also does not prove the lower bound: within this package that field
stays an input.

Several choices are forced, which is evidence that the premises are not vacuous. An empty
spacetime fails `lambda_zero`. A zero potential fails `inner_gauss_flux`. A vacuum bounding
horizon fails `hExport`. A single point mass fails the sign symmetry of the cosmic-web measure
together with `cosmicWebSing`. A fully efficient feedback loop fails `hSzilardCeil`.
-/

namespace Unification.SpineWitness

open Filter Topology Set Matrix
open scoped BigOperators ENNReal Matrix
open Unification.Spine

noncomputable section

/-! ## Baths and the flat vacuum region -/

/-- The bath with unit constant and unit temperature. -/
def unitBath : Landauer.ThermalBath where
  k := 1
  T := 1
  hk := one_pos
  hT := one_pos

/-- The flat vacuum region on `ℝ⁴`. -/
def flatVacuum : Geometry.Region (Geometry.Vec (3 + 1)) (3 + 1) :=
  Geometry.flatRegion (d := 3 + 1) (by norm_num) 0

theorem flatVacuum_R (x : Geometry.Vec (3 + 1)) : flatVacuum.R x = 0 :=
  Geometry.flat_frames_R x

theorem flatVacuum_T (x : Geometry.Vec (3 + 1)) : flatVacuum.T x = 0 :=
  congrFun (Geometry.flat_vacuum_stress (d := 3 + 1) (by norm_num)) x

/-- Measurer field on the flat vacuum: unit resolution, unit constants, zero heat flux. -/
def vacuumMeasurerField (η : ℝ) (hη : 0 < η) : MeasuredSpacetime.MeasurerField flatVacuum where
  ℓ := fun _ => 1
  ℓ_pos := fun _ => one_pos
  c := 1
  c_pos := one_pos
  η := η
  η_pos := hη
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ := fun _ _ => 0
  T_symm := fun x => by
    rw [flatVacuum_T]
    exact Matrix.isSymm_zero
  generators := Geometry.flatEquilibrium
  heat_flux := fun x u _ => by
    rw [flatVacuum_T]
    simp

/-- The horizon registrar of the vacuum measurer field sits at the measurer's temperature. -/
theorem vacuum_registrar_kT (η : ℝ) (hη : 0 < η) (x : Geometry.Vec (3 + 1)) :
    (Chain.horizonRegistrar (vacuumMeasurerField η hη).toPencils x).kT =
      ((vacuumMeasurerField η hη).measurer x).temperature := by
  rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT,
    (vacuumMeasurerField η hη).measurer_temperature_eq_TU x]

/-- Every horizon ledger of the flat vacuum balances: heat and area change both vanish. -/
theorem vacuum_ledgersBalance (η : ℝ) (hη : 0 < η) (x : Geometry.Vec (3 + 1)) :
    MeasuredSpacetime.registrationLedger ((vacuumMeasurerField η hη).measurer x)
      (Chain.horizonRegistrar (vacuumMeasurerField η hη).toPencils x) := by
  intro k hk
  have hA : ((vacuumMeasurerField η hη).measurer x).deltaA k = 0 := by
    rw [((vacuumMeasurerField η hη).measurer x).raychaudhuri_area k hk]
    have hR : ((vacuumMeasurerField η hη).measurer x).R = 0 := flatVacuum_R x
    rw [hR]
    simp
  show (0 : ℝ) = _
  unfold Registration.Registrar.minHeat MeasuredSpacetime.Measurer.recordBits
  rw [hA]
  simp

/-! ## Weak field: a unit point source -/

/-- Three-dimensional coupling at unit sphere area `4π` and unit action constant. -/
def pointCoupling (η : ℝ) : ℝ := LedgerOrbit.newtonGd 3 (4 * Real.pi) 1 η

/-- Inverse-distance potential of a unit point source. -/
def pointPotential (η : ℝ) : ℝ → ℝ := fun r => -(pointCoupling η) * r⁻¹

/-- The radial flux of the point potential through a sphere is the same at every radius. -/
theorem pointPotential_flux (η : ℝ) {x : ℝ} (hx : 0 < x) :
    LedgerOrbit.sphereArea 3 (4 * Real.pi) x * deriv (pointPotential η) x =
      4 * Real.pi * pointCoupling η * 1 := by
  have hd : deriv (pointPotential η) x = -(pointCoupling η) * -(x ^ 2)⁻¹ := by
    unfold pointPotential
    rw [deriv_const_mul_field, deriv_inv]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have h2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  unfold LedgerOrbit.sphereArea
  rw [hd, h2, Real.rpow_two]
  calc 4 * Real.pi * x ^ 2 * (-(pointCoupling η) * -(x ^ 2)⁻¹)
      = 4 * Real.pi * pointCoupling η * (x ^ 2 * (x ^ 2)⁻¹) := by ring
    _ = 4 * Real.pi * pointCoupling η * 1 := by rw [mul_inv_cancel₀ hx2]

/-- Weak-field limit on the flat vacuum: unit point source, inverse-distance potential. -/
def vacuumWeakField (η : ℝ) (hη : 0 < η) :
    LedgerOrbit.WeakFieldLimit 3 flatVacuum (vacuumMeasurerField η hη) where
  unitSphereArea := 4 * Real.pi
  unitSphereArea_pos := by positivity
  sourceMass := 1
  sourceMass_pos := one_pos
  radialPoint := fun _ => 0
  potential := pointPotential η
  potential_differentiable := fun r hr =>
    (differentiableAt_inv hr.ne').const_mul (-(pointCoupling η))
  lambda_zero := fun Λ h => by
    have h0 := congrFun (congrFun (h 0) 0) 0
    rw [flatVacuum_R, flatVacuum_T] at h0
    simpa [Jacobson.minkowskiTrace, Jacobson.minkowskiMatrix] using h0
  exterior_static_vacuum := fun r _ i => by
    rw [flatVacuum_T]
    rfl
  linearised_ricci00_eq_laplacian := fun r hr => by
    rw [flatVacuum_R]
    have hconst :
        (fun x : ℝ => LedgerOrbit.sphereArea 3 (4 * Real.pi) x * deriv (pointPotential η) x)
          =ᶠ[𝓝 r] fun _ => 4 * Real.pi * pointCoupling η * 1 := by
      filter_upwards [lt_mem_nhds hr] with x hx using pointPotential_flux η hx
    have h := (hasDerivAt_const r (4 * Real.pi * pointCoupling η * 1)).congr_of_eventuallyEq
      hconst
    simpa using h
  inner_gauss_flux := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx using (pointPotential_flux η hx).symm
  potential_tendsto_zero := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(pointCoupling η))
    rw [mul_zero] at h
    exact h

/-- The orbit-maintenance premise in the witness model, from the library's `d = 3` equivalence. -/
theorem vacuum_maintainsOrbit (pc : BlackHole.PhysicalConstants) (η : ℝ) (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (LedgerOrbit.effectivePotential 1 (vacuumWeakField η hη).potential) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat
        (BlackHole.hawkingBath pc 1 one_pos) (PolyaReturns.srwReturnProb 3) 1 r₀
        (deriv (deriv (LedgerOrbit.effectivePotential 1 (vacuumWeakField η hη).potential)) r₀)
        1 1 1 1 1)) :=
  (PolyaReturns.ledger_maintenance_bounded_iff_d3_srw (d := 3) (by norm_num)
    (BlackHole.hawkingBath pc 1 one_pos)
    (canonicalCleanOverwrite (BlackHole.hawkingBath pc 1 one_pos))
    one_pos one_pos one_pos one_pos one_pos one_pos
    flatVacuum (vacuumMeasurerField η hη)
    (Chain.horizonRegistrar (vacuumMeasurerField η hη).toPencils)
    (vacuum_registrar_kT η hη) (vacuum_ledgersBalance η hη) (vacuumWeakField η hη)).mpr rfl

/-! ## Cascade: one reversible cycle at every shell -/

/-- The reversible one-bit write-and-reset cycle used at every shell and at the cutoff. -/
def templateCycle (bath : Landauer.ThermalBath) : Landauer.BitRegistrationCycle bath :=
  BitPriceUniform.excessBitCycle bath 0 le_rfl

theorem templateHeat_pos (bath : Landauer.ThermalBath) : 0 < (templateCycle bath).totalHeat := by
  have h : (templateCycle bath).totalHeat = BitPriceUniform.landauerBitPrice bath + 0 :=
    BitPriceUniform.excessBitCycle_totalHeat bath 0 le_rfl
  rw [h, add_zero]
  exact BitPriceUniform.landauerBitPrice_pos bath

/-- With `u = (e / k)^(1/3)` and transfer time `1 / (k u)`, the flux `u² / τ` equals `e`. -/
theorem cube_flux {e k u : ℝ} (he : 0 < e) (hk : 0 < k) (hu : u = (e / k) ^ ((1 : ℝ) / 3)) :
    u ^ 2 / (1 / (k * u)) = e := by
  have hbase : 0 < e / k := div_pos he hk
  have hcube : u ^ (3 : ℕ) = e / k := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    norm_num
  rw [div_div_eq_mul_div, div_one]
  calc u ^ 2 * (k * u) = u ^ (3 : ℕ) * k := by ring
    _ = e / k * k := by rw [hcube]
    _ = e := div_mul_cancel₀ _ hk.ne'

/-- Velocity amplitude at wavenumber `k` for unit record flux. -/
def shellSpeed (bath : Landauer.ThermalBath) (k : ℝ) : ℝ :=
  ((templateCycle bath).totalHeat * 1 / k) ^ ((1 : ℝ) / 3)

theorem shellSpeed_pos (bath : Landauer.ThermalBath) {k : ℝ} (hk : 0 < k) :
    0 < shellSpeed bath k :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (templateHeat_pos bath) one_pos) hk) _

theorem shellSpeed_flux (bath : Landauer.ThermalBath) {k : ℝ} (hk : 0 < k) :
    shellSpeed bath k ^ 2 / (1 / (k * shellSpeed bath k)) =
      (templateCycle bath).totalHeat * 1 :=
  cube_flux (mul_pos (templateHeat_pos bath) one_pos) hk rfl

/-- Shell ledger with unit record flux and no storage. -/
def unitLedger : K41FromLedger.ShellLedgerCut where
  fluxIn := fun _ => 1
  fluxOut := fun _ => 1
  storedRate := fun _ => 0
  hfluxIn0 := one_pos
  chain_link := fun _ => rfl
  balance := fun _ => (add_zero (1 : ℝ)).symm
  no_storage := fun _ => rfl

/-- Dyadic shells starting at unit wavenumber. -/
def unitShells : K41FromLedger.ShellCascade := ⟨1, one_pos⟩

/-- Shell cascade on `bath` with cutoff wavenumber `κ` fixing the viscosity. -/
def witnessShells (bath : Landauer.ThermalBath) (κ : ℝ) (hκ : 0 < κ) :
    BitPriceUniform.SingleBathCascade bath where
  cascade := unitShells
  ledger := unitLedger
  shellCycle := fun _ => templateCycle bath
  u := fun n => shellSpeed bath (unitShells.k n)
  hu := fun n => shellSpeed_pos bath (unitShells.k_pos n)
  tau := fun n => 1 / (unitShells.k n * shellSpeed bath (unitShells.k n))
  htau := fun n =>
    div_pos one_pos (mul_pos (unitShells.k_pos n) (shellSpeed_pos bath (unitShells.k_pos n)))
  quadratic_tau := fun _ => rfl
  flux_eq := fun n => shellSpeed_flux bath (unitShells.k_pos n)
  nu := shellSpeed bath κ / κ
  hnu := div_pos (shellSpeed_pos bath hκ) hκ

/-- The cascade closed at cutoff wavenumber `κ`. -/
def witnessCascade (bath : Landauer.ThermalBath) (κ : ℝ) (hκ : 0 < κ) :
    BitPriceUniform.SingleBathCutoffCascade bath where
  toSingleBathCascade := witnessShells bath κ hκ
  k_d := κ
  hk_d := hκ
  u_d := shellSpeed bath κ
  hu_d := shellSpeed_pos bath hκ
  tau_d := 1 / (κ * shellSpeed bath κ)
  htau_d := div_pos one_pos (mul_pos hκ (shellSpeed_pos bath hκ))
  cutoffCycle := templateCycle bath
  cutoff_quadratic_tau := rfl
  cutoff_flux_eq := shellSpeed_flux bath hκ
  cutoff_reset_balance := by
    show shellSpeed bath κ / κ * κ ^ 2 = 1 / (1 / (κ * shellSpeed bath κ))
    rw [one_div_one_div, pow_two, ← mul_assoc, div_mul_cancel₀ _ hκ.ne']
    exact mul_comm _ _

/-- One interface template serves every shell and the cutoff. -/
def witnessInterface (bath : Landauer.ThermalBath) (κ : ℝ) (hκ : 0 < κ) :
    OneInterface.SelfSimilarCutoffInterface (witnessCascade bath κ hκ) where
  interface :=
    { template := templateCycle bath
      tauRef := 1
      htauRef := one_pos
      energyRef := 1
      henergyRef := one_pos
      timeExp := -((2 : ℝ) / 3)
      energyExp := -((2 : ℝ) / 3) }
  write_shape_eq := fun _ => rfl
  reset_shape_eq := fun _ => rfl
  cutoff_write_shape_eq := rfl
  cutoff_reset_shape_eq := rfl

theorem witnessCascade_cutoffRatio (bath : Landauer.ThermalBath) (κ : ℝ) (hκ : 0 < κ) :
    (witnessCascade bath κ hκ).cutoffRatio = κ := by
  show κ * (1 / 1) = κ
  rw [div_one, mul_one]

/-- With cutoff ratio `T + 1`, the flow number of the witness cascade exceeds `T`. -/
theorem witnessCascade_reynolds_gt (bath : Landauer.ThermalBath) {T : ℝ} (hT : 0 < T)
    (hκ : 0 < T + 1) : T < (witnessCascade bath (T + 1) hκ).reynolds := by
  have hratio :
      (witnessCascade bath (T + 1) hκ).cutoffRatio =
        (witnessCascade bath (T + 1) hκ).reynolds ^ ((3 : ℝ) / 4) :=
    OneInterface.selfSimilarCutoff_ratio_eq (witnessInterface bath (T + 1) hκ)
  rw [witnessCascade_cutoffRatio] at hratio
  have hRe : 0 < (witnessCascade bath (T + 1) hκ).reynolds :=
    (witnessCascade bath (T + 1) hκ).toSingleBathCascade.reynolds_pos
  by_contra hcon
  have hle : (witnessCascade bath (T + 1) hκ).reynolds ≤ T := not_lt.mp hcon
  have h1 : (witnessCascade bath (T + 1) hκ).reynolds ^ ((3 : ℝ) / 4) ≤ T ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hRe.le hle (by norm_num)
  have h2 : T ^ ((3 : ℝ) / 4) < (T + 1) ^ ((3 : ℝ) / 4) :=
    Real.rpow_lt_rpow hT.le (by linarith) (by norm_num)
  have h3 : (T + 1) ^ ((3 : ℝ) / 4) ≤ (T + 1) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_one] at h3
  rw [← hratio] at h1
  linarith

/-! ## Flow recorder from the library's upper sandwich -/

/-- At every cutoff `K` there is a three-dimensional flow recorder with `6 (3K + 1)³` channels,
agreeing with the resolved vertex on the whole space. -/
theorem flowRecorder_nonempty (K : ℕ) :
    Nonempty (Interlock.DimFlowRecorder 3 K (6 * (3 * K + 1) ^ 3)) := by
  obtain ⟨P, Q, D, h⟩ := (Whole.record_finite_bounds K).2
  refine ⟨?_⟩
  show Σ' (R : Whole.SelfUpdateRecorder K (6 * (3 * K + 1) ^ 3))
      (U : Set (Whole.resolvedVelocities K)),
      IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, R.eval v = Whole.resolvedVertex K v v
  exact ⟨⟨P, Q, D⟩, Set.univ, isOpen_univ, Set.univ_nonempty, fun v _ => (h v v).symm⟩

/-- A chosen flow recorder at cutoff `K`. -/
def flowRecorder (K : ℕ) : Interlock.DimFlowRecorder 3 K (6 * (3 * K + 1) ^ 3) :=
  Classical.choice (flowRecorder_nonempty K)

/-! ## Marginal cut: copying one register into another -/

/-- The shear `(a, b) ↦ (a, a + b)` on two copies of an additive group. -/
def shear (G : Type*) [AddGroup G] : (G × G) ≃ (G × G) where
  toFun x := (x.1, x.1 + x.2)
  invFun x := (x.1, -x.1 + x.2)
  left_inv x := Prod.ext rfl (neg_add_cancel_left x.1 x.2)
  right_inv x := Prod.ext rfl (add_neg_cancel_left x.1 x.2)

/-- The shear sends "source times blank" to the copy distribution. -/
theorem shear_copy {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G]
    (p : Landauer.ProbDist G) :
    (p.prod (Landauer.ProbDist.pointMass 0)).mapEquiv (shear G) =
      Landauer.ProbDist.copyDist p := by
  ext ⟨a, b⟩
  show p.prob a * (if -a + b = 0 then 1 else 0) = if b = a then p.prob a else 0
  by_cases h : b = a
  · subst h
    simp
  · have h' : ¬ (-a + b = 0) := fun h0 => h (neg_add_eq_zero.mp h0).symm
    simp [h, h']

theorem fstMarginal_copyDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Landauer.ProbDist Ω) :
    FeedbackBound.fstMarginal (Landauer.ProbDist.copyDist p) = p := by
  ext x
  simp [FeedbackBound.fstMarginal, Landauer.ProbDist.copyDist]

theorem sndMarginal_copyDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Landauer.ProbDist Ω) :
    FeedbackBound.sndMarginal (Landauer.ProbDist.copyDist p) = p := by
  ext x
  simp [FeedbackBound.sndMarginal, Landauer.ProbDist.copyDist]

/-- Copying a uniform register of `2 ^ m` states creates exactly `m` bits of correlation. -/
theorem copy_mutualInfoBits (m : ℕ) :
    StosszahlFromErasure.mutualInfoBits
      (((Landauer.ProbDist.uniform : Landauer.ProbDist (Fin (2 ^ m))).prod
        (Landauer.ProbDist.pointMass 0)).mapEquiv (shear (Fin (2 ^ m)))) = m := by
  rw [shear_copy, StosszahlFromErasure.mutualInfoBits_eq_sub, fstMarginal_copyDist,
    sndMarginal_copyDist]
  unfold StosszahlFromErasure.entropyBits
  rw [Landauer.shannonEntropy_copyDist, Landauer.shannonEntropy_uniform, Fintype.card_fin]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  push_cast
  rw [Real.log_pow, add_sub_cancel_right, mul_div_assoc, div_self hlog, mul_one]

/-- The same count, as the per-tick coarse entropy increase of the product description. -/
theorem copy_coarseEntropyIncreaseBits (m : ℕ) :
    StosszahlFromErasure.coarseEntropyIncreaseBits (shear (Fin (2 ^ m)))
      (Landauer.ProbDist.uniform : Landauer.ProbDist (Fin (2 ^ m)))
      (Landauer.ProbDist.pointMass 0) = m := by
  rw [StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits]
  exact copy_mutualInfoBits m

/-! ## Registrar run: `n` one-bit resets on a single cell -/

/-- A one-cell registrar that resets and rewrites its cell `n` times, each reset reversible. -/
def cycleRegistrar (bath : Landauer.ThermalBath) (n : ℕ) :
    SteadyRegistrar.SteadyRegistrar Unit where
  bath := bath
  ops := SteadyRegistrar.cycle () n
  start := Finset.univ
  final := Finset.univ
  valid := SteadyRegistrar.run_cycle () Finset.univ (Finset.mem_univ ()) n
  erasure := fun _ => SteadyRegistrar.quasistaticErasure bath
  erased_uniform := fun _ => rfl
  erased_blank := fun _ => ⟨false, rfl⟩

/-- The corresponding finite registrar run. -/
def cycleRun (bath : Landauer.ThermalBath) (n : ℕ) : RecordPrice.FiniteRegistrarRun Unit bath :=
  RecordPrice.FiniteRegistrarRun.ofSteadyRegistrar (cycleRegistrar bath n)

theorem cycleRun_erasedBits (bath : Landauer.ThermalBath) (n : ℕ) :
    (cycleRun bath n).erasedBits = n := by
  have h := ((cycleRun bath n).erasedBits_eq_resets_of_uniform
    (RecordPrice.ofSteadyRegistrar_spec (cycleRegistrar bath n)).2).2
  rw [h]
  show ((SteadyRegistrar.resets (SteadyRegistrar.cycle () n) : ℕ) : ℝ) = n
  rw [SteadyRegistrar.resets_cycle]

/-! ## Bounding horizon -/

/-- The null direction `e₀ + e₁` in four dimensions. -/
def nullVec4 : Fin 4 → ℝ :=
  (1 : ℝ) • Jacobson.basisVec ⟨0, by omega⟩ + (1 : ℝ) • Jacobson.basisVec ⟨1, by omega⟩

theorem nullVec4_isNull : Jacobson.IsNull nullVec4 :=
  Jacobson.isNull_time_add_space (by omega : 3 ≤ 4) ⟨1, by omega⟩ (by decide) 1 (by norm_num)

theorem nullVec4_dot_pos : 0 < nullVec4 ⬝ᵥ nullVec4 :=
  MeasuredSpacetime.dotProduct_pos_of_isNull nullVec4_isNull

/-- A four-dimensional measurer with unit resolution and constants, curvature `r • 1` and
stress `(η r / 2π) • 1`, so that its heat ledger balances for every `r`. -/
def horizonMeasurer (η : ℝ) (hη : 0 < η) (r : ℝ) : MeasuredSpacetime.Measurer 4 where
  ℓ := 1
  ℓ_pos := one_pos
  c := 1
  c_pos := one_pos
  ħ := 1
  ħ_pos := one_pos
  η := η
  η_pos := hη
  T := (1 / (2 * Real.pi) * η * r) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  R := r • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  T_symm := Matrix.isSymm_one.smul _
  R_symm := Matrix.isSymm_one.smul _
  pencil := 1
  pencil_pos := one_pos
  deltaQ := fun k => 1 / (2 * Real.pi) * η * r * (k ⬝ᵥ k)
  deltaA := fun k => r * (k ⬝ᵥ k)
  heat_flux := fun k _ => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  raychaudhuri_area := fun k _ => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring

theorem horizonMeasurer_temperature (η : ℝ) (hη : 0 < η) (r : ℝ) :
    (horizonMeasurer η hη r).temperature = 1 / (2 * Real.pi) := by
  rw [MeasuredSpacetime.measurer_temperature]
  show (1 : ℝ) * 1 / (2 * Real.pi * 1) = 1 / (2 * Real.pi)
  rw [mul_one, mul_one]

theorem horizonMeasurer_balanced (η : ℝ) (hη : 0 < η) (r : ℝ) :
    MeasuredSpacetime.LedgerBalances (horizonMeasurer η hη r) := by
  intro k _
  rw [horizonMeasurer_temperature]
  show 1 / (2 * Real.pi) * η * r * (k ⬝ᵥ k) = 1 / (2 * Real.pi) * η * (r * (k ⬝ᵥ k))
  ring

/-- The scale `r` at which the heat crossing along `nullVec4` equals `H`. -/
def horizonScale (η H : ℝ) : ℝ := H / (1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4))

theorem horizonMeasurer_export (η : ℝ) (hη : 0 < η) (H : ℝ) :
    H ≤ (horizonMeasurer η hη (horizonScale η H)).deltaQ nullVec4 := by
  have hpos : 0 < 1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4) :=
    mul_pos (mul_pos (by positivity) hη) nullVec4_dot_pos
  have hEq :
      1 / (2 * Real.pi) * η * (H / (1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4))) *
          (nullVec4 ⬝ᵥ nullVec4) = H := by
    have hring :
        1 / (2 * Real.pi) * η * (H / (1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4))) *
            (nullVec4 ⬝ᵥ nullVec4) =
          H / (1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4)) *
            (1 / (2 * Real.pi) * η * (nullVec4 ⬝ᵥ nullVec4)) := by ring
    rw [hring, div_mul_cancel₀ _ hpos.ne']
  exact hEq.ge

/-! ## Expansion history, cosmic web, feedback loop -/

/-- Constant expansion rate `1` with no matter and no pressure. -/
def steadyExpansion (pc : BlackHole.PhysicalConstants) : Cosmology.ConservedFLRW pc where
  H := fun _ => 1
  hH_pos := fun _ => one_pos
  H' := fun _ => 0
  hH_deriv := fun t => hasDerivAt_const t (1 : ℝ)
  ρ := fun _ => 0
  p := fun _ => 0
  ρ' := fun _ => 0
  hρ_deriv := fun t => hasDerivAt_const t (0 : ℝ)
  continuity := fun _ => by simp

theorem steadyExpansion_balance (pc : BlackHole.PhysicalConstants) (t : ℝ) :
    Cosmology.apparentHeatFlux (steadyExpansion pc).toFLRWHistory t =
      (canonicalBathRegistrar
        (Cosmology.apparentBath (steadyExpansion pc).toFLRWHistory t)).minHeat
        (deriv (Cosmology.apparentBits (steadyExpansion pc).toFLRWHistory) t) := by
  refine (Cosmology.apparent_registration_iff_friedmann_raychaudhuri
    (steadyExpansion pc).toFLRWHistory t
    (canonicalBathRegistrar (Cosmology.apparentBath (steadyExpansion pc).toFLRWHistory t))
    rfl).mpr ?_
  show (0 : ℝ) = -4 * Real.pi * pc.G * ((0 : ℝ) + (0 : ℝ) / pc.c ^ 2)
  simp

/-- The identity tensor as a symmetric `3 × 3` tensor. -/
def webOne : CosmicWebAlphabet.Sym3 := ⟨1, Matrix.isSymm_one⟩

/-- Half a unit of mass on the identity tensor and half on its negative. -/
def webMeasure : MeasureTheory.Measure CosmicWebAlphabet.Sym3 :=
  (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac webOne +
    (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (-webOne)

instance webMeasure_isProbability : MeasureTheory.IsProbabilityMeasure webMeasure :=
  ⟨by simp [webMeasure, ENNReal.inv_two_add_inv_two]⟩

theorem webMeasure_neg :
    MeasureTheory.Measure.map (Neg.neg : CosmicWebAlphabet.Sym3 → CosmicWebAlphabet.Sym3)
      webMeasure = webMeasure := by
  unfold webMeasure
  rw [MeasureTheory.Measure.map_add _ _ CosmicWebAlphabet.measurable_neg_sym3,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    MeasureTheory.Measure.map_dirac' CosmicWebAlphabet.measurable_neg_sym3,
    MeasureTheory.Measure.map_dirac' CosmicWebAlphabet.measurable_neg_sym3,
    CosmicWebAlphabet.neg_neg_sym3]
  exact add_comm _ _

theorem webMeasure_singular : webMeasure CosmicWebAlphabet.singularSet = 0 := by
  have hm : MeasurableSet CosmicWebAlphabet.singularSet :=
    (isClosed_eq (continuous_subtype_val.matrix_det) continuous_const).measurableSet
  have h1 : webOne ∉ CosmicWebAlphabet.singularSet := by
    show ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ).det = 0)
    rw [Matrix.det_one]
    exact one_ne_zero
  have h2 : (-webOne) ∉ CosmicWebAlphabet.singularSet := by
    show ¬ ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0)
    rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    norm_num
  simp [webMeasure, MeasureTheory.Measure.dirac_apply' _ hm, h1, h2]

/-- An energy landscape `-kT log p` has `p` as its thermal equilibrium law. -/
theorem gibbs_neg_log {Ω : Type*} [Fintype Ω] [Nonempty Ω] (bath : Landauer.ThermalBath)
    (p : Landauer.ProbDist Ω) (hp : ∀ x, 0 < p.prob x) :
    WriteFluctuation.gibbs bath (fun x => -bath.kT * Real.log (p.prob x)) = p := by
  have hb : ∀ x,
      WriteFluctuation.boltzmann bath (fun x => -bath.kT * Real.log (p.prob x)) x =
        p.prob x := by
    intro x
    show Real.exp (-(-bath.kT * Real.log (p.prob x)) / bath.kT) = p.prob x
    rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ bath.kT_pos.ne', Real.exp_log (hp x)]
  have hZ : WriteFluctuation.partition bath (fun x => -bath.kT * Real.log (p.prob x)) = 1 :=
    (Finset.sum_congr rfl fun x _ => hb x).trans p.sum_eq_one
  ext x
  show WriteFluctuation.boltzmann bath (fun x => -bath.kT * Real.log (p.prob x)) x /
      WriteFluctuation.partition bath (fun x => -bath.kT * Real.log (p.prob x)) = p.prob x
  rw [hZ, hb, div_one]

theorem regionLaw_pos (b : Bool) : 0 < Anchors.SzilardEngine.regionLaw.prob b := by
  cases b <;> norm_num [Anchors.SzilardEngine.regionLaw, Anchors.SzilardEngine.occupancy]

/-- Energy landscape whose equilibrium law is the printed region occupancy. -/
def regionEnergy (bath : Landauer.ThermalBath) : Bool → ℝ :=
  fun b => -bath.kT * Real.log (Anchors.SzilardEngine.regionLaw.prob b)

/-- A feedback loop that reads the region without error and then does nothing: no heat, no
work, the landscape unchanged. -/
def idleFeedback (bath : Landauer.ThermalBath) :
    FeedbackBound.FeedbackProcess (X := Bool) (M := Bool) bath where
  E₀ := regionEnergy bath
  E₁ := regionEnergy bath
  joint := FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id
  initial_gibbs := by
    rw [show WriteFluctuation.gibbs bath (regionEnergy bath) = Anchors.SzilardEngine.regionLaw
      from gibbs_neg_log bath _ regionLaw_pos]
    exact FeedbackBound.fstMarginal_channelJoint _ _
  drive := fun m =>
    { initial :=
        FeedbackBound.condDist
          (FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id) m
      final :=
        FeedbackBound.condDist
          (FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id) m
      heat := 0
      second_law := by simp [Landauer.ThermalBath.entropyChange] }
  drive_initial := fun _ => rfl
  workExt := fun _ => 0
  first_law := fun _ => by simp

theorem idleFeedback_ceiling (bath : Landauer.ThermalBath) :
    (idleFeedback bath).meanWorkExt + (idleFeedback bath).deltaF ≤
      (Anchors.SzilardEngine.excess : ℝ) * bath.kT := by
  have h1 : (idleFeedback bath).meanWorkExt = 0 := by
    unfold FeedbackBound.FeedbackProcess.meanWorkExt
    show ∑ m : Bool, (FeedbackBound.sndMarginal (idleFeedback bath).joint).prob m * (0 : ℝ) = 0
    simp
  have h2 : (idleFeedback bath).deltaF = 0 := by
    unfold FeedbackBound.FeedbackProcess.deltaF
    exact sub_self _
  rw [h1, h2, add_zero]
  exact mul_nonneg (by norm_num [Anchors.SzilardEngine.excess]) bath.kT_pos.le

theorem quasistatic_ceiling (bath : Landauer.ThermalBath) :
    (SteadyRegistrar.quasistaticErasure bath).heat ≤
      (Anchors.LandauerErasure.erasureHi : ℝ) * bath.kT := by
  have h := Anchors.LandauerErasure.floor_inside_measured_interval.2
  show bath.kT * Real.log 2 ≤ (Anchors.LandauerErasure.erasureHi : ℝ) * bath.kT
  calc bath.kT * Real.log 2 ≤ bath.kT * (Anchors.LandauerErasure.erasureHi : ℝ) :=
        mul_le_mul_of_nonneg_left h.le bath.kT_pos.le
    _ = (Anchors.LandauerErasure.erasureHi : ℝ) * bath.kT := mul_comm _ _

/-! ## Curve-topology premise on the real line -/

/-- On the real line with all continuous maps as the curve class, a bijection that preserves
the class in both directions is continuous with continuous inverse. -/
def lineCurvePremise : CausalTime.MalamentTimelikeTopologyPremise ℝ ℝ where
  timelikeCurve₁ := {γ | Continuous γ}
  timelikeCurve₂ := {γ | Continuous γ}
  pastFutureDistinguishing := True
  timelikeCurves_determine_topology := fun _ f h => by
    constructor
    · exact (h id).mp continuous_id
    · have hc : Continuous (⇑f ∘ ⇑f.symm) := by
        have hid : (⇑f ∘ ⇑f.symm) = id := funext fun x => f.apply_symm_apply x
        rw [hid]
        exact continuous_id
      exact (h ⇑f.symm).mpr hc

/-! ## Assembling the witness -/

/-- Record density of the witness: the horizon value in natural units. -/
def wEta : ℝ := BlackHole.jacobsonEta BlackHole.naturalUnits

theorem wEta_pos : 0 < wEta := BlackHole.jacobsonEta_pos BlackHole.naturalUnits

/-- Horizon threshold for the flow number at unit mass in natural units. -/
def wThreshold : ℝ := Interlock.horizonInterlockThreshold BlackHole.naturalUnits 1

theorem wThreshold_pos : 0 < wThreshold :=
  Interlock.horizonInterlockThreshold_pos BlackHole.naturalUnits 1

theorem wCutoff_pos : 0 < wThreshold + 1 := by
  have := wThreshold_pos
  linarith

/-- The witness cascade: unit bath, cutoff ratio one above the threshold. -/
def wCascade : BitPriceUniform.SingleBathCutoffCascade unitBath :=
  witnessCascade unitBath (wThreshold + 1) wCutoff_pos

/-- Integer cutoff of the witness cascade. -/
def wK : ℕ := ⌊wCascade.cutoffRatio⌋₊

/-- Channel count of the witness flow recorder. -/
def wM : ℕ := 6 * (3 * wK + 1) ^ 3

/-- Heat of `wM` reversible one-bit resets at the bounding horizon's temperature. -/
def wHeat : ℝ := (cycleRun (horizonMeasurer wEta wEta_pos 0).bath wM).totalHeat

/-- The bounding horizon of the witness. -/
def wHorizon : MeasuredSpacetime.Measurer 4 :=
  horizonMeasurer wEta wEta_pos (horizonScale wEta wHeat)

theorem wHorizon_export :
    (cycleRun wHorizon.bath wM).totalHeat ≤ wHorizon.deltaQ nullVec4 :=
  horizonMeasurer_export wEta wEta_pos wHeat

/-- **The witness.** Every field of `SpinePremises` except `omegaLower` is built explicitly;
`omegaLower` is the argument `ω`. -/
def spineWitness (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises where
  pc := BlackHole.naturalUnits
  M_bh := 1
  hM_bh := one_pos
  spatialDim := 3
  hSpatialDim := by norm_num
  Spacetime := Geometry.Vec (3 + 1)
  spacetimeRegion := flatVacuum
  measurerField := vacuumMeasurerField wEta wEta_pos
  ledgersBalance := vacuum_ledgersBalance wEta wEta_pos
  weakField := vacuumWeakField wEta wEta_pos
  orbL := 1
  hOrbL := one_pos
  orbMass := 1
  hOrbMass := one_pos
  orbDelta0 := 1
  hOrbDelta0 := one_pos
  orbDeltaV := 1
  hOrbDeltaV := one_pos
  orbEps := 1
  hOrbEps := one_pos
  orbDt := 1
  hOrbDt := one_pos
  maintainsOrbit := vacuum_maintainsOrbit BlackHole.naturalUnits wEta wEta_pos
  cascadeBath := unitBath
  cascade := wCascade
  selfSimilar := witnessInterface unitBath (wThreshold + 1) wCutoff_pos
  hRe_gt := witnessCascade_reynolds_gt unitBath wThreshold_pos wCutoff_pos
  flowChannels := wM
  flowRec := flowRecorder wK
  MargA := Fin (2 ^ wM)
  instFintypeMargA := inferInstance
  MargB := Fin (2 ^ wM)
  instFintypeMargB := inferInstance
  HorCell := Unit
  instDecEqHorCell := inferInstance
  instFintypeHorCell := inferInstance
  marginalStep := shear (Fin (2 ^ wM))
  pA := Landauer.ProbDist.uniform
  pB := Landauer.ProbDist.pointMass 0
  hDiscard := (copy_coarseEntropyIncreaseBits wM).ge
  horDim := 4
  horMeasurer := wHorizon
  horBalanced := horizonMeasurer_balanced wEta wEta_pos (horizonScale wEta wHeat)
  horNull := nullVec4
  hHorNull := nullVec4_isNull
  hHorEta := rfl
  stepRun := cycleRun wHorizon.bath wM
  hErase := (copy_mutualInfoBits wM).le.trans (cycleRun_erasedBits wHorizon.bath wM).ge
  hExport := wHorizon_export
  flrw := steadyExpansion BlackHole.naturalUnits
  flrwBalance := steadyExpansion_balance BlackHole.naturalUnits
  cosmicWebMeasure := webMeasure
  instCosmicWebProb := webMeasure_isProbability
  cosmicWebNeg := webMeasure_neg
  cosmicWebSing := webMeasure_singular
  gwM1 := (Anchors.AreaTheoremGW150914.m1Lo : ℝ)
  hGwM1Lo := le_rfl
  hGwM1Hi := by norm_num [Anchors.AreaTheoremGW150914.m1Lo, Anchors.AreaTheoremGW150914.m1Hi]
  gwM2 := (Anchors.AreaTheoremGW150914.m2Lo : ℝ)
  hGwM2Lo := le_rfl
  hGwM2Hi := by norm_num [Anchors.AreaTheoremGW150914.m2Lo, Anchors.AreaTheoremGW150914.m2Hi]
  gwMf := (Anchors.AreaTheoremGW150914.mfLo : ℝ)
  hGwMfLo := le_rfl
  gwChi1 := 0
  hGwChi1Lo := le_rfl
  hGwChi1Hi := zero_le_one
  gwChi2 := 0
  hGwChi2Lo := le_rfl
  hGwChi2Hi := zero_le_one
  gwChif := (Anchors.AreaTheoremGW150914.chiFLo : ℝ)
  hGwChifLo := le_rfl
  hGwChifHi := by
    norm_num [Anchors.AreaTheoremGW150914.chiFLo, Anchors.AreaTheoremGW150914.chiFHi]
  gw250114M := 30.9
  hGw250114M := le_rfl
  bellS := (Anchors.BellCHSH.circuitLo : ℝ)
  hBellS := le_rfl
  opticalClockV := 1
  hOpticalClockV := ⟨by norm_num, by norm_num⟩
  torsionK3 := 1
  hTorsionK3 := one_pos
  torsionEps := 0
  hTorsionEps := by
    norm_num [Anchors.InverseSquareLaw.deviationFloor, Anchors.InverseSquareLaw.rMaxMicron,
      Anchors.InverseSquareLaw.rMinMicron]
  torsionF := fun r => 1 / r ^ 2
  hTorsionFitLo := by simp
  hTorsionFitHi := by simp
  landauerBath := unitBath
  landauerProc := SteadyRegistrar.quasistaticErasure unitBath
  landauerBlank := false
  hLandauerInit := rfl
  hLandauerFinal := rfl
  hLandauerCeil := quasistatic_ceiling unitBath
  szilardBath := unitBath
  szilardProc := idleFeedback unitBath
  hSzilardJoint := rfl
  hSzilardCeil := idleFeedback_ceiling unitBath
  MalamentM₁ := ℝ
  instTopM₁ := inferInstance
  MalamentM₂ := ℝ
  instTopM₂ := inferInstance
  malament := lineCurvePremise
  hMalamentDist := trivial
  omegaLower := ω

/-! ## Consistency statements -/

/-- The premises are jointly satisfiable exactly when the one field not built here, the lower
bound on the matrix-multiplication rank, is satisfiable. -/
theorem nonempty_spinePremises_iff :
    Nonempty SpinePremises ↔ Nonempty RootNineFourths.ExternalOmegaNineFourths :=
  ⟨fun ⟨P⟩ => ⟨P.omegaLower⟩, fun ⟨ω⟩ => ⟨spineWitness ω⟩⟩

/-- The lower-bound field is satisfiable exactly when the rank exponent equals `9 / 4`. -/
theorem nonempty_externalOmega_iff :
    Nonempty RootNineFourths.ExternalOmegaNineFourths ↔
      OmegaUpper.separatedOmega ℝ = (9 : ℝ) / 4 := by
  constructor
  · rintro ⟨ω⟩
    exact (OmegaUpper.externalOmegaNineFourths_implies_omega_eq_nine_fourths ω).1
  · intro h
    refine ⟨{ c := 1, hc := one_pos, n₀ := 1, rankLower := fun n hn => ?_ }⟩
    rw [one_mul, ← h]
    exact OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ hn

/-- The premises are jointly satisfiable exactly when the rank exponent equals `9 / 4`. -/
theorem nonempty_spinePremises_iff_omega :
    Nonempty SpinePremises ↔ OmegaUpper.separatedOmega ℝ = (9 : ℝ) / 4 :=
  nonempty_spinePremises_iff.trans nonempty_externalOmega_iff

/-- The witness lives in three spatial dimensions, as the entry theorem requires. -/
theorem spineWitness_spatialDim (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (spineWitness ω).spatialDim = 3 := rfl

/-- The seven-clause conclusion of the entry theorem at the witness. -/
theorem emergent_spacetime_witness (ω : RootNineFourths.ExternalOmegaNineFourths) :
    BulkClause (spineWitness ω) ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause (spineWitness ω) ∧
    ObservationMatchClause (spineWitness ω) ∧
    PerPulseLawsClause :=
  emergent_spacetime (spineWitness ω)

end

end Unification.SpineWitness
