import SpineCutBudget

/-!
# Compact spine at the curvature threshold

Build the three local imports as in SpineCutBudget.lean. With the same
temporary directory on LEAN_PATH, finish from lean/mathlib with

```sh
lean --root=../../checks -o "$out/SpineCutBudget.olean" ../../checks/SpineCutBudget.lean
lean ../../checks/SpineInvariant.lean
```

The measured field and exterior orbit share a source. The central
null vector is fixed. The least feasible concentration is specified
symbolically because the least channel count is noncomputable.
The remaining observation and cosmology data are inherited from
curvedWitness. Its external rank premise is still required.
-/

open Unification Unification.Spine Unification.SpineWitness Unification.Jacobson Unification.MeasuredSpacetime
open Unification.SpineWitnessCurved Unification.SpineWitnessMatter
noncomputable section
namespace SpineCutBudget.SharedHorizon.Density.Single

/-- The compact recorder's threshold is attained by concentrating the
source, with no change to the null generator or measurement apparatus. -/
def minimumScale := Real.sqrt (price center * leastChannels 3 mK / center.deltaQ nullVec4)

theorem minimum_gt_one : 1 < minimumScale := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  unfold minimumScale
  rw [← not_le,Real.sqrt_le_iff,not_and]
  intro _
  rw [one_pow,not_le]
  apply (one_lt_div pos).mpr
  apply lt_of_not_ge
  intro funded
  exact compact_obstruction 0 nullVec4 nullVec4_isNull
    (by norm_num [nullVec4,basisVec]) (leastRecorder 3 mK) ((fixed _).mpr funded)

theorem concentration_iff {a : ℝ} (ha : 1 ≤ a) : funded a ↔ minimumScale ≤ a := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  rw [ricci_decision,ricci_signal,center_signal,← div_le_iff₀ pos,minimumScale,
    Real.sqrt_le_iff]
  exact ⟨fun h => ⟨by linarith,h⟩,fun h => h.2⟩

theorem field_check (a : ℝ) : FieldTest (measurements a) (by decide : 3 ≤ 4) :=
  fun x => (finite_balance _ _).mp (ledger a x)

theorem orbit_check {a : ℝ} (ha : 1 ≤ a) :
    OrbitTest (exterior ha) ((measurements a).measurer 0).bath 1 1 1 1 1 1 := by
  have bal := (field_registration _ _).mp (field_check a)
  exact (orbit_transfer _ (exterior ha) (by decide) bal
    (BlackHole.hawkingBath BlackHole.naturalUnits 1 one_pos)
    one_pos one_pos one_pos one_pos one_pos one_pos).mpr ⟨1,one_pos,SpineWitnessCurved.orbit⟩

def sufficient (a : ℝ) (U : Matˣ) : Prop :=
  price center * leastChannels 3 mK ≤
    2 * (stressScale wEta * Real.sqrt (ricciSquare a 0 U / 2))

def fromInvariant (ω : RootNineFourths.ExternalOmegaNineFourths) {a : ℝ} (ha : 1 ≤ a)
    (U : Matˣ) (ok : sufficient a U) : SpinePremises :=
  let P := curvedWitness ω
  @completeOrbitField Plane 3 (by decide) (chart a) (measurements a) (field_check a) 0
    (exterior ha) (orbit_check ha) BlackHole.naturalUnits 1 one_pos unitBath mCascade
    nullVec4 nullVec4_isNull
    ((probe_flow_iff _ (by decide) nullVec4_isNull (ledger a 0) mK).mpr
      ((square_decision a U).mpr ok))
    P.selfSimilar P.hRe_gt rfl P.flrw P.flrwBalance
    P.cosmicWebMeasure P.instCosmicWebProb P.cosmicWebNeg P.cosmicWebSing P.gwM1 P.hGwM1Lo
    P.hGwM1Hi P.gwM2 P.hGwM2Lo P.hGwM2Hi P.gwMf P.hGwMfLo P.gwChi1 P.hGwChi1Lo P.hGwChi1Hi
    P.gwChi2 P.hGwChi2Lo P.hGwChi2Hi P.gwChif P.hGwChifLo P.hGwChifHi P.gw250114M P.hGw250114M
    P.bellS P.hBellS P.opticalClockV P.hOpticalClockV P.torsionK3 P.hTorsionK3 P.torsionEps
    P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi P.landauerBath P.landauerProc
    P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil P.szilardBath P.szilardProc
    P.hSzilardJoint P.hSzilardCeil P.MalamentM₁ P.instTopM₁ P.MalamentM₂ P.instTopM₂ P.malament
    P.hMalamentDist P.omegaLower

def atMinimum (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :=
  fromInvariant ω minimum_gt_one.le U ((square_decision _ U).mp
    ((concentration_iff minimum_gt_one.le).mpr le_rfl))

theorem same_spine (ω : RootNineFourths.ExternalOmegaNineFourths) (U V : Matˣ) :
    atMinimum ω U = atMinimum ω V := rfl

theorem cost_formula (a : ℝ) :
    (cycleRun ((measurements a).measurer 0).bath (leastChannels 3 mK)).totalHeat =
      ((measurements a).measurer 0).deltaQ nullVec4 ↔
      price center * leastChannels 3 mK = a ^ 2 * center.deltaQ nullVec4 := by
  have cost : price ((measurements a).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  have heat : ((measurements a).measurer 0).deltaQ nullVec4 =
      signal (concentrated a) := local_signal a
  rw [cycle_price ((measurements a).measurer 0),cost,heat,center_signal]

theorem exact_cost :
    (cycleRun ((measurements minimumScale).measurer 0).bath (leastChannels 3 mK)).totalHeat =
      ((measurements minimumScale).measurer 0).deltaQ nullVec4 := by
  have pos : 0 < center.deltaQ nullVec4 := (interior_positive 0 (by norm_num)).2.1
  apply (cost_formula minimumScale).mpr
  have nn := div_nonneg (mul_nonneg (price_pos center).le
    (Nat.cast_nonneg (α := ℝ) (leastChannels 3 mK))) pos.le
  rw [minimumScale,Real.sq_sqrt nn,div_mul_cancel₀ _ pos.ne']

theorem minimum_spec (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :
    let P := atMinimum ω U
    P.horMeasurer = P.measurerField.measurer (0 : Plane) ∧
    P.horNull = nullVec4 ∧ P.weakField.potential = weak.potential ∧
    P.flowChannels = leastChannels 3 mK ∧
    P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull ∧
    ((BulkClause P ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause P ∧ ObservationMatchClause P ∧ PerPulseLawsClause) ∧
      RegistrationCore.Schwarzschild.EmergentTimeClause) :=
  ⟨rfl,rfl,rfl,rfl,exact_cost,emergent_spacetime_with_time _⟩

#print axioms minimum_gt_one
#print axioms concentration_iff
#print axioms field_check
#print axioms orbit_check
#print axioms fromInvariant
#print axioms atMinimum
#print axioms same_spine
#print axioms cost_formula
#print axioms exact_cost
#print axioms minimum_spec

theorem invariant_iff {a : ℝ} (ha : 1 ≤ a) (U : Matˣ) :
    sufficient a U ↔ minimumScale ≤ a :=
  (square_decision a U).symm.trans (concentration_iff ha)

#print axioms invariant_iff

section Stages

open Unification.StosszahlFromErasure Unification.RecordPrice Unification.Landauer

variable {Cell A B : Type} [DecidableEq Cell] [Fintype Cell] [Fintype A] [Fintype B]
  {bath : ThermalBath}

def resetLoss (R : FiniteRegistrarRun Cell bath) (i : Fin (SteadyRegistrar.resets R.ops)) :=
  (R.resetProc i).heat - bath.kT * (shannonEntropy (R.resetProc i).initial -
    shannonEntropy (R.resetProc i).final)

/-- The heat above the erased-bit floor is exactly the sum of nonnegative
write heats and reset losses, even for nonuniform reset distributions. -/
theorem stage_sum (R : FiniteRegistrarRun Cell bath) :
    R.writeHeat + ∑ i, resetLoss R i =
      R.totalHeat - R.erasedBits * (bath.kT * Real.log 2) := by
  unfold resetLoss FiniteRegistrarRun.totalHeat FiniteRegistrarRun.resetHeat
    FiniteRegistrarRun.erasedBits FiniteRegistrarRun.erasedEntropy
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  field_simp
  ring

theorem stage_bounds (R : FiniteRegistrarRun Cell bath) {budget : ℝ}
    (cap : R.totalHeat - R.erasedBits * (bath.kT * Real.log 2) ≤ budget) :
    (∀ j, (R.writeProc j).heat ≤ budget) ∧ (∀ i, resetLoss R i ≤ budget) := by
  rw [← stage_sum] at cap
  have nn (i) : 0 ≤ resetLoss R i := sub_nonneg.mpr (heat_ge_of_second_law _)
  constructor
  · intro j
    have le : (R.writeProc j).heat ≤ R.writeHeat :=
      Finset.single_le_sum (fun k _ => R.writeProc_heat_nonneg k) (Finset.mem_univ j)
    exact le.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i)).trans cap)
  · intro i
    exact (Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left R.writeHeat_nonneg).trans cap)

variable {m : ℕ} (rec : Interlock.DimFlowRecorder 3 mK m)
  (T : (A × B) ≃ (A × B)) (p : ProbDist A) (q : ProbDist B)

include rec in
theorem rigid_cut (H : Measurer 4) (R : FiniteRegistrarRun Cell H.bath)
    (discard : (m : ℝ) ≤ coarseEntropyIncreaseBits T p q)
    (erase : mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits)
    (cap : R.totalHeat ≤ price H * leastChannels 3 mK) :
    m = leastChannels 3 mK ∧ coarseEntropyIncreaseBits T p q = m ∧
    R.erasedBits = m ∧ R.totalHeat = price H * m ∧
    (∀ j, (R.writeProc j).heat = 0) ∧ (∀ i, resetLoss R i = 0) := by
  rw [← coarseEntropyIncreaseBits_eq_mutualInfoBits] at erase
  have lower : (leastChannels 3 mK : ℝ) ≤ m := Nat.cast_le.mpr (least_le rec)
  have floor : price H * R.erasedBits ≤ R.totalHeat := by
    rw [mul_comm]
    exact R.totalHeat_ge_erasedBits
  have upper := le_of_mul_le_mul_left (floor.trans cap) (price_pos H)
  have eq := le_antisymm ((discard.trans erase).trans upper) lower
  have bits := le_antisymm (upper.trans lower) (discard.trans erase)
  have heat := le_antisymm (cap.trans_eq (congrArg (price H * ·) eq.symm))
    (by rw [← bits]; exact floor)
  have exactRun : R.totalHeat - R.erasedBits * (H.bath.kT * Real.log 2) ≤ 0 := by
    rw [heat,bits,price,mul_comm,sub_self]
  obtain ⟨writes,resets⟩ := stage_bounds R exactRun
  exact ⟨Nat.cast_injective (R := ℝ) eq,le_antisymm (erase.trans bits.le) discard,
    bits,heat,fun j => le_antisymm (writes j) (R.writeProc_heat_nonneg j),
    fun i => le_antisymm (resets i) (sub_nonneg.mpr (heat_ge_of_second_law _))⟩

include rec in
theorem minimum_forces (R : FiniteRegistrarRun Cell ((measurements minimumScale).measurer 0).bath)
    (discard : (m : ℝ) ≤ coarseEntropyIncreaseBits T p q)
    (erase : mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits)
    (exported : R.totalHeat ≤ ((measurements minimumScale).measurer 0).deltaQ nullVec4) :
    m = leastChannels 3 mK ∧ coarseEntropyIncreaseBits T p q = m ∧
    R.erasedBits = m ∧ R.totalHeat = price ((measurements minimumScale).measurer 0) * m ∧
    (∀ j, (R.writeProc j).heat = 0) ∧ (∀ i, resetLoss R i = 0) := by
  apply rigid_cut rec T p q _ R discard erase
  rw [← exact_cost,cycle_price ((measurements minimumScale).measurer 0)] at exported
  exact exported

include rec in
/-- At larger concentrations the additional heat must cover both the
extra erased bits and all thermodynamic losses, jointly. -/
theorem excess_bound (a : ℝ) (R : FiniteRegistrarRun Cell ((measurements a).measurer 0).bath)
    (discard : (m : ℝ) ≤ coarseEntropyIncreaseBits T p q)
    (erase : mutualInfoBits ((p.prod q).mapEquiv T) ≤ R.erasedBits)
    (exported : R.totalHeat ≤ ((measurements a).measurer 0).deltaQ nullVec4) :
    (leastChannels 3 mK : ℝ) ≤ R.erasedBits ∧
    price center * (R.erasedBits - leastChannels 3 mK) + (R.writeHeat + ∑ i, resetLoss R i) ≤
      (a ^ 2 - minimumScale ^ 2) * center.deltaQ nullVec4 := by
  rw [← coarseEntropyIncreaseBits_eq_mutualInfoBits] at erase
  refine ⟨(Nat.cast_le.mpr (least_le rec)).trans (discard.trans erase),?_⟩
  have cost : price ((measurements a).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  have heat : ((measurements a).measurer 0).deltaQ nullVec4 =
      signal (concentrated a) := local_signal a
  rw [heat,center_signal] at exported
  have costEq : ((measurements a).measurer 0).bath.kT * Real.log 2 = price center := cost
  rw [stage_sum,costEq,sub_mul,
    ← (cost_formula minimumScale).mp exact_cost]
  linarith only [exported]

#print axioms stage_sum
#print axioms stage_bounds
#print axioms rigid_cut
#print axioms minimum_forces
#print axioms excess_bound

end Stages

end SpineCutBudget.SharedHorizon.Density.Single
end
