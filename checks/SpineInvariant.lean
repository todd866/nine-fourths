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

section Counts

open Unification.RecordPrice Unification.Landauer

theorem bit_law (p : ProbDist Bool) :
    shannonEntropy p = Real.binEntropy (p.prob true) := by
  have eq := p.sum_eq_one
  rw [Fintype.sum_bool] at eq
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,shannonEntropy,Fintype.sum_bool,
    show 1 - p.prob true = p.prob false by linarith]

theorem bit_max (p : ProbDist Bool) : shannonEntropy p = Real.log 2 ↔ p = ProbDist.uniformBit := by
  constructor
  · rw [bit_law,Real.binEntropy_eq_log_two]
    intro h
    have eq := p.sum_eq_one
    rw [Fintype.sum_bool] at eq
    apply ProbDist.ext
    intro b
    cases b <;> norm_num [ProbDist.uniformBit,ProbDist.uniform] <;> linarith
  · rintro rfl
    exact shannonEntropy_uniformBit

theorem law_exists {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ Real.log 2) :
    ∃ p : ProbDist Bool, shannonEntropy p = s := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    Real.binEntropy_continuous.continuousOn
    (show s ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy 2⁻¹) by simpa using And.intro lo hi)
  let p : ProbDist Bool := {
    prob := fun b => if b then x else 1 - x
    nonneg := by
      intro b
      cases b
      · simp only [Bool.false_eq_true,↓reduceIte]
        linarith [hx.2]
      · exact hx.1
    sum_eq_one := by rw [Fintype.sum_bool]; simp }
  exact ⟨p,(bit_law p).trans e⟩

theorem count_floor {Cell : Type} [DecidableEq Cell] [Fintype Cell] {bath : ThermalBath}
    (R : FiniteRegistrarRun Cell bath) {m : ℕ} (bits : R.erasedBits = m) :
    m ≤ SteadyRegistrar.resets R.ops ∧
    (SteadyRegistrar.resets R.ops = m ↔ R.UniformCellReset) := by
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [FiniteRegistrarRun.erasedBits,div_eq_iff pos.ne',R.erasedEntropy_eq_sum_initial] at bits
  have nn (i) : 0 ≤ Real.log 2 - shannonEntropy (R.resetProc i).initial := by
    rw [bit_law]
    exact sub_nonneg.mpr Real.binEntropy_le_log_two
  have total : (∑ i, (Real.log 2 - shannonEntropy (R.resetProc i).initial)) =
      (SteadyRegistrar.resets R.ops - (m : ℝ)) * Real.log 2 := by
    rw [Finset.sum_sub_distrib,bits,sub_mul]
    simp
  have bound := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
  rw [total] at bound
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_left bound pos)),?_⟩
  constructor
  · intro eq i
    have le := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
    rw [total,eq,sub_self,zero_mul] at le
    exact (bit_max _).mp (sub_eq_zero.mp (le_antisymm le (nn i))).symm
  · intro uniform
    unfold FiniteRegistrarRun.UniformCellReset at uniform
    simp_rw [uniform,shannonEntropy_uniformBit] at bits
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bits
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ pos.ne' bits)

def bitCycle (bath : ThermalBath) (p : ProbDist Bool) (n : ℕ) :
    FiniteRegistrarRun Unit bath where
  ops := SteadyRegistrar.cycle () n
  start := Finset.univ
  final := Finset.univ
  valid := SteadyRegistrar.run_cycle () Finset.univ (Finset.mem_univ ()) n
  writeDist _ := p
  writeBlank _ := false
  writeProc _ := idealBitCopy bath p false
  write_init _ := rfl
  write_final _ := rfl
  resetBlank _ := false
  resetProc _ := {
    initial := p
    final := ProbDist.pointMass false
    heat := bath.kT * shannonEntropy p
    second_law := second_law_of_heat_ge_entropy_drop _ _ (by
      rw [shannonEntropy_pointMass,sub_zero]) }
  reset_final _ := rfl

theorem distribute (bath : ThermalBath) {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    ∃ R : FiniteRegistrarRun Unit bath,
      SteadyRegistrar.resets R.ops = n ∧ R.IsSteadyCycle ∧
      R.erasedBits = m ∧ R.totalHeat = (bath.kT * Real.log 2) * m ∧
      (∀ i, 0 < shannonEntropy (R.resetProc i).initial) ∧
      (∀ i j, (R.resetProc i).initial = R.writeDist j) := by
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans_le hn)
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have lo : 0 < (m : ℝ) * Real.log 2 / n := by positivity
  have hi : (m : ℝ) * Real.log 2 / n ≤ Real.log 2 := by
    rw [div_le_iff₀ np,mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) pos.le
  obtain ⟨p,hp⟩ := law_exists lo.le hi
  refine ⟨bitCycle bath p n,SteadyRegistrar.resets_cycle () n,rfl,?_,?_,
    fun i => show 0 < shannonEntropy p from hp.symm ▸ lo,fun _ _ => rfl⟩
  · rw [FiniteRegistrarRun.erasedBits,FiniteRegistrarRun.erasedEntropy_eq_sum_initial]
    change (∑ _ : Fin (SteadyRegistrar.resets (SteadyRegistrar.cycle () n)), shannonEntropy p) /
      Real.log 2 = _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      SteadyRegistrar.resets_cycle,hp]
    field_simp
  · rw [FiniteRegistrarRun.totalHeat,FiniteRegistrarRun.writeHeat,FiniteRegistrarRun.resetHeat]
    change (∑ _ : Fin (SteadyRegistrar.writes (SteadyRegistrar.cycle () n)), (0:ℝ)) +
      (∑ _ : Fin (SteadyRegistrar.resets (SteadyRegistrar.cycle () n)), bath.kT * shannonEntropy p) = _
    simp only [Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,SteadyRegistrar.resets_cycle,hp]
    field_simp

def withRun (P : SpinePremises) (R : FiniteRegistrarRun Unit P.horMeasurer.bath)
    (erased : R.erasedBits = P.stepRun.erasedBits) (heat : R.totalHeat = P.stepRun.totalHeat) :
    SpinePremises :=
  { P with
    HorCell := Unit
    instDecEqHorCell := inferInstance
    instFintypeHorCell := inferInstance
    stepRun := R
    hErase := P.hErase.trans_eq erased.symm
    hExport := heat.le.trans P.hExport }

/-- The same field, null generator, flow recorder and reversible interaction
admit a steady run of n positive-entropy resets at unchanged cost. -/
def AdmitsCount (P : SpinePremises) (n : ℕ) : Prop :=
    ∃ Q : SpinePremises, HEq Q.measurerField P.measurerField ∧ HEq Q.horMeasurer P.horMeasurer ∧
      HEq Q.horNull P.horNull ∧ HEq Q.flowRec P.flowRec ∧ HEq Q.marginalStep P.marginalStep ∧
      Q.flowChannels = P.flowChannels ∧
      Q.stepRun.totalHeat = P.stepRun.totalHeat ∧ Q.stepRun.erasedBits = P.stepRun.erasedBits ∧
      SteadyRegistrar.resets Q.stepRun.ops = n ∧ Q.stepRun.IsSteadyCycle ∧
      (∀ i, 0 < shannonEntropy (Q.stepRun.resetProc i).initial) ∧
      (∀ i j, (Q.stepRun.resetProc i).initial = Q.stepRun.writeDist j) ∧
      (Q.stepRun.UniformCellReset ↔ n = P.flowChannels)

theorem replace_run (P : SpinePremises) (bits : P.stepRun.erasedBits = P.flowChannels)
    (heat : P.stepRun.totalHeat = price P.horMeasurer * P.flowChannels)
    {n : ℕ} (pos : 0 < P.flowChannels) (hn : P.flowChannels ≤ n) :
    AdmitsCount P n := by
  obtain ⟨R,size,steady,e,c,positive,matchLaw⟩ := distribute P.horMeasurer.bath pos hn
  have E := e.trans bits.symm
  have C := c.trans heat.symm
  have iffCount := (count_floor R e).2
  rw [size] at iffCount
  exact ⟨withRun P R E C,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,rfl,C,E,size,steady,positive,matchLaw,iffCount.symm⟩

theorem count_range (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) (n : ℕ) :
    AdmitsCount (atMinimum ω U) n ↔ leastChannels 3 mK ≤ n := by
  let P := atMinimum ω U
  have bits : P.stepRun.erasedBits = P.flowChannels :=
    cycleRun_erasedBits ((measurements minimumScale).measurer 0).bath (leastChannels 3 mK)
  have heat : P.stepRun.totalHeat = price P.horMeasurer * P.flowChannels :=
    cycle_price ((measurements minimumScale).measurer 0) (leastChannels 3 mK)
  constructor
  · rintro ⟨Q,_,_,_,_,_,_,_,e,size,_⟩
    have le := (count_floor Q.stepRun (e.trans bits)).1
    rw [size] at le
    exact le
  · intro hn
    have pos : 0 < leastChannels 3 mK :=
      lt_of_lt_of_le (by decide : 0 < 8976) (recorder_floor (leastRecorder 3 mK))
    exact replace_run P bits heat pos hn

#print axioms bit_law
#print axioms bit_max
#print axioms law_exists
#print axioms count_floor
#print axioms bitCycle
#print axioms distribute
#print axioms withRun
#print axioms replace_run
#print axioms count_range

end Counts

section Transcript

open Unification.RecordPrice Unification.Landauer Unification.RegistrationCore
open Unification.FeedbackBound

variable {n m : ℕ}

theorem bit_support (p : ProbDist Bool) (h : 0 < shannonEntropy p) (b : Bool) :
    0 < p.prob b := by
  rw [bit_law] at h
  have eq := p.sum_eq_one
  rw [Fintype.sum_bool] at eq
  apply lt_of_le_of_ne (p.nonneg b)
  intro zero
  cases b
  · rw [show p.prob true = 1 by linarith,Real.binEntropy_one] at h
    exact h.false
  · rw [← zero,Real.binEntropy_zero] at h
    exact h.false

/-- At equality in the entropy bound the reset transcript must have
independent coordinates. Independence is a conclusion here. -/
theorem product_forced (J : ProbDist (Fin n → Bool)) (law : Fin n → ProbDist Bool)
    (marg : ∀ i, pushDist (fun w => w i) J = law i)
    (active : ∀ i, 0 < shannonEntropy (law i))
    (tight : shannonEntropy J = ∑ i, shannonEntropy (law i)) :
    J = ProbDist.pi law := by
  have pos (i) (b) := bit_support (law i) (active i) b
  have full (w) : 0 < (ProbDist.pi law).prob w := Finset.prod_pos (s := Finset.univ) fun i _ => pos i (w i)
  apply (klDiv_eq_zero_iff (fun w h => absurd h (full w).ne')).mp
  have cross (i : Fin n) :
      ∑ w, J.prob w * Real.log ((law i).prob (w i)) = -shannonEntropy (law i) := by
    rw [← sum_pushDist_mul (fun w : Fin n → Bool => w i) J (fun b => Real.log ((law i).prob b)),
      marg,shannonEntropy_eq_neg_sum,neg_neg]
  have term (w) : J.prob w * Real.log (J.prob w / (ProbDist.pi law).prob w) =
      J.prob w * Real.log (J.prob w) - ∑ i, J.prob w * Real.log ((law i).prob (w i)) := by
    by_cases h : J.prob w = 0
    · simp [h]
    rw [Real.log_div h (full w).ne',mul_sub,← Finset.mul_sum]
    congr 2
    unfold ProbDist.pi
    rw [Real.log_prod (fun i _ => (pos i (w i)).ne')]
  unfold klDiv
  simp_rw [term]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin n))]
  simp_rw [cross]
  rw [Finset.sum_neg_distrib,← tight,shannonEntropy_eq_neg_sum,neg_neg,sub_self]


def interactionOutput (m : ℕ) : ProbDist (Fin (2 ^ m)) :=
  sndMarginal (((ProbDist.uniform : ProbDist (Fin (2 ^ m))).prod
    (ProbDist.pointMass 0)).mapEquiv (shear _))

theorem lossless (code : Fin (2 ^ m) → (Fin n → Bool)) (inj : Function.Injective code)
    (law : Fin n → ProbDist Bool)
    (marg : ∀ i, pushDist (fun w => w i) (pushDist code (interactionOutput m)) = law i)
    (active : ∀ i, 0 < shannonEntropy (law i))
    (budget : ∑ i, shannonEntropy (law i) = m * Real.log 2) :
    Function.Bijective code ∧ n = m := by
  have tight : shannonEntropy (pushDist code (interactionOutput m)) =
      ∑ i, shannonEntropy (law i) := by
    rw [budget,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,interactionOutput,
      shear_copy,sndMarginal_copyDist,shannonEntropy_uniform_fin,Nat.cast_pow,
      Nat.cast_ofNat,Real.log_pow]
  have eq := product_forced _ law marg active tight
  have onto : Function.Surjective code := by
    intro w
    by_contra miss
    have zero : (pushDist code (interactionOutput m)).prob w = 0 := by
      rw [pushDist_prob]
      apply Finset.sum_eq_zero
      intro x hx
      exact False.elim (miss ⟨x,(Finset.mem_filter.mp hx).2⟩)
    rw [eq] at zero
    exact (Finset.prod_pos (s := Finset.univ)
      (fun i _ => bit_support (law i) (active i) (w i))).ne' zero
  have sizes := Fintype.card_congr (Equiv.ofBijective code ⟨inj,onto⟩)
  simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool] at sizes
  exact ⟨⟨inj,onto⟩, (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective sizes.symm⟩

theorem uniform_coordinate (e : Fin (2 ^ m) ≃ (Fin n → Bool)) (i : Fin n) :
    pushDist (fun w => w i) (pushDist e (interactionOutput m)) = ProbDist.uniformBit := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun w j => !(w j),fun w j => !(w j),by intro w; ext; simp,by intro w; ext; simp⟩
  let perm := (e.trans flip).trans e.symm
  let p := pushDist (fun w => w i) (pushDist e (interactionOutput m))
  have same : p.prob true = p.prob false := by
    unfold p
    rw [pushDist_pushDist,interactionOutput,shear_copy,sndMarginal_copyDist,
      pushDist_prob,pushDist_prob,Finset.sum_filter,Finset.sum_filter]
    refine Fintype.sum_equiv perm _ _ ?_
    intro x
    simp [perm,flip,ProbDist.uniform]
  have total := p.sum_eq_one
  rw [Fintype.sum_bool] at total
  change p = _
  apply ProbDist.ext
  intro b
  cases b <;> norm_num [ProbDist.uniformBit,ProbDist.uniform] <;> linarith

variable {Cell : Type} [DecidableEq Cell] [Fintype Cell] {bath : ThermalBath}

def Encodes (R : FiniteRegistrarRun Cell bath) (m : ℕ) : Prop :=
  ∃ code : Fin (2 ^ m) → (Fin (SteadyRegistrar.resets R.ops) → Bool),
    Function.Injective code ∧ ∀ i,
      pushDist (fun w => w i) (pushDist code (interactionOutput m)) = (R.resetProc i).initial

theorem encoded_count (R : FiniteRegistrarRun Cell bath) (bits : R.erasedBits = m)
    (active : ∀ i, 0 < shannonEntropy (R.resetProc i).initial) :
    Encodes R m ↔ SteadyRegistrar.resets R.ops = m := by
  constructor
  · rintro ⟨code,inj,marg⟩
    rw [FiniteRegistrarRun.erasedBits,div_eq_iff (Real.log_pos one_lt_two).ne',
      R.erasedEntropy_eq_sum_initial] at bits
    exact (lossless code inj (fun i => (R.resetProc i).initial) marg active bits).2
  · intro size
    let e : Fin (2 ^ m) ≃ (Fin (SteadyRegistrar.resets R.ops) → Bool) :=
      Fintype.equivOfCardEq (by simp [size])
    exact ⟨e,e.injective,fun i => (uniform_coordinate e i).trans
      (((count_floor R bits).2.mp size) i).symm⟩

/-- The actual copy output admits a lossless transcript at the threshold.
This is a distributional encoding contract. It does not impose a
microscopic transport mechanism between the interaction and each cell. -/
theorem minimum_encodes (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :
    let P := atMinimum ω U
    Encodes P.stepRun P.flowChannels ∧
    (∀ i, 0 < shannonEntropy (P.stepRun.resetProc i).initial) := by
  let R := cycleRun ((measurements minimumScale).measurer 0).bath (leastChannels 3 mK)
  have active : ∀ i, 0 < shannonEntropy (R.resetProc i).initial := by
    intro i
    change 0 < shannonEntropy ProbDist.uniformBit
    rw [shannonEntropy_uniformBit]
    exact Real.log_pos one_lt_two
  have bits : R.erasedBits = leastChannels 3 mK := cycleRun_erasedBits _ _
  exact ⟨(encoded_count R bits active).mpr (SteadyRegistrar.resets_cycle () _),active⟩

theorem threshold_transcript (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (R : FiniteRegistrarRun Cell (atMinimum ω U).horMeasurer.bath)
    (same : R.erasedBits = (atMinimum ω U).stepRun.erasedBits)
    (active : ∀ i, 0 < shannonEntropy (R.resetProc i).initial) :
    Encodes R (leastChannels 3 mK) ↔ SteadyRegistrar.resets R.ops = leastChannels 3 mK :=
  encoded_count R (same.trans
    (cycleRun_erasedBits ((measurements minimumScale).measurer 0).bath (leastChannels 3 mK))) active

#print axioms bit_support
#print axioms product_forced
#print axioms lossless
#print axioms uniform_coordinate
#print axioms encoded_count
#print axioms minimum_encodes
#print axioms threshold_transcript

end Transcript

end SpineCutBudget.SharedHorizon.Density.Single
end
