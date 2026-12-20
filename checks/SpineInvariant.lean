import SpineCutBudget
import Unification.RegistrationClock
import Unification.RegistrationHeat.RecordRecovery

/-!
# Compact spine at the curvature threshold

Build the three local imports as in SpineCutBudget.lean. With the same
temporary directory on LEAN_PATH, finish from lean/mathlib with

```sh
lake build Unification.RegistrationHeat.RecordRecovery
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
namespace SpineCutBudget.SharedHorizon

/-- The terminal controller state recovers the entire supported
sequence of prior counters and commands precisely until two distinct
requests of positive probability have both completed. -/
theorem controller_decodes {N : ℕ} (p n : ℕ) (law : Landauer.ProbDist (Fin (N+1))) :
    RegistrationCore.RecordRecovery.Decodes (ledger p law) 0 n ↔
      Set.Subsingleton {r : Fin (N+1) | 0 < law.prob r ∧ r.val ≤ limitCount p n} := by
  rw [← free_iff p law n,ledger_heat,mul_eq_zero,or_iff_right center.bath.kT_pos.ne',
    RegistrationCore.RecordRecovery.decodes_iff_unique,
    RegistrationCore.RecordRecovery.unique_iff _ _ _ (Nat.zero_le n),
    RegistrationCore.HorizonRecord.mergeFree_iff]

#print axioms controller_decodes

section Unsaturated

open RegistrationCore RegistrationCore.RecordRecovery RegistrationCore.HorizonPencil Matrix

/-- In the existing one-point field witness any stored fraction below
one admits Einstein balance with minimum positive heat and no terminal decoder
on every null pencil. -/
theorem balanced_loss {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, LostRegistrars (F.horizon x) Unit)
      (C : ∀ x, CrossSection (F.horizon x)) (cut : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (cut x).MergingLaw fun _ => θ) ∧
      (∃ Λ : ℝ, ∀ x : Unit,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ∧
      ∀ x k, IsNull k →
        let P := (cut x).pencil k
        PencilBudget P ∧ ¬ Decodes P.hist P.p P.q ∧ 0 < P.hist.heat P.p P.q ∧
          P.hist.heat P.p P.q = P.bath.kT * ((1 - θ) * (Real.log 2 * (L x).bits k)) := by
  obtain ⟨F,L,C,cut,σ,pos,density,rev,start,frac,_,gap,field⟩ :=
    merging_unsaturated_inhabited hd h0 h1
  refine ⟨F,L,C,fun x => efficientCut (cut x),σ,pos,density,rev,frac,field,?_⟩
  intro x k hk P
  have budget := (einstein_iff_minimum hd F L C pos density rev cut).mp field x k hk
  have none : ¬ Decodes P.hist P.p P.q := by
    intro dec
    have eq := (pencil_decodes P budget).mp dec
    have z := (P.hist.saturated_iff P.p).mp (start x k hk)
    exact (gap x k hk).2.ne' (eq.trans z)
  refine ⟨budget,none,heat_of_ambiguity P.hist P.p P.q P.hpq none,?_⟩
  have actual := (einstein_iff_heat hd F L C pos density rev cut).mp field x k hk
  let A := (cut x).pencil k
  have z := (A.hist.saturated_iff A.p).mp (start x k hk)
  change (efficientCut (cut x)).heat k = A.bath.kT * (A.hist.deficit A.q - A.hist.deficit A.p) at actual
  rw [z,sub_zero,show A.hist.deficit A.q = _ from (gap x k hk).1] at actual
  exact actual

#print axioms balanced_loss

end Unsaturated

end SpineCutBudget.SharedHorizon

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

namespace Route
open scoped Fin.CommRing

open Unification.Landauer Unification.RegistrationCore
variable {m : ℕ} [NeZero m]

/-- Cyclic address, occupied cell and a finite destination for prior bits. -/
abbrev State (m : ℕ) := Fin m × Bool × (Fin m → Bool)

def store (s : State m) : State m :=
  (s.1, s.2.2 s.1, Function.update s.2.2 s.1 s.2.1)

omit [NeZero m] in
theorem store_twice (s : State m) : store (store s) = s := by
  simp [store]

/-- The same permutation at every step. First exchange the cell with
the addressed slot, then advance and copy by controlled XOR. -/
def step (w : Fin m → Bool) : Equiv.Perm (State m) :=
  let exchange : Equiv.Perm (State m) := ⟨store,store,store_twice,store_twice⟩
  let next : Equiv.Perm (State m) :=
    ⟨fun s => (s.1 + 1, s.2.1 ^^ w (s.1 + 1), s.2.2),
     fun s => (s.1 - 1, s.2.1 ^^ w s.1, s.2.2),
     fun s => by simp, fun s => by simp⟩
  exchange.trans next

def start (w : Fin m → Bool) : State m := (0,w 0,fun _ => false)

def run (w : Fin m → Bool) (t : ℕ) := (step w)^[t] (start w)

theorem trace_run (w : Fin m → Bool) (t : ℕ) (ht : t ≤ m) :
    run w t = ((t : Fin m),w (t : Fin m),fun i => if i.val < t then w i else false) := by
  induction t with
  | zero => simp [run,start]
  | succ t ih =>
    have val : (t : Fin m).val = t := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : t < m)]
    rw [show run w (t+1) = step w (run w t) by unfold run; rw [Function.iterate_succ_apply'],
      ih (by omega)]
    simp [step,store,val]
    funext i
    by_cases h : i = (t : Fin m)
    · subst i
      simp [val]
    · have ne : i.val ≠ t := fun eq => h (Fin.ext (eq.trans val.symm))
      rw [Function.update_of_ne h]
      simp only [le_iff_lt_or_eq,ne,or_false]

theorem finish (w : Fin m → Bool) : run w m = (0,w 0,w) := by
  rw [trace_run w m le_rfl]
  simp

theorem before_write (w : Fin m → Bool) (i : Fin m) :
    (run w i.val).2.1 = w i ∧ (store (run w i.val)).2.1 = false ∧
    (run w (i.val+1)).2.1 = w (i+1) := by
  rw [trace_run w _ i.isLt.le,trace_run w _ i.isLt]
  simp [store]


variable (e : Fin (2 ^ m) ≃ (Fin m → Bool))

def routed (x : Fin (2 ^ m)) (t : ℕ) := run (e ((shear _ (x,0)).2)) t

theorem sample (x : Fin (2 ^ m)) (i : Fin m) :
    (routed e x i.val).2.1 = e x i ∧ (store (routed e x i.val)).2.1 = false ∧
    (routed e x (i.val+1)).2.1 = e x (i+1) := by
  simp only [routed,shear,Equiv.coe_fn_mk,add_zero]
  exact before_write _ _

omit [NeZero m] in
theorem input_law (i : Fin m) :
    pushDist (fun x => e x i) ProbDist.uniform = ProbDist.uniformBit := by
  have h := uniform_coordinate e i
  rw [pushDist_pushDist,interactionOutput,shear_copy,sndMarginal_copyDist] at h
  exact h

omit [NeZero m] in
theorem copy_law (i : Fin m) :
    pushDist (fun x => (e x i,e x i)) ProbDist.uniform = ProbDist.copyDist ProbDist.uniformBit := by
  have h := congrArg (pushDist (fun b : Bool => (b,b))) (input_law e i)
  rw [pushDist_pushDist] at h
  refine h.trans ?_
  ext ⟨b,c⟩
  cases b <;> cases c <;> simp [pushDist_prob,Finset.sum_filter,ProbDist.copyDist]

omit [NeZero m] in
theorem blank_law (i : Fin m) :
    pushDist (fun x => (e x i,false)) ProbDist.uniform =
      ProbDist.uniformBit.prod (ProbDist.pointMass false) := by
  have h := congrArg (pushDist (fun b : Bool => (b,false))) (input_law e i)
  rw [pushDist_pushDist] at h
  refine h.trans ?_
  ext ⟨b,c⟩
  cases b <;> cases c <;> simp [pushDist_prob,Finset.sum_filter,ProbDist.prod,
    ProbDist.pointMass]

def Matches {bath : ThermalBath} (R : RecordPrice.FiniteRegistrarRun Unit bath) : Prop :=
  R.ops = SteadyRegistrar.cycle () m ∧
  ∃ (r : Fin m ≃ Fin (SteadyRegistrar.resets R.ops))
    (j : Fin m ≃ Fin (SteadyRegistrar.writes R.ops)), ∀ i : Fin m,
    (r i).val = i.val ∧ (j i).val = i.val ∧
    pushDist (fun x => (routed e x i.val).2.1) ProbDist.uniform = (R.resetProc (r i)).initial ∧
    pushDist (fun x => (store (routed e x i.val)).2.1) ProbDist.uniform =
      (R.resetProc (r i)).final ∧
    pushDist (fun x => (e x (i+1),(store (routed e x i.val)).2.1)) ProbDist.uniform =
      (R.writeProc (j i)).initial ∧
    pushDist (fun x => (e x (i+1),(routed e x (i.val+1)).2.1)) ProbDist.uniform =
      (R.writeProc (j i)).final

theorem matches_cycle (bath : ThermalBath) : Matches e (cycleRun bath m) := by
  refine ⟨rfl,finCongr (SteadyRegistrar.resets_cycle () m).symm,
    finCongr (SteadyRegistrar.writes_cycle () m).symm,fun i => ⟨rfl,rfl,?_,?_,?_,?_⟩⟩
  · simp_rw [(fun x => (sample e x i).1)]
    exact input_law e i
  · simp_rw [(fun x => (sample e x i).2.1)]
    change pushDist (fun _ : Fin (2^m) => false) ProbDist.uniform = ProbDist.pointMass false
    ext b
    cases b <;> simp [pushDist_prob,ProbDist.pointMass,ProbDist.sum_eq_one]
  · simp_rw [(fun x => (sample e x i).2.1)]
    exact blank_law e (i+1)
  · simp_rw [(fun x => (sample e x i).2.2)]
    exact copy_law e (i+1)

theorem recover (x : Fin (2 ^ m)) :
    routed e x m = (0,e x 0,e x) ∧ e.symm (routed e x m).2.2 = x := by
  simp [routed,shear,finish]

/-- The output register is retained as a control. The permutation
is defined even on nonblank history buffers. -/
def update : Equiv.Perm (Fin (2 ^ m) × State m) where
  toFun z := (z.1,step (e z.1) z.2)
  invFun z := (z.1,(step (e z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem trajectory (x : Fin (2 ^ m)) (t : ℕ) :
    let y := (shear _ (x,0)).2
    (update e)^[t] (y,start (e y)) = (y,routed e x t) := by
  intro y
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold routed run
    rw [Function.iterate_succ_apply']
    rfl

local instance : NeZero (leastChannels 3 mK) :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 8976) (recorder_floor (leastRecorder 3 mK))).ne'⟩

/-- At the threshold every binary labeling gives the required stage
laws. The slot buffer starts blank and finishes with the full word.
Heat here is the registrar's endpoint accounting. -/
theorem threshold_route (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool)) :
    let P := atMinimum ω U
    Matches bits P.stepRun ∧
    P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull ∧
    ∀ x : Fin (2 ^ leastChannels 3 mK),
      let y : Fin (2 ^ leastChannels 3 mK) := (P.marginalStep (x,(0 : Fin (2 ^ leastChannels 3 mK)))).2
      (update bits)^[leastChannels 3 mK] (y,start (bits y)) = (x,0,bits x 0,bits x) := by
  intro P
  refine ⟨matches_cycle bits ((measurements minimumScale).measurer 0).bath,exact_cost,?_⟩
  intro x
  change (update bits)^[leastChannels 3 mK] ((shear _ (x,0)).2,
    start (bits (shear _ (x,0)).2)) = _
  rw [trajectory,(recover bits x).1]
  simp [shear]

#print axioms store_twice
#print axioms step
#print axioms trace_run
#print axioms finish
#print axioms before_write
#print axioms sample
#print axioms matches_cycle
#print axioms recover
#print axioms update
#print axioms trajectory
#print axioms threshold_route

section Restoration

def blank (m : ℕ) [NeZero m] : State m := (0,false,fun _ => false)

/-- Loading the first bit into the blank cell is an involution when
the source word remains available. -/
def loadBit : Equiv.Perm (Fin (2 ^ m) × State m) where
  toFun z := (z.1,z.2.1,z.2.2.1 ^^ e z.1 0,z.2.2.2)
  invFun z := (z.1,z.2.1,z.2.2.1 ^^ e z.1 0,z.2.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem prepare (x : Fin (2 ^ m)) :
    loadBit e (x,blank m) = (x,start (e x)) := by simp [loadBit,blank,start]

theorem complete_route (x : Fin (2 ^ m)) :
    (update e)^[m] (loadBit e (x,blank m)) = (x,routed e x m) := by
  rw [prepare]
  simpa [shear] using trajectory e x m

variable {C : Type} (read : Fin (2 ^ m) → C)

/-- A retained reading controls a permutation of the whole buffer.
The address, cell and all history slots must return to their blank state. -/
def Reusable : Prop :=
  ∃ undo : C → Equiv.Perm (State m), ∀ x, undo (read x) (routed e x m) = blank m

theorem reuse_iff : Reusable e read ↔ Function.Injective read := by
  constructor
  · rintro ⟨undo,ok⟩ x y eq
    have left := ok x
    rw [eq] at left
    have same := (undo (read y)).injective (left.trans (ok y).symm)
    exact (recover e x).2.symm.trans ((congrArg (fun s : State m => e.symm s.2.2) same).trans
      (recover e y).2)
  · intro inj
    classical
    refine ⟨fun c => Equiv.swap (routed e (Function.invFun read c) m) (blank m),fun x => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun inj x,Equiv.swap_apply_left]

variable [Fintype C] [DecidableEq C]

def loadedLaw := pushDist (fun x => (read x,routed e x m)) ProbDist.uniform

def restoredLaw := (pushDist read ProbDist.uniform).prod (ProbDist.pointMass (blank m))

theorem loaded_entropy : shannonEntropy (loadedLaw e read) = m * Real.log 2 := by
  have inj : Function.Injective (fun x => (read x,routed e x m)) := by
    intro x y h
    have same : routed e x m = routed e y m := congrArg Prod.snd h
    exact (recover e x).2.symm.trans ((congrArg (fun s : State m => e.symm s.2.2) same).trans
      (recover e y).2)
  rw [loadedLaw,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,shannonEntropy_uniform_fin,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

def CanRestore (bath : ThermalBath) (Q : ℝ) :=
  ∃ proc : ThermodynamicProcess (Ω := C × State m) bath,
    proc.initial = loadedLaw e read ∧ proc.final = restoredLaw read ∧ proc.heat ≤ Q

theorem restore_iff (bath : ThermalBath) (Q : ℝ) :
    CanRestore e read bath Q ↔
      bath.kT * (m * Real.log 2 - shannonEntropy (pushDist read ProbDist.uniform)) ≤ Q := by
  rw [← loaded_entropy e read,← show shannonEntropy (restoredLaw read) =
      shannonEntropy (pushDist read ProbDist.uniform) by rw [restoredLaw,shannonEntropy_prod,shannonEntropy_pointMass,add_zero]]
  constructor
  · rintro ⟨proc,h,k,paid⟩
    rw [← h,← k]
    exact (heat_ge_of_second_law proc).trans paid
  · intro h
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ le_rfl⟩,rfl,rfl,h⟩


theorem free_iff (bath : ThermalBath) :
    CanRestore e read bath 0 ↔ Reusable e read := by
  have H : shannonEntropy (ProbDist.uniform : ProbDist (Fin (2 ^ m))) = m * Real.log 2 := by
    rw [shannonEntropy_uniform_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [restore_iff,reuse_iff,← H,← le_div_iff₀' bath.kT_pos,zero_div,sub_nonpos]
  constructor
  · intro h
    have eq := le_antisymm (shannonEntropy_push_le read ProbDist.uniform) h
    have inj := (shannonEntropy_push_eq_iff_injOn _ _).mp eq
    have pos (x : Fin (2^m)) : 0 < ProbDist.uniform.prob x := by
      simp only [ProbDist.uniform,Fintype.card_fin]
      positivity
    exact fun x y hxy => inj (pos x) (pos y) hxy
  · intro inj
    exact ((shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn).ge

theorem isolated (bath : ThermalBath) (Q : ℝ) :
    CanRestore e (fun _ => ()) bath Q ↔ bath.kT * (m * Real.log 2) ≤ Q := by
  rw [restore_iff]
  have eq : pushDist (fun _ : Fin (2 ^ m) => ()) ProbDist.uniform = ProbDist.pointMass () := by
    ext x
    simp [pushDist_prob,ProbDist.pointMass,ProbDist.sum_eq_one]
  rw [eq,shannonEntropy_pointMass,sub_zero]

theorem preparation_heat (bath : ThermalBath) :
    let before := (ProbDist.uniform : ProbDist (Fin (2 ^ m))).prod (ProbDist.pointMass (blank m))
    ∃ proc : ThermodynamicProcess (Ω := Fin (2 ^ m) × State m) bath,
      proc.initial = before ∧ proc.final = before.mapEquiv (loadBit e) ∧ proc.heat = 0 := by
  intro before
  refine ⟨⟨before,before.mapEquiv (loadBit e),0,second_law_of_heat_ge_entropy_drop _ _ ?_⟩,rfl,rfl,rfl⟩
  rw [shannonEntropy_mapEquiv,sub_self,mul_zero]

/-- Conditional on charging the registrar and the buffer restoration as
two separate processes. The routing permutation alone does not impose
this additive accounting. -/
theorem separate_charge (bath : ThermalBath) (Q : ℝ) :
    CanRestore e read bath (Q - bath.kT * (m * Real.log 2)) ↔
      bath.kT * (2 * (m * Real.log 2) - shannonEntropy (pushDist read ProbDist.uniform)) ≤ Q := by
  rw [restore_iff,le_sub_iff_add_le]
  ring_nf

/-- After paying the full registrar heat, the minimum horizon leaves
room for a separate cleanup exactly when the output is recoverable. -/
theorem threshold_cleanup (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    (seen : Fin (2 ^ leastChannels 3 mK) → C) :
    let P := atMinimum ω U
    CanRestore bits seen P.horMeasurer.bath
      (P.horMeasurer.deltaQ P.horNull - P.stepRun.totalHeat) ↔ Function.Injective seen := by
  intro P
  have paid : P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull := exact_cost
  rw [paid,sub_self,free_iff,reuse_iff]

#print axioms prepare
#print axioms complete_route
#print axioms reuse_iff
#print axioms loaded_entropy
#print axioms restore_iff
#print axioms free_iff
#print axioms isolated
#print axioms preparation_heat
#print axioms separate_charge
#print axioms threshold_cleanup

end Restoration

section Inclusive

/-- The state of the complete route includes the controlling register.
The auxiliary cell and all history slots initially have definite values. -/
def jointStart (m : ℕ) [NeZero m] : ProbDist (Fin (2 ^ m) × State m) :=
  pushDist (fun x => (x,blank m)) ProbDist.uniform

def jointEnd := pushDist (fun x => (x,routed e x m)) ProbDist.uniform

theorem joint_entropy :
    shannonEntropy (jointStart m) = shannonEntropy (jointEnd e) := by
  have inj (f : Fin (2 ^ m) → State m) : Function.Injective (fun x => (x,f x)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [jointStart,jointEnd,(shannonEntropy_push_eq_iff_injOn _ _).mpr (inj _).injOn,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr (inj _).injOn]

theorem joint_route :
    pushDist (fun z => (update e)^[m] (loadBit e z)) (jointStart m) = jointEnd e := by
  rw [jointStart,pushDist_pushDist,jointEnd]
  exact congrArg (fun f => pushDist f ProbDist.uniform) (funext (complete_route e))

variable {C : Type} [Fintype C] [DecidableEq C] (read : Fin (2 ^ m) → C)

theorem access :
    pushDist (fun z => (read z.1,z.2)) (jointEnd e) = loadedLaw e read := by
  rw [jointEnd,pushDist_pushDist]
  rfl

/-- Price the full reversible route and then change the accessible
system to the retained reading and buffer. The change of access is
assumed. Neither obtaining nor discarding access is a charged stage. -/
def WholeThenRestore (bath : ThermalBath) (Q : ℝ) : Prop :=
  ∃ proc : ThermodynamicProcess (Ω := Fin (2 ^ m) × State m) bath,
    proc.initial = jointStart m ∧
    proc.final = pushDist (fun z => (update e)^[m] (loadBit e z)) proc.initial ∧
    (∃ clean : ThermodynamicProcess (Ω := C × State m) bath,
      clean.initial = pushDist (fun z => (read z.1,z.2)) proc.final ∧
      clean.final = restoredLaw read ∧ proc.heat + clean.heat ≤ Q)

theorem whole_iff (bath : ThermalBath) (Q : ℝ) :
    WholeThenRestore e read bath Q ↔ CanRestore e read bath Q := by
  constructor
  · rintro ⟨proc,h,k,clean,b,c,le⟩
    rw [h,joint_route] at k
    rw [k,access] at b
    have low := heat_ge_of_second_law proc
    rw [h,k,joint_entropy e,sub_self,mul_zero] at low
    exact ⟨clean,b,c,by linarith⟩
  · rintro ⟨clean,b,c,le⟩
    have ok : bath.kT * (shannonEntropy (jointStart m) - shannonEntropy (jointEnd e)) ≤ 0 := by
      rw [joint_entropy e,sub_self,mul_zero]
    refine ⟨⟨jointStart m,jointEnd e,0,second_law_of_heat_ge_entropy_drop _ _ ok⟩,
      rfl,(joint_route e).symm,clean,?_,c,?_⟩
    · exact b.trans (access e read).symm
    · exact (zero_add _).le.trans le


theorem allocation (bath : ThermalBath) (Q : ℝ) :
    WholeThenRestore e read bath Q ↔
      (cycleRun bath m).totalHeat ≤ Q + bath.kT * shannonEntropy (pushDist read ProbDist.uniform) := by
  have heat : (cycleRun bath m).totalHeat = bath.kT * (m * Real.log 2) := by
    refine (RecordPrice.ofSteadyRegistrar_spec (cycleRegistrar bath m)).1.trans ?_
    change (∑ _ : Fin (SteadyRegistrar.resets (SteadyRegistrar.cycle () m)),
      bath.kT * Real.log 2) = _
    simp [SteadyRegistrar.resets_cycle]
    ring
  rw [whole_iff,restore_iff,heat,mul_sub,sub_le_iff_le_add]

theorem isolated_comparison (bath : ThermalBath) :
    let cost := bath.kT * (m * Real.log 2)
    WholeThenRestore e (fun _ => ()) bath cost ∧
    ¬ CanRestore e (fun _ => ()) bath (cost - cost) := by
  intro cost
  rw [whole_iff,isolated,isolated,sub_self]
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact ⟨le_rfl,(mul_pos bath.kT_pos (mul_pos pos (Real.log_pos one_lt_two))).not_ge⟩

end Inclusive

/-- The receiving slot starts blank and ends with exactly the bit the
cell gave up. This is a samplewise statement before the next write. -/
theorem slot_transfer (x : Fin (2 ^ m)) (i : Fin m) :
    let s := routed e x i.val
    (s.2.1,s.2.2 i) = (e x i,false) ∧
    ((store s).2.1,(store s).2.2 i) = (false,e x i) := by
  intro s
  have before : s.1 = i := by
    unfold s routed
    rw [trace_run _ _ i.isLt.le]
    simp
  have bit : s.2.1 = e x i := (sample e x i).1
  have cleared : (store s).2.1 = false := (sample e x i).2.1
  change s.2.2 s.1 = false at cleared
  rw [before] at cleared
  simp [store,before,bit,cleared]

theorem horizon_allocation (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    {C : Type} [Fintype C] [DecidableEq C] (seen : Fin (2 ^ leastChannels 3 mK) → C)
    (Q : ℝ) :
    let P := atMinimum ω U
    WholeThenRestore bits seen P.horMeasurer.bath Q ↔
      P.horMeasurer.deltaQ P.horNull ≤
        Q + P.horMeasurer.bath.kT * shannonEntropy (pushDist seen ProbDist.uniform) := by
  intro P
  have paid : (cycleRun P.horMeasurer.bath (leastChannels 3 mK)).totalHeat =
      P.horMeasurer.deltaQ P.horNull := exact_cost
  rw [allocation,paid]

#print axioms joint_entropy
#print axioms joint_route
#print axioms access
#print axioms whole_iff
#print axioms allocation
#print axioms isolated_comparison
#print axioms slot_transfer
#print axioms horizon_allocation

section Reservoir
open Unification.WriteFluctuation
variable {L : ℕ}

abbrev Coupled (m L : ℕ) := (Fin m × Bool) × Recycling.State m 1 L

def attach (s : State m) (b : Recycling.Bath m L) : Coupled m L :=
  ((s.1,s.2.1),Recycling.start 1 s.2.2 b)

/-- The last cell duplicates slot zero. Undo the copy only when the
bath has room. No access to the controlling register is required. -/
def clearCell (s : Coupled m L) : Coupled m L :=
  ((s.1.1,s.1.2 ^^ (if s.2.2.2.1.val < L then s.2.1 0 else false)),s.2)

theorem clear_twice (s : Coupled m L) : clearCell (clearCell s) = s := by
  simp [clearCell]

def gate : Equiv.Perm (Coupled m L) :=
  (show Equiv.Perm (Coupled m L) from ⟨clearCell,clearCell,clear_twice,clear_twice⟩).trans
    ((Equiv.refl _).prodCongr (Recycling.recycle (p:=1) one_pos))

/-- The address, cell and history have degenerate energies. -/
theorem gate_energy (s : Coupled m L) :
    Recycling.energy (fun _ => price center * m) (gate s).2 =
    Recycling.energy (fun _ => price center * m) s.2 :=
  Recycling.conserve (p:=1) one_pos (fun _ => price center * m) (by simp) s.2

def visible (s : Coupled m L) : State m := (s.1.1,s.1.2,s.2.1)

theorem unload (x : Fin (2 ^ m)) (b : Recycling.Bath m L) (room : b.1.val < L) :
    let z := gate (attach (routed e x m) b)
    visible z = blank m ∧ z.2.2.1 = (fun _ => false) ∧
      Recycling.level z.2.2.2 = Recycling.level b + price center * m := by
  rw [(recover e x).1]
  obtain ⟨t,c,h⟩ := Recycling.succeeds (p:=1) one_pos (e x) b room
  exact ⟨Prod.ext rfl (Prod.ext (by simp [visible,gate,clearCell,attach,Recycling.start,room,blank]) t),c,h⟩

theorem full (s : State m) (b : Recycling.Bath m L) (h : b.1.val = L) :
    gate (attach s b) = attach s b := by
  exact Prod.ext (by simp [gate,clearCell,attach,Recycling.start,h]) (Recycling.top one_pos s.2.2 b h)

theorem failed_charge (x : Fin (2 ^ m)) (L : ℕ) :
    (∑ b : Recycling.Bath m L,
      if (gate (attach (routed e x m) b)).2.2.1 = (fun _ => false)
      then 0 else (gibbs center.bath Recycling.level).prob b) = 1 / (L+1 : ℕ) :=
  Recycling.failure_mass (p:=1) one_pos (routed e x m).2.2 L

/-- On success the final bath alone suffices to reconstruct the word,
since every other output of the gate is fixed. -/
def fromBath (b : Recycling.Bath m L) : Fin (2 ^ m) :=
  e.symm (gate.symm ((0,false),(fun _ => false,fun _ => false,b))).2.1

theorem read_bath (x : Fin (2 ^ m)) (b : Recycling.Bath m L) (room : b.1.val < L) :
    fromBath e (gate (attach (routed e x m) b)).2.2.2 = x := by
  let z := gate (attach (routed e x m) b)
  obtain ⟨v,c,_⟩ := unload e x b room
  have eq : ((0,false),(fun _ => false,fun _ => false,z.2.2.2)) = z := by
    exact Prod.ext (congrArg (fun s : State m => (s.1,s.2.1)) v.symm)
      (Prod.ext (congrArg (fun s : State m => s.2.2) v.symm) (Prod.ext c.symm rfl))
  unfold fromBath
  rw [eq]
  unfold z
  rw [Equiv.symm_apply_apply]
  exact (recover e x).2

theorem threshold_price (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :
    price center * leastChannels 3 mK =
      (atMinimum ω U).horMeasurer.deltaQ (atMinimum ω U).horNull := by
  have cost : price ((measurements minimumScale).measurer 0) = price center := by
    rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1) * Real.log 2) rfl rfl
  rw [← cost,← cycle_price]
  exact exact_cost

/-- Conditional on available capacity, the whole route returns to
blank and transfers the measured flux using one charged work bit. -/
theorem threshold_unload (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    (x : Fin (2 ^ leastChannels 3 mK)) (b : Recycling.Bath (leastChannels 3 mK) L)
    (room : b.1.val < L) :
    let y := (update bits)^[leastChannels 3 mK] (loadBit bits (x,blank _))
    let z := gate (attach y.2 b)
    visible z = blank _ ∧ z.2.2.1 = (fun _ => false) ∧ fromBath bits z.2.2.2 = x ∧
      Recycling.level z.2.2.2 = Recycling.level b +
        (atMinimum ω U).horMeasurer.deltaQ (atMinimum ω U).horNull := by
  rw [complete_route]
  obtain ⟨v,c,h⟩ := unload bits x b room
  refine ⟨v,c,read_bath bits x b room,h.trans (congrArg (Recycling.level b + ·) ?_)⟩
  exact threshold_price ω U

/-- Expected increase of bath energy for one attempt, including stalls. -/
def meanDeposit (F : Equiv.Perm (Coupled m L)) (s : State m) : ℝ :=
  ∑ b : Recycling.Bath m L, (gibbs center.bath Recycling.level).prob b *
    (Recycling.level (F (attach s b)).2.2.2 - Recycling.level b)

/-- A full bath cannot gain energy. Elsewhere the charged bit supplies
at most one word's price. The same gate attains both bounds pointwise. -/
theorem optimal_deposit (F : Equiv.Perm (Coupled m L))
    (conserves : ∀ s, Recycling.energy (fun _ => price center * m) (F s).2 =
      Recycling.energy (fun _ => price center * m) s.2)
    (x : Fin (2 ^ m)) :
    meanDeposit F (routed e x m) ≤ meanDeposit (L:=L) gate (routed e x m) := by
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
  apply sub_le_sub_right
  let z := F (attach (routed e x m) b)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b.1.isLt) with h | h
  · rw [(unload e x b h).2.2]
    have law := conserves (attach (routed e x m) b)
    change Recycling.energy _ z.2 = _ at law
    simp only [Recycling.energy,Fin.sum_univ_one,attach,Recycling.start,↓reduceIte] at law
    change Recycling.level z.2.2.2 ≤ _
    have nn : 0 ≤ if z.2.2.1 0 then price center * m else 0 :=
      ite_nonneg (mul_nonneg (price_pos center).le (Nat.cast_nonneg _)) le_rfl
    linarith only [law,nn]
  · rw [full _ b h]
    change Recycling.level z.2.2.2 ≤ Recycling.level b
    unfold Recycling.level
    rw [h]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ z.2.2.2.1.isLt))
      (mul_nonneg (price_pos center).le (Nat.cast_nonneg _))

theorem mean_gate (x : Fin (2 ^ m)) (L : ℕ) :
    meanDeposit (L:=L) gate (routed e x m) =
      (1 - 1 / (L+1 : ℕ)) * (price center * m) := by
  let q := gibbs center.bath (Recycling.level (w:=m) (L:=L))
  rw [← failed_charge e x L,← q.sum_eq_one,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b.1.isLt) with h | h
  · obtain ⟨_,c,d⟩ := unload e x b h
    rw [c,d,ite_eq_left rfl,sub_zero,add_sub_cancel_left]
  · have ne : (fun _ : Fin 1 => true) ≠ (fun _ => false) :=
      fun h => by simpa using congrFun h 0
    rw [full _ b h]
    simp [attach,Recycling.start,ne,q]


/-- Even the optimal mean deposit falls strictly short of the horizon
flux for every finite Gibbs bath in this family. -/
theorem finite_shortfall (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    (x : Fin (2 ^ leastChannels 3 mK)) (L : ℕ) :
    let Q := (atMinimum ω U).horMeasurer.deltaQ (atMinimum ω U).horNull
    Q - meanDeposit (L:=L) gate (routed bits x (leastChannels 3 mK)) =
      Q / (L+1 : ℕ) ∧ 0 < Q / (L+1 : ℕ) := by
  dsimp only
  rw [mean_gate,← threshold_price ω U]
  constructor
  · ring
  · exact div_pos (mul_pos (price_pos center) (Nat.cast_pos.mpr (NeZero.pos _)))
      (Nat.cast_pos.mpr (Nat.succ_pos _))

#print axioms optimal_deposit
#print axioms mean_gate
#print axioms finite_shortfall
#print axioms gate_energy
#print axioms unload
#print axioms full
#print axioms failed_charge
#print axioms read_bath
#print axioms threshold_unload

section Spectrum
variable {B : Type} [Fintype B] [Nonempty B]

/-- At one word's price a successful output bath state has exactly the
joint input weight of its predecessor under uniform independent words. -/
theorem shifted_mass (m : ℕ) (E : B → ℝ) (i j : B)
    (step : E j = E i + price center * m) :
    (gibbs center.bath E).prob j = (gibbs center.bath E).prob i / (2 : ℝ)^m := by
  change boltzmann _ E j / partition _ E = boltzmann _ E i / partition _ E / _
  have split : -E j / center.bath.kT =
      -E i / center.bath.kT - m * Real.log 2 := by
    rw [step,price]
    have := center.bath.kT_pos
    field_simp
    ring
  unfold boltzmann
  rw [split,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-- The gap in the probability bound counts unused outputs above the
bottom and failed inputs below the top, weighted by distance in levels. -/
theorem potential_gap [DecidableEq B] (m : ℕ) (E f : B → ℝ) (W : ℝ)
    (S : Finset (Fin (2^m) × B)) (g : Fin (2^m) × B → B)
    (inj : Set.InjOn g S)
    (step : ∀ x ∈ S, E (g x) = E x.2 + price center * m)
    (rise : ∀ x ∈ S, f (g x) = f x.2 + 1) :
    let q := gibbs center.bath E
    let p := fun x : Fin (2^m) × B => q.prob x.2 / (2 : ℝ)^m
    W - (∑ x ∈ S, p x) * (W+1) =
      (∑ b ∈ (S.image g)ᶜ, q.prob b * f b) + ∑ x ∈ Sᶜ, p x * (W - f x.2) := by
  intro q p
  have total : ∑ x, p x * (W - f x.2) = ∑ b, q.prob b * (W - f b) := by
    rw [Fintype.sum_prod_type]
    simp only [p,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (by positivity : (2 : ℝ)^m ≠ 0)
  have spent : (∑ x ∈ S, p x) * (W+1) =
      (∑ b ∈ S.image g, q.prob b * f b) + ∑ x ∈ S, p x * (W - f x.2) := by
    rw [Finset.sum_mul,Finset.sum_image inj,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have eq : q.prob (g x) = p x := shifted_mass m E _ _ (step x hx)
    rw [eq,rise x hx]
    ring
  have all : (∑ b, q.prob b * f b) + ∑ x, p x * (W - f x.2) = W := by
    rw [total]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,q.sum_eq_one]
    ring
  rw [← Finset.sum_add_sum_compl (S.image g),← Finset.sum_add_sum_compl S] at all
  rw [spent]
  linarith only [all]

/-- Equality forces each populated level to carry a full copy of the
word alphabet for every state one step below. -/
theorem rigid_levels (m L : ℕ) (E f : B → ℝ)
    (lo : ∀ b, 0 ≤ f b) (hi : ∀ b, f b ≤ L)
    (S : Finset (Fin (2^m) × B)) (g : Fin (2^m) × B → B)
    (inj : Set.InjOn g S)
    (step : ∀ x ∈ S, E (g x) = E x.2 + price center * m)
    (rise : ∀ x ∈ S, f (g x) = f x.2 + 1)
    (sat : (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) = L / ((L:ℝ)+1)) :
    (∀ b, ∃ j : ℕ, j ≤ L ∧ f b = j) ∧
    (∀ j : ℕ, j < L →
      (Finset.univ.filter fun b => f b = (j:ℝ)+1).card =
        2^m * (Finset.univ.filter fun b => f b = j).card) := by
  classical
  let q := gibbs center.bath E
  let p := fun x : Fin (2^m) × B => q.prob x.2 / (2 : ℝ)^m
  have gap := potential_gap m E f L S g inj step rise
  dsimp only at gap
  rw [sat,div_mul_cancel₀ _ (by positivity),sub_self] at gap
  have up : ∀ b ∈ (S.image g)ᶜ, 0 ≤ q.prob b * f b :=
    fun b _ => mul_nonneg (q.nonneg b) (lo b)
  have dn : ∀ x ∈ Sᶜ, 0 ≤ p x * (L - f x.2) :=
    fun x _ => mul_nonneg (div_nonneg (q.nonneg _) (by positivity)) (sub_nonneg.mpr (hi _))
  obtain ⟨u,d⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg up)
    (Finset.sum_nonneg dn)).mp gap.symm
  have prev (b) (h : 0 < f b) : ∃ x ∈ S, g x = b := by
    apply Finset.mem_image.mp
    by_contra hn
    exact (mul_pos (FeedbackBound.gibbs_prob_pos center.bath E b) h).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg up).mp u b (Finset.mem_compl.mpr hn))
  have next (x : Fin (2^m) × B) (h : f x.2 < L) : x ∈ S := by
    by_contra hn
    have pos : 0 < p x := div_pos (FeedbackBound.gibbs_prob_pos _ _ _) (by positivity)
    exact (mul_pos pos (sub_pos.mpr h)).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg dn).mp d x (Finset.mem_compl.mpr hn))
  constructor
  · suffices ∀ n : ℕ, ∀ b, f b ≤ n → ∃ j : ℕ, j ≤ n ∧ f b = j from fun b => this L b (hi b)
    intro n
    induction n with
    | zero =>
      intro b h
      exact ⟨0,le_rfl,le_antisymm h (by simpa using lo b)⟩
    | succ n ih =>
      intro b h
      rcases (lo b).eq_or_lt with hz | hp
      · exact ⟨0,Nat.zero_le _,by simpa using hz.symm⟩
      obtain ⟨x,hx,rfl⟩ := prev b hp
      rw [rise x hx,Nat.cast_succ] at h
      obtain ⟨j,hj,he⟩ := ih x.2 (le_of_add_le_add_right h)
      exact ⟨j+1,Nat.succ_le_succ hj,by rw [rise x hx,he,Nat.cast_succ]⟩
  · intro j hj
    let A := (Finset.univ : Finset (Fin (2^m))) ×ˢ (Finset.univ.filter fun b => f b = j)
    have mem (x : Fin (2^m) × B) : x ∈ A ↔ f x.2 = j := by simp [A]
    have good (x) (hx : x ∈ A) := next x (by rw [(mem x).mp hx]; exact_mod_cast hj)
    rw [← Fintype.card_fin (2^m),← Finset.card_univ,← Finset.card_product]
    symm
    apply Finset.card_bij (fun x _ => g x)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [rise x (good x hx),(mem x).mp hx]⟩
    · exact fun x hx y hy => inj (good x hx) (good y hy)
    · intro b hb
      have he := (Finset.mem_filter.mp hb).2
      obtain ⟨x,hx,rfl⟩ := prev b (by rw [he]; positivity)
      rw [rise x hx] at he
      exact ⟨x,(mem x).mpr (add_right_cancel he),rfl⟩
/-- A potential that increases by one on every successful bath transition
bounds reset probability, regardless of spectral multiplicities. -/
theorem potential_bound (m : ℕ) (E f : B → ℝ) (W : ℝ)
    (lo : ∀ b, 0 ≤ f b) (hi : ∀ b, f b ≤ W)
    (S : Finset (Fin (2^m) × B)) (g : Fin (2^m) × B → B)
    (inj : Set.InjOn g S)
    (step : ∀ x ∈ S, E (g x) = E x.2 + price center * m)
    (rise : ∀ x ∈ S, f (g x) = f x.2 + 1) :
    (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) * (W+1) ≤ W := by
  classical
  apply sub_nonneg.mp
  rw [potential_gap m E f W S g inj step rise]
  exact add_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (ProbDist.nonneg _ _) (lo b))
    (Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (ProbDist.nonneg _ _) (by positivity))
      (sub_nonneg.mpr (hi x.2)))

omit [Fintype B] [Nonempty B] in
private theorem route_injection (E : B → ℝ)
    (F : Equiv.Perm (State m × Bool × B))
    (law : ∀ s, E (F s).2.2 + (if (F s).2.1 then price center * m else 0) =
      E s.2.2 + (if s.2.1 then price center * m else 0))
    (S : Finset (Fin (2^m) × B))
    (ok : ∀ x ∈ S, ∃ b, F (routed e x.1 m,true,x.2) = (blank m,false,b)) :
    ∃ g : Fin (2^m) × B → B, Set.InjOn g S ∧
      ∀ x ∈ S, E (g x) = E x.2 + price center * m := by
  let Q := price center * m
  let g := fun x : Fin (2^m) × B => (F (routed e x.1 m,true,x.2)).2.2
  have good (x) (hx : x ∈ S) : F (routed e x.1 m,true,x.2) = (blank m,false,g x) := by
    obtain ⟨b,h⟩ := ok x hx
    simp [g,h]
  have step (x) (hx : x ∈ S) : E (g x) = E x.2 + Q := by
    have h := law (routed e x.1 m,true,x.2)
    simpa [good x hx] using h
  refine ⟨g,?_,step⟩
  · intro x hx y hy eq
    have h := F.injective ((good x hx).trans ((congrArg (fun b => (blank m,false,b)) eq).trans
      (good y hy).symm))
    refine Prod.ext ?_ (congrArg (fun s => s.2.2) h)
    exact (recover e x.1).2.symm.trans ((congrArg (fun s => e.symm s.1.2.2) h).trans
      (recover e y.1).2)

/-- The gate can touch the routed state, a charged work bit and an arbitrary
finite bath. Successful attempts clear every logical slot and the work bit.
The original controlling word is inaccessible. -/
theorem spectrum_bound (E : B → ℝ) (L : ℕ)
    (span : ∀ i j, E i - E j < ((L:ℝ)+1) * (price center * m))
    (F : Equiv.Perm (State m × Bool × B))
    (law : ∀ s, E (F s).2.2 + (if (F s).2.1 then price center * m else 0) =
      E s.2.2 + (if s.2.1 then price center * m else 0))
    (S : Finset (Fin (2^m) × B))
    (ok : ∀ x ∈ S, ∃ b, F (routed e x.1 m,true,x.2) = (blank m,false,b)) :
    (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) ≤ L / ((L:ℝ)+1) := by
  obtain ⟨a,_,low⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  let Q := price center * m
  have pos : 0 < Q := mul_pos (price_pos center) (Nat.cast_pos.mpr (NeZero.pos _))
  let f := fun b => (⌊(E b - E a) / Q⌋₊ : ℝ)
  obtain ⟨g,inj,step⟩ := route_injection e E F law S ok
  apply (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mpr
  refine potential_bound m E f L (fun _ => Nat.cast_nonneg _) ?_ S g inj step ?_
  · intro b
    apply Nat.cast_le.mpr
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr (low b (Finset.mem_univ _))) pos.le),
      Nat.cast_succ,div_lt_iff₀ pos]
    exact span b a
  · intro x hx
    unfold f
    rw [step x hx,add_sub_right_comm,add_div,div_self pos.ne',
      Nat.floor_add_one (div_nonneg (sub_nonneg.mpr (low _ (Finset.mem_univ _))) pos.le),
      Nat.cast_add,Nat.cast_one]

/-- At the smallest span LQ supporting L/(L+1), the energy levels
and the ratio of adjacent multiplicities are forced. -/
theorem rigid_spectrum (E : B → ℝ) (L : ℕ)
    (span : ∀ i j, E i - E j ≤ L * (price center * m))
    (F : Equiv.Perm (State m × Bool × B))
    (law : ∀ s, E (F s).2.2 + (if (F s).2.1 then price center * m else 0) =
      E s.2.2 + (if s.2.1 then price center * m else 0))
    (S : Finset (Fin (2^m) × B))
    (ok : ∀ x ∈ S, ∃ b, F (routed e x.1 m,true,x.2) = (blank m,false,b))
    (sat : (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) = L / ((L:ℝ)+1)) :
    ∃ a : B, (∀ b, ∃ j : ℕ, j ≤ L ∧ E b = E a + j * (price center * m)) ∧
      ∀ j : ℕ, j < L →
        (Finset.univ.filter fun b => E b = E a + ((j:ℝ)+1) * (price center * m)).card =
          2^m * (Finset.univ.filter fun b => E b = E a + j * (price center * m)).card := by
  obtain ⟨a,_,low⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  let Q := price center * m
  have pos : 0 < Q := mul_pos (price_pos center) (Nat.cast_pos.mpr (NeZero.pos _))
  let f := fun b => (E b - E a) / Q
  obtain ⟨g,inj,step⟩ := route_injection e E F law S ok
  have rise (x) (hx : x ∈ S) : f (g x) = f x.2 + 1 := by
    unfold f
    rw [step x hx,add_sub_right_comm,add_div,div_self pos.ne']
  obtain ⟨grid,count⟩ := rigid_levels m L E f
    (fun b => div_nonneg (sub_nonneg.mpr (low b (Finset.mem_univ _))) pos.le)
    (fun b => (div_le_iff₀ pos).mpr (span b a)) S g inj step rise sat
  have eq (b : B) (r : ℝ) : E b = E a + r * (price center * m) ↔ f b = r := by
    unfold f
    rw [div_eq_iff pos.ne',sub_eq_iff_eq_add',show Q = price center * m from rfl]
  refine ⟨a,?_,?_⟩
  · intro b
    obtain ⟨j,hj,h⟩ := grid b
    exact ⟨j,hj,(eq b j).mpr h⟩
  · intro j hj
    simpa only [eq] using count j hj

#print axioms potential_gap
#print axioms rigid_levels
#print axioms rigid_spectrum

omit [Fintype B] [Nonempty B] in
private theorem swap_routes (E : B → ℝ) (S : Finset (Fin (2^m) × B))
    (g : Fin (2^m) × B → B) (inj : Set.InjOn g S)
    (step : ∀ x ∈ S, E (g x) = E x.2 + price center * m) :
    ∃ F : Equiv.Perm (State m × Bool × B),
      (∀ s, E (F s).2.2 + (if (F s).2.1 then price center * m else 0) =
        E s.2.2 + (if s.2.1 then price center * m else 0)) ∧
      ∀ x ∈ S, F (routed e x.1 m,true,x.2) = (blank m,false,g x) := by
  classical
  let pair : ↥S × Bool → State m × Bool × B := fun z =>
    if z.2 then (blank m,false,g z.1.val) else (routed e z.1.val.1 m,true,z.1.val.2)
  have one : Function.Injective pair := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    cases a <;> cases b <;> simp [pair] at h
    · have eq := congrArg (fun s : State m => e.symm s.2.2) h.1
      simp only [(recover e _).2] at eq
      exact Prod.ext (Subtype.ext (Prod.ext eq h.2)) rfl
    · exact Prod.ext (Subtype.ext (inj x.property y.property h)) rfl
  let flip : Equiv.Perm (↥S × Bool) := (Equiv.refl ↥S).prodCongr (Equiv.swap false true)
  let F := flip.extendDomain (Equiv.ofInjective pair one)
  have hit (z) : F (pair z) = pair (flip z) :=
    Equiv.Perm.extendDomain_apply_image flip (Equiv.ofInjective pair one) z
  refine ⟨F,?_,fun x hx => hit (⟨x,hx⟩,false)⟩
  intro s
  by_cases h : s ∈ Set.range pair
  · obtain ⟨⟨x,b⟩,rfl⟩ := h
    rw [hit]
    cases b <;> simp [pair,flip,step _ x.property]
  · have eq : F s = s :=
      Equiv.Perm.extendDomain_apply_not_subtype flip (Equiv.ofInjective pair one) h
    rw [eq]

omit [Nonempty B] in
private theorem join_levels (m L : ℕ) (f : B → ℝ)
    (grid : ∀ b, ∃ j : ℕ, j ≤ L ∧ f b = j)
    (count : ∀ j : ℕ, j < L →
      (Finset.univ.filter fun b => f b = (j:ℝ)+1).card =
        2^m * (Finset.univ.filter fun b => f b = j).card) :
    ∃ g : Fin (2^m) × B → B,
      (∀ x, f x.2 < L → f (g x) = f x.2 + 1) ∧
      Set.InjOn g {x | f x.2 < L} ∧
      ∀ b, 0 < f b → ∃ x, f x.2 < L ∧ g x = b := by
  classical
  let A (r : ℝ) := Finset.univ.filter fun b => f b = r
  have mem (r) (b) : b ∈ A r ↔ f b = r := by simp [A]
  have size (r : ℝ) (h : r < L) (b : B) (hb : f b = r) :
      Fintype.card (Fin (2^m) × ↥(A r)) = Fintype.card ↥(A (r+1)) := by
    obtain ⟨j,_,hj⟩ := grid b
    rw [← hb,hj] at h ⊢
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    exact (count j (by exact_mod_cast h)).symm
  let D (r : ℝ) := Fin (2^m) × ↥(A r)
  have build (r : ℝ) (h : r < L) (u : ∃ b, f b = r) :
      Nonempty (D r ≃ ↥(A (r+1))) := by
    obtain ⟨b,hb⟩ := u
    exact ⟨Fintype.equivOfCardEq (size r h b hb)⟩
  let T (r : ℝ) (h : r < L) (u : ∃ b, f b = r) := (build r h u).some
  let g (x : Fin (2^m) × B) := if h : f x.2 < L then
    (T (f x.2) h ⟨x.2,rfl⟩ (x.1,⟨x.2,(mem _ _).mpr rfl⟩)).val else x.2
  have act (r : ℝ) (h : r < L) (u : ∃ b, f b = r) (x : Fin (2^m) × B) (hx : f x.2 = r) :
      g x = (T r h u (x.1,⟨x.2,(mem _ _).mpr hx⟩)).val := by
    subst r
    simp only [g,dite_eq_left h]
  have rise (x : Fin (2^m) × B) (hx : f x.2 < L) : f (g x) = f x.2 + 1 := by
    rw [act _ hx ⟨x.2,rfl⟩ x rfl]
    exact (mem _ _).mp (Subtype.property _)
  refine ⟨g,rise,?_,?_⟩
  · intro x hx y hy eq
    have same := add_right_cancel (((rise x hx).symm.trans (congrArg f eq)).trans (rise y hy))
    rw [act _ hy ⟨y.2,rfl⟩ x same,act _ hy ⟨y.2,rfl⟩ y rfl] at eq
    exact congrArg (fun z : D (f y.2) => (z.1,z.2.val))
      ((T _ hy ⟨y.2,rfl⟩).injective (Subtype.ext eq))
  · intro b hb
    obtain ⟨j,hj,h⟩ := grid b
    cases j with
    | zero => simp [h] at hb
    | succ j =>
      have lt : j < L := hj
      rw [Nat.cast_succ] at h
      have u : ∃ c, f c = (j:ℝ) := by
        have pos : 0 < (A ((j:ℝ)+1)).card := Finset.card_pos.mpr ⟨b,(mem _ _).mpr h⟩
        rw [show (A ((j:ℝ)+1)).card = 2^m * (A j).card from count j lt] at pos
        obtain ⟨c,hc⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
        exact ⟨c,(mem _ _).mp hc⟩
      have l : (j:ℝ) < L := by exact_mod_cast lt
      obtain ⟨⟨i,c⟩,eq⟩ := (T j l u).surjective ⟨b,(mem _ _).mpr h⟩
      have hc := (mem _ _).mp c.property
      refine ⟨(i,c.val),hc.trans_lt l,?_⟩
      rw [act _ l u _ hc]
      exact congrArg Subtype.val eq

/-- Exact characterization at the minimum range. The spectrum fixes
the number of states per level relative to the bottom. Each bijection
between adjacent levels gives a choice of reversible encoding. -/
theorem optimal_spectrum_iff (E : B → ℝ) (L : ℕ) :
    ((∀ i j, E i - E j ≤ L * (price center * m)) ∧
      ∃ (F : Equiv.Perm (State m × Bool × B)) (S : Finset (Fin (2^m) × B)),
        (∀ s, E (F s).2.2 + (if (F s).2.1 then price center * m else 0) =
          E s.2.2 + (if s.2.1 then price center * m else 0)) ∧
        (∀ x ∈ S, ∃ b, F (routed e x.1 m,true,x.2) = (blank m,false,b)) ∧
        (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) = L / ((L:ℝ)+1)) ↔
    ∃ a : B, (∀ b, ∃ j : ℕ, j ≤ L ∧ E b = E a + j * (price center * m)) ∧
      ∀ j : ℕ, j < L →
        (Finset.univ.filter fun b => E b = E a + ((j:ℝ)+1) * (price center * m)).card =
          2^m * (Finset.univ.filter fun b => E b = E a + j * (price center * m)).card := by
  classical
  constructor
  · rintro ⟨span,F,S,law,ok,sat⟩
    exact rigid_spectrum e E L span F law S ok sat
  rintro ⟨a,levels,counts⟩
  let Q := price center * m
  have pos : 0 < Q := mul_pos (price_pos center) (Nat.cast_pos.mpr (NeZero.pos _))
  let f := fun b => (E b - E a) / Q
  have eq (b : B) (r : ℝ) : E b = E a + r * (price center * m) ↔ f b = r := by
    unfold f
    rw [div_eq_iff pos.ne',sub_eq_iff_eq_add',show Q = price center * m from rfl]
  simp only [eq] at levels counts
  have bounds (b) : 0 ≤ f b ∧ f b ≤ L := by
    obtain ⟨j,hj,h⟩ := levels b
    rw [h]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hj⟩
  have energy (b) : E b = E a + f b * Q := (eq b _).mpr rfl
  constructor
  · intro i j
    rw [energy i,energy j,add_sub_add_left_eq_sub,← sub_mul]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (bounds j).1).trans (bounds i).2) pos.le
  obtain ⟨g,rise,inj,onto⟩ := join_levels m L f levels counts
  let S := Finset.univ.filter fun x : Fin (2^m) × B => f x.2 < L
  have mem (x) : x ∈ S ↔ f x.2 < L := by simp [S]
  have one : Set.InjOn g S := fun x hx y hy => inj ((mem x).mp hx) ((mem y).mp hy)
  have up (x) (hx : x ∈ S) := rise x ((mem x).mp hx)
  have step (x) (hx : x ∈ S) : E (g x) = E x.2 + price center * m := by
    rw [energy (g x),energy x.2,up x hx]
    unfold Q
    ring
  obtain ⟨F,law,ok⟩ := swap_routes e E S g one step
  refine ⟨F,S,law,fun x hx => ⟨g x,ok x hx⟩,?_⟩
  have gap := potential_gap m E f L S g one step up
  have bottom (b) (hb : b ∈ (S.image g)ᶜ) : f b = 0 := by
    apply le_antisymm _ (bounds b).1
    by_contra! h
    obtain ⟨x,hx,rfl⟩ := onto b h
    exact Finset.mem_compl.mp hb (Finset.mem_image_of_mem g ((mem x).mpr hx))
  have top (x) (hx : x ∈ Sᶜ) : f x.2 = L :=
    le_antisymm (bounds x.2).2 (le_of_not_gt (fun h => Finset.mem_compl.mp hx ((mem x).mpr h)))
  dsimp only at gap
  rw [Finset.sum_eq_zero (s := (S.image g)ᶜ) (fun b hb => by rw [bottom b hb,mul_zero]),
    Finset.sum_eq_zero (s := Sᶜ) (fun x hx => by rw [top x hx,sub_self,mul_zero]),add_zero] at gap
  exact (eq_div_iff (by positivity)).mpr (sub_eq_zero.mp gap).symm

#print axioms optimal_spectrum_iff

/-- Relative log counts remove the arbitrary multiplicity of the ground
level. Explicit positivity excludes the convention log 0 = 0. -/
theorem log_counts_iff (N : ℕ → ℕ) (m L : ℕ) (base : 0 < N 0) :
    (∀ j, j < L → N (j+1) = 2^m * N j) ↔
      ∀ j, j ≤ L → 0 < N j ∧
        Real.log (N j) - Real.log (N 0) = j * (m * Real.log 2) := by
  constructor
  · intro step j
    induction j with
    | zero => intro _; exact ⟨base,by simp⟩
    | succ j ih =>
      intro h
      obtain ⟨pos,eq⟩ := ih (Nat.le_of_succ_le h)
      rw [step j h]
      refine ⟨by positivity,?_⟩
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity)
        (by positivity),Real.log_pow,Nat.cast_succ]
      linarith
  · intro h j hj
    obtain ⟨p,e⟩ := h j hj.le
    obtain ⟨u,v⟩ := h (j+1) hj
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rw [Nat.cast_succ] at v
    linarith

/-- On a ray with flux equal to the word price, balance is equivalent
to the area law for the relative state counts of the bath. -/
theorem count_balance_iff {d : ℕ} (H : Measurer d) (k : Fin d → ℝ)
    (m L : ℕ) (live : 0 < L) (N : ℕ → ℕ) (base : 0 < N 0)
    (step : ∀ j, j < L → N (j+1) = 2^m * N j)
    (flux : H.deltaQ k = price H * m) :
    H.deltaQ k = H.temperature * H.η * H.deltaA k ↔
      ∀ j, j ≤ L → Real.log (N j) - Real.log (N 0) = j * (H.η * H.deltaA k) := by
  have counts := (log_counts_iff N m L base).mp step
  rw [flux,price,bath_kT,mul_assoc,mul_assoc,mul_left_cancel_iff_of_pos (temperature_pos H)]
  rw [mul_comm (Real.log 2)]
  constructor
  · intro eq j hj
    rw [← eq]
    exact (counts j hj).2
  · intro h
    simpa using (counts 1 live).2.symm.trans (h 1 live)


def population (E : B → ℝ) (a : B) (Q : ℝ) (j : ℕ) :=
  (Finset.univ.filter fun b => E b = E a + j * Q).card

/-- At fixed flux and temperature, the measured area and the spectrum
characterize optimal reset. The area controls the change in log population
relative to the bottom, leaving its absolute size unspecified. -/
theorem area_spectrum_iff {d : ℕ} (H : Measurer d) (k : Fin d → ℝ)
    (temp : H.temperature = center.temperature)
    (flux : H.deltaQ k = price center * m)
    (bal : H.deltaQ k = H.temperature * H.η * H.deltaA k)
    (E : B → ℝ) (L : ℕ) :
    ((∀ i j, E i - E j ≤ L * H.deltaQ k) ∧
      ∃ (F : Equiv.Perm (State m × Bool × B)) (S : Finset (Fin (2^m) × B)),
        (∀ s, E (F s).2.2 + (if (F s).2.1 then H.deltaQ k else 0) =
          E s.2.2 + (if s.2.1 then H.deltaQ k else 0)) ∧
        (∀ x ∈ S, ∃ b, F (routed e x.1 m,true,x.2) = (blank m,false,b)) ∧
        (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) = L / ((L:ℝ)+1)) ↔
    ∃ a : B, (∀ b, ∃ j : ℕ, j ≤ L ∧ E b = E a + j * H.deltaQ k) ∧
      ∀ j : ℕ, j ≤ L →
        0 < population E a (H.deltaQ k) j ∧
        Real.log (population E a (H.deltaQ k) j) - Real.log (population E a (H.deltaQ k) 0) =
          j * (H.η * H.deltaA k) := by
  have area : H.η * H.deltaA k = m * Real.log 2 := by
    apply mul_left_cancel₀ (temperature_pos H).ne'
    rw [← mul_assoc,← bal,flux,price,bath_kT,temp]
    ring
  simp only [flux,area]
  rw [optimal_spectrum_iff]
  apply exists_congr
  intro a
  have base : 0 < population E a (price center * m) 0 :=
    Finset.card_pos.mpr ⟨a,by simp⟩
  rw [← log_counts_iff _ _ _ base]
  simp only [population,Nat.cast_succ]

#print axioms log_counts_iff
#print axioms count_balance_iff
#print axioms area_spectrum_iff

/-- The measured equivalence for the actual minimum spine, at its fixed
null generator. No additional balance or temperature hypothesis is needed. -/
theorem minimum_area_spectrum (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    (E : B → ℝ) (L : ℕ) :
    let n := leastChannels 3 mK
    let H := (atMinimum ω U).horMeasurer
    let k := (atMinimum ω U).horNull
    ((∀ i j, E i - E j ≤ L * H.deltaQ k) ∧
      ∃ (F : Equiv.Perm (State n × Bool × B)) (S : Finset (Fin (2^n) × B)),
        (∀ s, E (F s).2.2 + (if (F s).2.1 then H.deltaQ k else 0) =
          E s.2.2 + (if s.2.1 then H.deltaQ k else 0)) ∧
        (∀ x ∈ S, ∃ b, F (routed bits x.1 n,true,x.2) = (blank n,false,b)) ∧
        (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^n) = L / ((L:ℝ)+1)) ↔
    ∃ a : B, (∀ b, ∃ j : ℕ, j ≤ L ∧ E b = E a + j * H.deltaQ k) ∧
      ∀ j : ℕ, j ≤ L →
        0 < population E a (H.deltaQ k) j ∧
        Real.log (population E a (H.deltaQ k) j) - Real.log (population E a (H.deltaQ k) 0) =
          j * (H.η * H.deltaA k) := by
  let P := atMinimum ω U
  have temp : P.horMeasurer.temperature = center.temperature := by
    rw [measurer_temperature,measurer_temperature]
    exact Eq.trans (b := (1:ℝ) * 1 / (2 * Real.pi * 1)) rfl rfl
  exact area_spectrum_iff bits P.horMeasurer P.horNull temp (threshold_price ω U).symm
    (P.horBalanced P.horNull P.hHorNull) E L

#print axioms minimum_area_spectrum

/-- At the minimum horizon a certified success rate above L/(L+1)
requires at least L+1 flux quanta of energy range, even with arbitrary
degeneracies and nonuniform level spacing. -/
theorem required_span (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ)
    (bits : Fin (2 ^ leastChannels 3 mK) ≃ (Fin (leastChannels 3 mK) → Bool))
    (E : B → ℝ) (L : ℕ)
    (F : Equiv.Perm (State (leastChannels 3 mK) × Bool × B))
    (law : ∀ s, E (F s).2.2 + (if (F s).2.1 then price center * leastChannels 3 mK else 0) =
      E s.2.2 + (if s.2.1 then price center * leastChannels 3 mK else 0))
    (S : Finset (Fin (2 ^ leastChannels 3 mK) × B))
    (ok : ∀ x ∈ S, ∃ b, F (routed bits x.1 (leastChannels 3 mK),true,x.2) =
      (blank _,false,b))
    (rate : L / ((L:ℝ)+1) <
      ∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^(leastChannels 3 mK)) :
    ∃ i j, ((L:ℝ)+1) * (atMinimum ω U).horMeasurer.deltaQ (atMinimum ω U).horNull ≤
      E i - E j := by
  rw [← threshold_price ω U]
  by_contra! h
  exact rate.not_ge (spectrum_bound bits E L h F law S ok)

#print axioms shifted_mass
#print axioms potential_bound
#print axioms spectrum_bound
#print axioms required_span

section CountProbes
open Unification.LedgerFromRecords
variable {d : ℕ}

/-- Compare one word's entropy with each probe at the local word price.
Scaling preserves the sign of the flux. A zero reading has its own test. -/
def countProbe (H : Measurer d) (k : Fin d → ℝ) (m : ℕ) (entropy : ℝ) : Prop :=
  (H.deltaQ k = 0 ∧ H.deltaA k = 0) ∨
    ∃ t : ℝ, 0 < t ∧ |H.deltaQ (t • k)| = price H * m ∧
      H.η * H.deltaA (t • k) = H.deltaQ (t • k) / |H.deltaQ (t • k)| * entropy

theorem count_probe_iff (H : Measurer d) (k : Fin d → ℝ) (hk : IsNull k)
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2) :
    countProbe H k m entropy ↔ H.deltaQ k = H.temperature * H.η * H.deltaA k := by
  have pos := mul_pos (price_pos H) (Nat.cast_pos.mpr (NeZero.pos m))
  have cost : price H * m = H.temperature * entropy := by
    rw [price,bath_kT,cal]
    ring
  have T := temperature_pos H
  have scaled (t : ℝ) (ht : 0 < t) :
      H.deltaQ (t • k) = H.temperature * H.η * H.deltaA (t • k) ↔
      H.deltaQ k = H.temperature * H.η * H.deltaA k := by
    rw [(rescale H hk ht).2,(AreaFromCut.null_area_smul H hk ht.ne').2,
      mul_left_comm (H.temperature * H.η),mul_right_inj' (pow_ne_zero 2 ht.ne')]
  have readout (v : Fin d → ℝ) (heat : |H.deltaQ v| = price H * m) :
      H.η * H.deltaA v = H.deltaQ v / |H.deltaQ v| * entropy ↔
      H.deltaQ v = H.temperature * H.η * H.deltaA v := by
    rw [heat,← mul_right_inj' T.ne',← mul_assoc H.temperature H.η,
      mul_left_comm H.temperature,← cost,div_mul_cancel₀ _ pos.ne',eq_comm]
  constructor
  · rintro (⟨h,a⟩ | ⟨t,ht,heat,area⟩)
    · rw [h,a,mul_zero]
    · exact (scaled t ht).mp ((readout _ heat).mp area)
  intro bal
  by_cases zero : H.deltaQ k = 0
  · left
    exact ⟨zero,(mul_eq_zero.mp (bal.symm.trans zero)).resolve_left
      (mul_pos T H.η_pos).ne'⟩
  right
  let t := Real.sqrt (price H * m / |H.deltaQ k|)
  have hp := abs_pos.mpr zero
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos pos hp)
  have heat : |H.deltaQ (t • k)| = price H * m := by
    rw [(rescale H hk ht).2,abs_mul,abs_of_nonneg (sq_nonneg t)]
    unfold t
    rw [Real.sq_sqrt (div_pos pos hp).le,div_mul_cancel₀ _ hp.ne']
  exact ⟨t,ht,heat,(readout _ heat).mpr ((scaled t ht).mpr bal)⟩


theorem finite_count_probes (H : Measurer d) (hd : 3 ≤ d)
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2) :
    (∀ v, Probe hd v → countProbe H v m entropy) ↔ LedgerBalances H := by
  constructor
  · intro test
    have zero (v) (hv : Probe hd v) : gap H v = 0 :=
      sub_eq_zero.mpr ((count_probe_iff H v (inFan_isNull hd hv.inFan) m cal).mp (test v hv))
    exact (finite_balance H hd).mpr ⟨fun v hv => (zero v hv).ge,
      (Finset.sum_eq_zero fun v hv => zero v ((finite_probes hd).mem_toFinset.mp hv)).le⟩
  · intro bal v hv
    have hk := inFan_isNull hd hv.inFan
    exact (count_probe_iff H v hk m cal).mpr (bal v hk)

variable {X : Type} {region : Geometry.Region X d}

theorem count_field (F : MeasurerField region) (hd : 3 ≤ d)
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2) :
    (∀ x v, Probe hd v → countProbe (F.measurer x) v m entropy) ↔
      ∃ Λ : ℝ, ∀ x : X,
        region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • region.T x := by
  rw [← field_equation F hd]
  exact forall_congr' fun x =>
    (finite_count_probes (F.measurer x) hd m cal).trans (finite_balance _ hd)

/-- A single optimal finite reference bath supplies the entropy standard
for every point. Only the probe calibration depends on the local temperature.
This is a test of the measured field, with no ledger balance input. -/
theorem routed_count_field (F : MeasurerField region) (hd : 3 ≤ d)
    (E : B → ℝ) (L : ℕ) (live : 0 < L)
    (span : ∀ i j, E i - E j ≤ L * (price center * m))
    (gate : Equiv.Perm (State m × Bool × B))
    (law : ∀ s, E (gate s).2.2 + (if (gate s).2.1 then price center * m else 0) =
      E s.2.2 + (if s.2.1 then price center * m else 0))
    (S : Finset (Fin (2^m) × B))
    (ok : ∀ x ∈ S, ∃ b, gate (routed e x.1 m,true,x.2) = (blank m,false,b))
    (sat : (∑ x ∈ S, (gibbs center.bath E).prob x.2 / (2 : ℝ)^m) = L / ((L:ℝ)+1))
    (a : B) (ground : ∀ b, E a ≤ E b) :
    let N := population E a (price center * m)
    0 < N 0 ∧ 0 < N 1 ∧
    ((∀ x v, Probe hd v → countProbe (F.measurer x) v m (Real.log (N 1) - Real.log (N 0))) ↔
      ∃ Λ : ℝ, ∀ x : X,
        region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • region.T x) := by
  intro N
  obtain ⟨b,grid,steps⟩ := rigid_spectrum e E L span gate law S ok sat
  obtain ⟨i,_,hi⟩ := grid a
  have eq : E b = E a := by
    apply le_antisymm _ (ground b)
    rw [hi]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (price_pos center).le (Nat.cast_nonneg _)))
  rw [eq] at steps
  have base : 0 < N 0 := Finset.card_pos.mpr ⟨a,by simp⟩
  have step (j : ℕ) (h : j < L) : N (j+1) = 2^m * N j := by
    simpa only [N,population,Nat.cast_succ] using steps j h
  obtain ⟨pos,cal⟩ := (log_counts_iff N m L base).mp step 1 live
  exact ⟨base,pos,count_field F hd m (by simpa using cal)⟩

#print axioms count_probe_iff
#print axioms finite_count_probes
#print axioms count_field
#print axioms routed_count_field

/-- A scalar reading at one chosen point, using both the curvature
and stress tensors. It uses information absent from the null probe readings. -/
def traceReading (F : MeasurerField region) (x : X) : ℝ :=
  minkowskiTrace ((8 * Real.pi * newtonG F.ħ F.η) • region.T x -
    (region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d)) / d

def fieldAt (F : MeasurerField region) (Λ : ℝ) : Prop :=
  ∀ x : X, region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
    Λ • minkowskiMatrix d = (8 * Real.pi * newtonG F.ħ F.η) • region.T x

theorem read_constant (F : MeasurerField region) (hd : 3 ≤ d) (x : X)
    {Λ : ℝ} (eq : fieldAt F Λ) : traceReading F x = Λ := by
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [traceReading,← eq x,add_sub_cancel_left]
  have tr : minkowskiTrace (Λ • minkowskiMatrix d) = Λ * minkowskiTrace (minkowskiMatrix d) := by
    rw [minkowskiTrace,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,minkowskiTrace]
  rw [tr,minkowskiTrace_minkowskiMatrix,mul_div_cancel_right₀ _ pos.ne']

/-- The extra reading fixes one specified constant for the entire field. -/
theorem anchored_count_field (F : MeasurerField region) (hd : 3 ≤ d) (x : X)
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2) (Λ : ℝ) :
    ((∀ y v, Probe hd v → countProbe (F.measurer y) v m entropy) ∧
      traceReading F x = Λ) ↔ fieldAt F Λ := by
  rw [count_field F hd m cal]
  constructor
  · rintro ⟨⟨c,hc⟩,rfl⟩
    rw [read_constant F hd x (Λ:=c) hc]
    exact hc
  · intro h
    exact ⟨⟨Λ,h⟩,read_constant F hd x h⟩

/-- Divergence of the added stress vanishes when the region differential
annihilates constants. This condition is explicit in the abstract model. -/
def shiftRegion (r : Geometry.Region X d) (c : ℝ)
    (flat : r.extDeriv (fun _ => c) = 0) : Geometry.Region X d :=
  { r with
    T := r.T + scalarMetricField d (fun _ => c)
    conserved := by rw [map_add,r.conserved,r.div_scalar_metric,flat,zero_add] }

open Matrix in
def shiftField (F : MeasurerField region) (c : ℝ)
    (flat : region.extDeriv (fun _ => c) = 0) : MeasurerField (shiftRegion region c flat) where
  ℓ := F.ℓ
  ℓ_pos := F.ℓ_pos
  c := F.c
  c_pos := F.c_pos
  η := F.η
  η_pos := F.η_pos
  ħ := F.ħ
  ħ_pos := F.ħ_pos
  pencil := F.pencil
  pencil_pos := F.pencil_pos
  deltaQ := F.deltaQ
  T_symm x := (F.T_symm x).add ((minkowskiMatrix_isSymm d).smul c)
  generators := F.generators
  heat_flux x u hu := by
    change F.deltaQ x u = _ * (u ⬝ᵥ ((region.T x + c • minkowskiMatrix d) *ᵥ u))
    rw [F.heat_flux x u hu,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul,show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from hu.1,
      mul_zero,add_zero]

section Stress
open Matrix
variable {other : Geometry.Region X d}

/-- Remove the known apparatus gain before comparing readings. -/
def calibratedHeat (F : MeasurerField region) (x : X) (v : Fin d → ℝ) :=
  F.deltaQ x v / ((F.c / F.ℓ x) * F.pencil)

theorem calibrated_heat (F : MeasurerField region) (x : X) {v : Fin d → ℝ}
    (hv : IsNull v) : calibratedHeat F x v = v ⬝ᵥ (region.T x *ᵥ v) := by
  rw [calibratedHeat,F.heat_flux x v hv,mul_div_cancel_left₀ _
    (mul_pos (div_pos F.c_pos (F.ℓ_pos x)) F.pencil_pos).ne']

/-- The two apparatuses may differ. The second stress must also be
conserved under the first region's divergence. No field equation or
thermal balance is assumed. -/
theorem stress_ambiguity (F : MeasurerField region) (G : MeasurerField other)
    (hd : 3 ≤ d) (conserved : region.div other.T = 0) :
    (∀ x v, Probe hd v → calibratedHeat F x v = calibratedHeat G x v) ↔
      ∃ c : ℝ, region.extDeriv (fun _ => c) = 0 ∧
        other.T = region.T + scalarMetricField d (fun _ => c) := by
  constructor
  · intro test
    have localForm (x : X) : ∃ c : ℝ, other.T x - region.T x = c • minkowskiMatrix d := by
      obtain ⟨c,h⟩ := probe_error hd (other.T x - region.T x)
        ((G.T_symm x).sub (F.T_symm x)) (le_refl (0:ℝ)) (by
          intro v hv
          have null := inFan_isNull hd hv.inFan
          rw [Matrix.sub_mulVec,dotProduct_sub,← calibrated_heat G x null,
            ← calibrated_heat F x null,test x v hv,sub_self,abs_zero])
      refine ⟨c,sub_eq_zero.mp ?_⟩
      ext i j
      simpa using h i j
    choose f hf using localForm
    have diff : other.T - region.T = scalarMetricField d f := funext hf
    have zero : region.extDeriv f = 0 := by
      rw [← region.div_scalar_metric,diff.symm,map_sub,conserved,region.conserved,sub_self]
    obtain ⟨c,hc⟩ := region.connected_const f zero
    rw [show f = fun _ => c from funext hc] at diff zero
    exact ⟨c,zero,sub_eq_iff_eq_add'.mp diff⟩
  · rintro ⟨c,_,shift⟩ x v hv
    have null := inFan_isNull hd hv.inFan
    rw [calibrated_heat F x null,calibrated_heat G x null,shift,Pi.add_apply,scalarMetricField,
      Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
      show v ⬝ᵥ (minkowskiMatrix d *ᵥ v) = 0 from null.1,mul_zero,add_zero]

/-- A single diagonal component at one reference point resolves the
entire ambiguity, even when the remaining stress varies across the region. -/
theorem stress_identification (F : MeasurerField region) (G : MeasurerField other)
    (hd : 3 ≤ d) (conserved : region.div other.T = 0) (a : X) (i : Fin d) :
    ((∀ x v, Probe hd v → calibratedHeat F x v = calibratedHeat G x v) ∧
      region.T a i i = other.T a i i) ↔ region.T = other.T := by
  constructor
  · rintro ⟨test,ref⟩
    obtain ⟨c,_,shift⟩ := (stress_ambiguity F G hd conserved).mp test
    rw [shift,Pi.add_apply,scalarMetricField,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,minkowskiMatrix,Matrix.diagonal_apply_eq] at ref
    have zero : c = 0 := by split at ref <;> linarith
    rw [shift,zero]
    ext x j k
    simp [scalarMetricField]
  · intro eq
    refine ⟨?_,by rw [eq]⟩
    intro x v hv
    have null := inFan_isNull hd hv.inFan
    rw [calibrated_heat F x null,calibrated_heat G x null,eq]

/-- A scalar linear observation resolves the ambiguity exactly when it
responds to a metric contribution. The reverse implication uses the
admissible unit shift as an explicit indistinguishable field. -/
theorem one_reading_iff (F : MeasurerField region) (hd : 3 ≤ d) (a : X)
    (flat : region.extDeriv (fun _ => 1) = 0)
    (read : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ) :
    (∀ {r : Geometry.Region X d} (G : MeasurerField r),
      region.div r.T = 0 →
      (∀ x v, Probe hd v → calibratedHeat F x v = calibratedHeat G x v) →
      read (region.T a) = read (r.T a) → region.T = r.T) ↔
      read (minkowskiMatrix d) ≠ 0 := by
  constructor
  · intro identify blind
    let G := shiftField F 1 flat
    have same : region.T = (shiftRegion region 1 flat).T :=
      identify G (shiftRegion region 1 flat).conserved (fun _ _ _ => rfl) (by
        change read (region.T a) = read (region.T a + (1:ℝ) • minkowskiMatrix d)
        rw [one_smul,map_add,blind,add_zero])
    let i : Fin d := ⟨0,by omega⟩
    have h := congrFun same a
    change region.T a = region.T a + (1:ℝ) • minkowskiMatrix d at h
    have diag := congrFun (congrFun h i) i
    simp [minkowskiMatrix,i] at diag
  · intro sensitive r G conserved test ref
    obtain ⟨c,_,shift⟩ := (stress_ambiguity F G hd conserved).mp test
    rw [shift,Pi.add_apply,scalarMetricField,map_add,map_smul,smul_eq_mul] at ref
    have zero : c = 0 := (mul_eq_zero.mp (by linarith : c * read (minkowskiMatrix d) = 0)).resolve_right sensitive
    rw [shift,zero]
    ext x j k
    simp [scalarMetricField]

/-- For a directional stress measurement the exact criterion is a
nonzero Minkowski norm. Another null direction cannot suffice. -/
theorem directional_reading_iff (F : MeasurerField region) (hd : 3 ≤ d) (a : X)
    (flat : region.extDeriv (fun _ => 1) = 0) (u : Fin d → ℝ) :
    (∀ {r : Geometry.Region X d} (G : MeasurerField r),
      region.div r.T = 0 →
      (∀ x v, Probe hd v → calibratedHeat F x v = calibratedHeat G x v) →
      u ⬝ᵥ (region.T a *ᵥ u) = u ⬝ᵥ (r.T a *ᵥ u) → region.T = r.T) ↔
      minkowskiForm u u ≠ 0 := by
  let read : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => u ⬝ᵥ (A *ᵥ u)
      map_add' := fun _ _ => by rw [Matrix.add_mulVec,dotProduct_add]
      map_smul' := fun _ _ => by rw [Matrix.smul_mulVec,dotProduct_smul]; rfl }
  exact one_reading_iff F hd a flat read

#print axioms stress_ambiguity
#print axioms stress_identification
#print axioms one_reading_iff
#print axioms directional_reading_iff

private theorem axis_error (A : Matrix (Fin 4) (Fin 4) ℝ) (sym : A.IsSymm)
    {ε : ℝ} (test : ∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (A *ᵥ v)| ≤ ε)
    (i : Fin 4) (hi : i.val ≠ 0) : |A 0 0 + A i i| ≤ ε := by
  have p := test _ (.plus i hi)
  have n := test _ (.minus i hi)
  let z : Fin 4 := ⟨0,by decide⟩
  rw [symm_quad_two sym 1 1 ⟨0,by decide⟩ i,abs_le] at p
  rw [symm_quad_two sym 1 (-1) ⟨0,by decide⟩ i,abs_le] at n
  change |A z z + A i i| ≤ ε
  rw [abs_le]
  constructor <;> linarith

private theorem trace_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    minkowskiTrace A = -A 0 0 + A 1 1 + A 2 2 + A 3 3 := by
  rw [minkowskiTrace_eq,show Finset.univ.erase (0 : Fin 4) = {1,2,3} by decide]
  simp
  ring

/-- Compare errors at a target and a reference point. Only the time
component at the reference is needed in addition to the probe readings.
The drift term measures the change of the normalized trace error. -/
theorem stress_error (A R : Matrix (Fin 4) (Fin 4) ℝ) (sa : A.IsSymm) (sr : R.IsSymm)
    {ε δ τ : ℝ} (pos : 0 ≤ ε)
    (test : ∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (A *ᵥ v)| ≤ ε)
    (reference : ∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (R *ᵥ v)| ≤ ε)
    (anchor : |R 0 0| ≤ δ)
    (drift : |minkowskiTrace A / 4 - minkowskiTrace R / 4| ≤ τ)
    (i j : Fin 4) : |A i j| ≤ 2 * ε + δ + τ := by
  by_cases ij : i = j
  · subst j
    have a1 := abs_le.mp (axis_error A sa test 1 (by decide))
    have a2 := abs_le.mp (axis_error A sa test 2 (by decide))
    have a3 := abs_le.mp (axis_error A sa test 3 (by decide))
    have r1 := abs_le.mp (axis_error R sr reference 1 (by decide))
    have r2 := abs_le.mp (axis_error R sr reference 2 (by decide))
    have r3 := abs_le.mp (axis_error R sr reference 3 (by decide))
    rw [trace_four,trace_four,abs_le] at drift
    rw [abs_le] at anchor ⊢
    fin_cases i <;> norm_num <;> constructor <;> linarith
  obtain ⟨c,h⟩ := probe_error (by decide : 3 ≤ 4) A sa pos test
  have off := h i j
  rw [Matrix.sub_apply,Matrix.smul_apply,minkowskiMatrix,Matrix.diagonal_apply_ne _ ij,
    smul_zero,sub_zero] at off
  linarith [le_trans (abs_nonneg _) anchor,le_trans (abs_nonneg _) drift]

private theorem trace_from_div (D : Plane → Matrix (Fin 4) (Fin 4) ℝ)
    (h : SpineWitnessCurved.region.div D = 0) (y : Plane) :
    minkowskiTrace (D y) / 4 = minkowskiTrace (D 0) / 4 := by
  apply sub_eq_zero.mp
  exact congrFun (congrFun h y) 0

/-- The concentrated chart uses the difference of normalized traces
from the origin as its divergence. Shared conservation sets drift to zero. -/
theorem chart_stress_error (a : ℝ) {r : Geometry.Region Plane 4} (G : MeasurerField r)
    (conserved : (chart a).div r.T = 0) (p : Plane) {ε δ : ℝ} (pos : 0 ≤ ε)
    (test : ∀ x v, Probe (by decide : 3 ≤ 4) v →
      |calibratedHeat G x v - calibratedHeat (measurements a) x v| ≤ ε)
    (anchor : |r.T p 0 0 - (chart a).T p 0 0| ≤ δ)
    (x : Plane) (i j : Fin 4) :
    |r.T x i j - (chart a).T x i j| ≤ 2 * ε + δ := by
  let D := r.T - (chart a).T
  have zero : (chart a).div D = 0 := by
    rw [show D = r.T - (chart a).T from rfl,map_sub,conserved,(chart a).conserved,sub_self]
  have atOrigin := trace_from_div D zero
  have sym (y : Plane) : (D y).IsSymm := (G.T_symm y).sub ((measurements a).T_symm y)
  have bound (y : Plane) (v) (hv : Probe (by decide : 3 ≤ 4) v) :
      |v ⬝ᵥ (D y *ᵥ v)| ≤ ε := by
    have null := inFan_isNull (by decide : 3 ≤ 4) hv.inFan
    have h := test y v hv
    rw [calibrated_heat G y null,calibrated_heat (measurements a) y null] at h
    simpa only [D,Pi.sub_apply,Matrix.sub_mulVec,dotProduct_sub] using h
  have drift : |minkowskiTrace (D x) / 4 - minkowskiTrace (D p) / 4| ≤ 0 := by
    rw [atOrigin x,atOrigin p,sub_self,abs_zero]
  simpa only [D,Pi.sub_apply,Matrix.sub_apply,add_zero] using
    stress_error (D x) (D p) (sym x) (sym p) pos (bound x) (bound p) anchor drift i j

#print axioms stress_error
#print axioms chart_stress_error

private theorem extremal_pair :
    ∃ A R : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm ∧ R.IsSymm ∧
      (∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (A *ᵥ v)| ≤ 1) ∧
      (∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (R *ᵥ v)| ≤ 1) ∧
      R 0 0 = 0 ∧ minkowskiTrace A = minkowskiTrace R ∧ A 1 1 = 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-1,0,0,0; 0,2,1/3,1/3; 0,1/3,0,1; 0,1/3,1,0]
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,0,0,0; 0,1,-1,-1; 0,-1,1,-1; 0,-1,-1,1]
  have sa : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have sr : R.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨A,R,sa,sr,?_,?_,rfl,?_,?_⟩
  · intro v h
    cases h with
    | plus i hi | minus i hi =>
      rw [symm_quad_two sa]
      fin_cases i <;> first | contradiction | norm_num [A]
    | pair i j hi lt =>
      rw [symm_quad_three sa]
      fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [A]
  · intro v h
    cases h with
    | plus i hi | minus i hi =>
      rw [symm_quad_two sr]
      fin_cases i <;> first | contradiction | norm_num [R]
    | pair i j hi lt =>
      rw [symm_quad_three sr]
      fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [R]
  · norm_num [trace_four,A,R]
  · norm_num [A]

/-- The factor two cannot be reduced using only the two local sets of
probe readings, the reference component and equality of traces. -/
theorem stress_error_attained :
    ∃ A R : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm ∧ R.IsSymm ∧
      (∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (A *ᵥ v)| ≤ 1) ∧
      (∀ v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (R *ᵥ v)| ≤ 1) ∧
      R 0 0 = 0 ∧ minkowskiTrace A = minkowskiTrace R ∧ |A 1 1| = 2 := by
  obtain ⟨A,R,sa,sr,pa,pr,z,t,h⟩ := extremal_pair
  exact ⟨A,R,sa,sr,pa,pr,z,t,by rw [h]; norm_num⟩

#print axioms stress_error_attained

open scoped ContDiff

/-- Interpolate the extremal matrices at fixed trace. The metric term
changes the anchor without changing any null measurement. -/
private theorem sharp_profile {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ∃ D : Plane → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContDiff ℝ ∞ (fun x => D x i j)) ∧ (∀ x, (D x).IsSymm) ∧
      (∀ x, minkowskiTrace (D x) = minkowskiTrace (D 0)) ∧
      (∀ x v, Probe (by decide : 3 ≤ 4) v → |v ⬝ᵥ (D x *ᵥ v)| ≤ ε) ∧
      |D 0 0 0| = δ ∧ |D (fun _ => 1) 1 1| = 2 * ε + δ := by
  obtain ⟨A,R,sa,sr,pa,pr,z,tr,h⟩ := extremal_pair
  let w := fun x : Plane => Real.smoothTransition (x 0)
  have smooth : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  have low : w 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have high : w (fun _ => 1) = 1 := Real.smoothTransition.one_of_one_le le_rfl
  let D := fun x : Plane => (ε * w x) • A + (ε * (1 - w x)) • R + δ • minkowskiMatrix 4
  refine ⟨D,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [D,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  · intro x
    exact ((sa.smul _).add (sr.smul _)).add ((minkowskiMatrix_isSymm _).smul _)
  · intro x
    have trace (y) : minkowskiTrace (D y) =
        ε * minkowskiTrace R + δ * minkowskiTrace (minkowskiMatrix 4) := by
      simp only [D,minkowskiTrace,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,
        Matrix.trace_smul,smul_eq_mul]
      unfold minkowskiTrace at tr
      rw [tr]
      ring
    rw [trace,trace]
  · intro x v hv
    have null := inFan_isNull (by decide : 3 ≤ 4) hv.inFan
    have p : 0 ≤ ε * w x := mul_nonneg he (Real.smoothTransition.nonneg _)
    have q : 0 ≤ ε * (1 - w x) := mul_nonneg he
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    simp only [D,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul,show v ⬝ᵥ (minkowskiMatrix 4 *ᵥ v) = 0 from null.1,mul_zero,add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (ε * (1 - w x)),abs_of_nonneg p,abs_of_nonneg q]
    exact (add_le_add (mul_le_mul_of_nonneg_left (pa v hv) p)
      (mul_le_mul_of_nonneg_left (pr v hv) q)).trans_eq (by ring)
  · simp [D,low,z,minkowskiMatrix,abs_of_nonneg hd]
  · simp [D,high,h,minkowskiMatrix,mul_comm ε,abs_of_nonneg (by positivity : 0 ≤ 2 * ε + δ)]


private def addStress (F : MeasurerField region)
    (D : X → Matrix (Fin d) (Fin d) ℝ) (sym : ∀ x, (D x).IsSymm)
    (zero : region.div D = 0) :
    MeasurerField { region with T := region.T + D
                                conserved := by rw [map_add,region.conserved,zero,zero_add] } where
  ℓ := F.ℓ
  ℓ_pos := F.ℓ_pos
  c := F.c
  c_pos := F.c_pos
  η := F.η
  η_pos := F.η_pos
  ħ := F.ħ
  ħ_pos := F.ħ_pos
  pencil := F.pencil
  pencil_pos := F.pencil_pos
  deltaQ x v := ((F.c / F.ℓ x) * F.pencil) * (v ⬝ᵥ ((region.T x + D x) *ᵥ v))
  T_symm x := (F.T_symm x).add (sym x)
  generators := F.generators
  heat_flux _ _ _ := rfl

private theorem same_area_after_stress (F : MeasurerField region)
    (D : X → Matrix (Fin d) (Fin d) ℝ) (sym : ∀ x, (D x).IsSymm)
    (zero : region.div D = 0) (x : X) :
    ((addStress F D sym zero).measurer x).deltaA = (F.measurer x).deltaA := rfl

/-- Both error coefficients are attainable simultaneously on one chart.
The perturbed stress obeys the chart divergence and retains the apparatus.
No field equation or energy condition is imposed on the perturbed stress. -/
theorem chart_stress_attained (a : ℝ) {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ∃ (r : Geometry.Region Plane 4) (G : MeasurerField r),
      r.toFrames = (chart a).toFrames ∧ r.div = (chart a).div ∧
      G.ℓ = (measurements a).ℓ ∧ G.c = (measurements a).c ∧
      G.pencil = (measurements a).pencil ∧
      (∀ x, (G.measurer x).deltaA = ((measurements a).measurer x).deltaA) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => r.T x i j - (chart a).T x i j)) ∧
      (∀ x v, Probe (by decide : 3 ≤ 4) v →
        |calibratedHeat G x v - calibratedHeat (measurements a) x v| ≤ ε) ∧
      |r.T 0 0 0 - (chart a).T 0 0 0| = δ ∧
      |r.T (fun _ => 1) 1 1 - (chart a).T (fun _ => 1) 1 1| = 2 * ε + δ := by
  obtain ⟨D,smooth,sym,tr,bound,low,high⟩ := sharp_profile he hd
  have zero : (chart a).div D = 0 := by
    funext x i
    change minkowskiTrace (D x) / 4 - minkowskiTrace (D 0) / 4 = 0
    rw [tr x,sub_self]
  refine ⟨_,addStress (measurements a) D sym zero,rfl,rfl,rfl,rfl,rfl,
    same_area_after_stress _ _ _ _,?_,?_,?_,?_⟩
  · intro i j
    change ContDiff ℝ ∞ (fun x => (chart a).T x i j + D x i j - (chart a).T x i j)
    simp only [add_sub_cancel_left]
    exact smooth i j
  · intro x v hv
    have null := inFan_isNull (by decide : 3 ≤ 4) hv.inFan
    rw [calibrated_heat _ x null,calibrated_heat _ x null]
    change |v ⬝ᵥ (((chart a).T x + D x) *ᵥ v) - v ⬝ᵥ ((chart a).T x *ᵥ v)| ≤ ε
    rw [Matrix.add_mulVec,dotProduct_add,add_sub_cancel_left]
    exact bound x v hv
  · change |(chart a).T 0 0 0 + D 0 0 0 - (chart a).T 0 0 0| = δ
    rw [add_sub_cancel_left,low]
  · let p : Plane := fun _ => 1
    change |(chart a).T p 1 1 + D p 1 1 - (chart a).T p 1 1| = _
    rw [add_sub_cancel_left]
    exact high

#print axioms chart_stress_attained

end Stress

theorem shifted_equation (F : MeasurerField region) (c : ℝ)
    (flat : region.extDeriv (fun _ => c) = 0) {Λ : ℝ} (eq : fieldAt F Λ) :
    fieldAt (shiftField F c flat) (Λ + 8 * Real.pi * newtonG F.ħ F.η * c) := by
  intro x
  let K := 8 * Real.pi * newtonG F.ħ F.η
  change region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
    (Λ + K * c) • minkowskiMatrix d = K • (region.T x + c • minkowskiMatrix d)
  rw [add_smul,← add_assoc,eq x,smul_add,smul_smul]

/-- Every prescribed constant is compatible with exactly the same null
readings when the constant part of the stress is left unmeasured. -/
theorem hidden_constant (F : MeasurerField region) (hd : 3 ≤ d)
    (flat : ∀ c : ℝ, region.extDeriv (fun _ => c) = 0)
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2)
    (test : ∀ y v, Probe hd v → countProbe (F.measurer y) v m entropy) (Λ : ℝ) :
    ∃ c : ℝ, let G := shiftField F c (flat c)
      fieldAt G Λ ∧ (∀ x, traceReading G x = Λ) ∧
      ∀ x, (G.measurer x).deltaQ = (F.measurer x).deltaQ ∧
        (G.measurer x).deltaA = (F.measurer x).deltaA ∧
        ∀ v, countProbe (G.measurer x) v m entropy ↔ countProbe (F.measurer x) v m entropy := by
  obtain ⟨a,ha⟩ := (count_field F hd m cal).mp test
  let K := 8 * Real.pi * newtonG F.ħ F.η
  have pos : 0 < K := by
    have := F.ħ_pos
    have := F.η_pos
    unfold K newtonG
    positivity
  let c := (Λ - a) / K
  have eq := shifted_equation F c (flat c) (Λ:=a) ha
  have val : a + K * c = Λ := by rw [show K * c = Λ - a from
    mul_div_cancel₀ _ pos.ne',add_sub_cancel]
  rw [show a + 8 * Real.pi * newtonG F.ħ F.η * c = Λ from val] at eq
  exact ⟨c,eq,fun x => read_constant _ hd x eq,fun _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩⟩

theorem chart_constant (a c : ℝ) : (chart a).extDeriv (fun _ => c) = 0 := by
  funext x i
  exact sub_self c

/-- On the concentrated chart every shift preserves all the probe data.
Just one exterior stress component distinguishes the zero-Λ member.
The shifted models need not satisfy the spine's vacuum boundary condition. -/
theorem exterior_selects {a : ℝ} (ha : 1 ≤ a) (Λ : ℝ) :
    ∃ c : ℝ, let G := shiftField (measurements a) c (chart_constant a c)
      fieldAt G Λ ∧
      (∀ x, (G.measurer x).deltaQ = ((measurements a).measurer x).deltaQ ∧
        (G.measurer x).deltaA = ((measurements a).measurer x).deltaA) ∧
      (Λ = 0 ↔ (G.measurer (ray 1)).T 0 0 = 0) := by
  have hd : 3 ≤ 4 := by decide
  have test := (count_field (measurements a) hd 1 (entropy:=1 * Real.log 2) rfl).mpr
    (equation a)
  obtain ⟨c,eq,_,same⟩ := hidden_constant (measurements a) hd (chart_constant a)
    1 rfl test Λ
  refine ⟨c,eq,fun x => ⟨(same x).1,(same x).2.1⟩,?_⟩
  let G := shiftField (measurements a) c (chart_constant a c)
  have zero : (chart a).R (ray 1) = 0 := (same_R a _).trans (vacuum ha 1 one_pos).1
  have h := congrFun (congrFun (eq (ray 1)) 0) 0
  change ((chart a).R (ray 1) - ((1/2:ℝ) * minkowskiTrace ((chart a).R (ray 1))) •
    minkowskiMatrix 4 + Λ • minkowskiMatrix 4) 0 0 =
      (8 * Real.pi * newtonG G.ħ G.η) * (G.measurer (ray 1)).T 0 0 at h
  rw [zero] at h
  have ht : -Λ = (8 * Real.pi * newtonG G.ħ G.η) * (G.measurer (ray 1)).T 0 0 := by
    simpa [minkowskiTrace,minkowskiMatrix] using h
  have pos : 0 < 8 * Real.pi * newtonG G.ħ G.η := by
    have := G.ħ_pos
    have := G.η_pos
    unfold newtonG
    positivity
  change Λ = 0 ↔ (G.measurer (ray 1)).T 0 0 = 0
  rw [← neg_eq_zero,ht,mul_eq_zero,or_iff_right pos.ne']

#print axioms read_constant
#print axioms anchored_count_field
#print axioms shifted_equation
#print axioms hidden_constant
#print axioms exterior_selects

section FixedGeometry
open Matrix MeasureTheory

/-- At fixed Ricci tensor and coupling the equation determines every
stress component up to a single metric term, even without probe data. -/
theorem stress_at_fixed_geometry {r : Geometry.Region X d}
    (F : MeasurerField region) (G : MeasurerField r)
    (same : ∀ x, r.R x = region.R x)
    (coupling : newtonG G.ħ G.η = newtonG F.ħ F.η)
    {α β : ℝ} (f : fieldAt F α) (g : fieldAt G β) (x : X) :
    r.T x = region.T x + ((β - α) / (8 * Real.pi * newtonG F.ħ F.η)) • minkowskiMatrix d := by
  let K := 8 * Real.pi * newtonG F.ħ F.η
  have pos : 0 < K := by
    have := F.ħ_pos
    have := F.η_pos
    unfold K newtonG
    positivity
  have h := g x
  rw [same,coupling] at h
  apply smul_right_injective _ pos.ne'
  dsimp only
  rw [smul_add,smul_smul,mul_div_cancel₀ _ pos.ne']
  unfold K
  rw [← h,← f x,sub_smul]
  abel

private theorem density_integrable {a : ℝ} (ha : 1 ≤ a) :
    Integrable (fun x => (chart a).T x 0 0) := by
  by_contra hn
  exact (exterior ha).sourceMass_pos.ne ((integral_undef hn).symm.trans (integrated ha))

private theorem infinite_plane : ¬ IsFiniteMeasure (volume : Measure Plane) := by
  rw [not_isFiniteMeasure_iff]
  change volume (Set.univ : Set (Fin 2 → ℝ)) = ⊤
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) Set.univ = ⊤
  rw [Measure.pi_univ]
  simp

private theorem chart_baseline {a : ℝ} (ha : 1 ≤ a) : fieldAt (measurements a) 0 := by
  obtain ⟨Λ,h⟩ := equation a
  rw [← (exterior ha).lambda_zero Λ h]
  exact h

private theorem chart_positive (a : ℝ) (x : Plane) (v : Fin 4 → ℝ) :
    0 ≤ v ⬝ᵥ ((chart a).T x *ᵥ v) := by
  rw [same_T]
  change 0 ≤ v ⬝ᵥ ((stressScale wEta • (mixedFrames (amplitude a x)).R true) *ᵥ v)
  rw [mixedFrames_R_true,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hp : 0 < stressScale wEta := by unfold stressScale; have := wEta_pos; positivity
  have ha : 0 ≤ amplitude a x :=
    div_nonneg (nonnegative a x) (by positivity)
  apply mul_nonneg hp.le
  simp [Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_succ]
  nlinarith [mul_nonneg ha (sq_nonneg (v 0)),mul_nonneg ha (sq_nonneg (v 1))]


/-- The weak energy condition tests the stress tensor on all timelike
vectors. Here the cosmological term stays on the geometric side. -/
def observerPositive (r : Geometry.Region Plane 4) : Prop :=
  ∀ x v, minkowskiForm v v < 0 → 0 ≤ v ⬝ᵥ (r.T x *ᵥ v)

/-- At fixed chart curvature and coupling the weak energy condition
restricts the sign of the constant. Absolute integrability of the plane
density selects the original stress, without requiring exterior vacuum
of the comparison field. -/
theorem chart_selection {a : ℝ} (ha : 1 ≤ a)
    {r : Geometry.Region Plane 4} (G : MeasurerField r)
    (same : ∀ x, r.R x = (chart a).R x)
    (coupling : newtonG G.ħ G.η = newtonG (measurements a).ħ (measurements a).η)
    {Λ : ℝ} (eq : fieldAt G Λ) :
    (observerPositive r ↔ Λ ≤ 0) ∧
    (Integrable (fun x => r.T x 0 0) ↔ Λ = 0) ∧ (r.T = (chart a).T ↔ Λ = 0) := by
  let F := measurements a
  let K := 8 * Real.pi * newtonG F.ħ F.η
  have pos : 0 < K := by
    have := F.ħ_pos
    have := F.η_pos
    unfold K newtonG
    positivity
  have shift (x) : r.T x = (chart a).T x + (Λ / K) • minkowskiMatrix 4 := by
    simpa only [sub_zero] using stress_at_fixed_geometry F G same coupling (chart_baseline ha) eq x
  have density (x) : r.T x 0 0 = (chart a).T x 0 0 - Λ / K := by
    rw [shift]
    simp [minkowskiMatrix,sub_eq_add_neg]
  have finite : Integrable (fun x => r.T x 0 0) → Λ = 0 := by
    intro h
    have diff := (density_integrable ha).sub h
    have const : Integrable (fun _ : Plane => Λ / K) := by
      convert diff using 1
      ext x
      rw [Pi.sub_apply,density,sub_sub_cancel]
    exact (div_eq_zero_iff.mp ((integrable_const_iff.mp const).resolve_right infinite_plane)).resolve_right pos.ne'
  have unique (h : Λ = 0) : r.T = (chart a).T := by
    funext x
    rw [shift,h,zero_div,zero_smul,add_zero]
  have enough (h : r.T = (chart a).T) : Integrable (fun x => r.T x 0 0) := by
    rw [h]
    exact density_integrable ha
  refine ⟨?_,⟨finite,fun h => enough (unique h)⟩,⟨fun h => finite (enough h),unique⟩⟩
  constructor
  · intro obs
    have t := obs (ray 1) (basisVec 0) (by simp [minkowskiForm,minkowskiMatrix,basisVec,
      dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_succ])
    rw [basisVec_dotProduct_mulVec,density,same_T,(vacuum ha 1 one_pos).2,
      Matrix.zero_apply,zero_sub,neg_nonneg] at t
    simpa using (div_le_iff₀ pos).mp t
  · intro nonpos x v hv
    rw [shift,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact add_nonneg (chart_positive a x v)
      (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg nonpos pos.le) hv.le)

#print axioms stress_at_fixed_geometry
#print axioms chart_selection
/-- The sign restriction is sharp. All nonpositive constants occur with
the same null readings and nonnegative timelike energy on this chart. -/
theorem admissible_constants {a : ℝ} (ha : 1 ≤ a) (Λ : ℝ) :
    (∃ c : ℝ, let G := shiftField (measurements a) c (chart_constant a c)
      fieldAt G Λ ∧ observerPositive (shiftRegion (chart a) c (chart_constant a c)) ∧
      ∀ x, (G.measurer x).deltaQ = ((measurements a).measurer x).deltaQ ∧
        (G.measurer x).deltaA = ((measurements a).measurer x).deltaA) ↔ Λ ≤ 0 := by
  constructor
  · rintro ⟨c,eq,obs,_⟩
    exact (chart_selection ha (shiftField (measurements a) c (chart_constant a c))
      (fun _ => rfl) rfl eq).1.mp obs
  intro h
  let F := measurements a
  let K := 8 * Real.pi * newtonG F.ħ F.η
  have pos : 0 < K := by
    have := F.ħ_pos
    have := F.η_pos
    unfold K newtonG
    positivity
  let c := Λ / K
  let G := shiftField F c (chart_constant a c)
  have eq : fieldAt G Λ := by
    have law := shifted_equation F c (chart_constant a c) (chart_baseline ha)
    rw [zero_add,show 8 * Real.pi * newtonG F.ħ F.η * c = Λ from mul_div_cancel₀ _ pos.ne'] at law
    exact law
  exact ⟨c,eq,(chart_selection ha G (fun _ => rfl) rfl eq).1.mpr h,fun _ => ⟨rfl,rfl⟩⟩

#print axioms admissible_constants

end FixedGeometry

section Radial
open Filter Topology Unification.LedgerOrbit Unification.RecordLocalityD3
variable {s : ℕ}

private theorem constant_radial {f : ℝ → ℝ}
    (h : ∀ r, 0 < r → HasDerivAt f 0 r) {r : ℝ} (hr : 0 < r) : f r = f 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hr (show (0:ℝ) < 1 from one_pos)

/-- A constant radial source contributes a quadratic potential. A finite
limit at infinity excludes it, regardless of the inner Gauss flux. -/
theorem radial_source_zero (hs : 3 ≤ s) {A C : ℝ} (ha : 0 < A) (V : ℝ → ℝ)
    (diff : ∀ r, 0 < r → DifferentiableAt ℝ V r)
    (lap : ∀ r, 0 < r → HasDerivAt (fun x => sphereArea s A x * deriv V x)
      (sphereArea s A r * C) r)
    {b : ℝ} (decay : Tendsto V atTop (𝓝 b)) : C = 0 := by
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  let J := fun r : ℝ => sphereArea s A r * deriv V r - A * C / s * r ^ (s:ℝ)
  have flux (r : ℝ) (hr : 0 < r) : HasDerivAt J 0 r := by
    have hp : HasDerivAt (fun t : ℝ => t ^ (s:ℝ)) (s * r ^ ((s:ℝ) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    convert (lap r hr).sub (hp.const_mul (A*C/s)) using 1
    unfold sphereArea
    field_simp
    ring
  let B := J 1 / A
  have slope (r : ℝ) (hr : 0 < r) :
      deriv V r = radialField s B 1 r + C / s * r := by
    have eq := constant_radial flux hr
    change A * r ^ ((s:ℝ)-1) * deriv V r - A*C/s * r ^ (s:ℝ) = J 1 at eq
    rw [show r ^ (s:ℝ) = r ^ ((s:ℝ)-1) * r by
      rw [← Real.rpow_add_one hr.ne',sub_add_cancel]] at eq
    unfold radialField B
    have pos := Real.rpow_pos_of_pos hr ((s:ℝ)-1)
    field_simp at eq ⊢
    linarith
  let P := ledgerPotentialFormula s B 1
  let W := fun r : ℝ => V r - P r - C / (2*s) * r^2
  have flat (r : ℝ) (hr : 0 < r) : HasDerivAt W 0 r := by
    have h := (diff r hr).hasDerivAt.sub
      (hasDerivAt_ledgerPotentialFormula (Gd:=B) (M:=1) hs hr)
    convert h.sub ((hasDerivAt_pow 2 r).const_mul (C/(2*s))) using 1
    rw [slope r hr]
    norm_num
    ring
  have tail : Tendsto P atTop (𝓝 0) := by
    have hg := (radialGreen_tendsto_zero_iff (d:=s) (by omega)).mpr hs
    have h := hg.const_mul (-(B * 1 / ((s:ℝ) - 2)))
    rw [mul_zero] at h
    exact h.congr fun r => (ledgerPotentialFormula_eq_radialGreen hs B 1 r).symm
  have limit := ((decay.sub tail).sub (tendsto_const_nhds (x:=W 1))).div_atTop
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have same : Tendsto (fun _ : ℝ => C / (2*s)) atTop (𝓝 0) := by
    apply limit.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have eq := constant_radial flat hr
    change V r - P r - C / (2*s) * r^2 = W 1 at eq
    change (V r - P r - W 1) / r^2 = _
    rw [div_eq_iff (by positivity)]
    linarith
  exact (div_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds same)).resolve_right
    (by positivity)


variable {r : Geometry.Region X (s + 1)} {F : MeasurerField r}

private theorem vacuum_component (hs : 3 ≤ s) {Λ : ℝ} (eq : fieldAt F Λ)
    (x : X) (vac : ∀ i, r.T x i i = 0) :
    r.R x 0 0 = -2 * Λ / ((s:ℝ) - 1) := by
  have large : (3:ℝ) ≤ s := by exact_mod_cast hs
  have tr : minkowskiTrace (r.T x) = 0 := by simp [minkowskiTrace_eq,vac]
  have h := congrArg minkowskiTrace (eq x)
  have metric := minkowskiTrace_minkowskiMatrix (s+1)
  unfold minkowskiTrace at h metric tr
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,metric,tr,Nat.cast_succ,mul_zero] at h
  have time := congrFun (congrFun (eq x) 0) 0
  simp [minkowskiMatrix,vac] at time
  unfold minkowskiTrace at time
  apply (eq_div_iff (by linarith : (s:ℝ)-1 ≠ 0)).mpr
  nlinarith [congrArg (fun y : ℝ => y * (s:ℝ)) time]

/-- The diagonal vacuum, radial equation and a finite limiting potential
already imply the zero-constant obligation in WeakFieldLimit. No completed
weak field, source mass, inner flux or prescribed limiting value is used. -/
theorem exterior_constant_zero (hs : 3 ≤ s) (F : MeasurerField r)
    (A : ℝ) (ha : 0 < A) (point : ℝ → X) (V : ℝ → ℝ)
    (diff : ∀ t, 0 < t → DifferentiableAt ℝ V t)
    (vac : ∀ t, 0 < t → ∀ i, r.T (point t) i i = 0)
    (lap : ∀ t, 0 < t → HasDerivAt (fun x => sphereArea s A x * deriv V x)
      (sphereArea s A t * r.R (point t) 0 0) t)
    {b : ℝ} (decay : Tendsto V atTop (𝓝 b)) (Λ : ℝ) (eq : fieldAt F Λ) : Λ = 0 := by
  have large : (3:ℝ) ≤ s := by exact_mod_cast hs
  have source := radial_source_zero hs ha V diff (C := -2 * Λ / ((s:ℝ)-1)) (by
    intro t ht
    rw [← vacuum_component hs eq (point t) (vac t ht)]
    exact lap t ht) decay
  have := (div_eq_zero_iff.mp source).resolve_right (by linarith)
  linarith

/-- Supply the existing orbit interface from its other fields. -/
def radialLimit (hs : 3 ≤ s) (F : MeasurerField r)
    (A : ℝ) (ha : 0 < A) (M : ℝ) (hm : 0 < M) (point : ℝ → X) (V : ℝ → ℝ)
    (diff : ∀ t, 0 < t → DifferentiableAt ℝ V t)
    (vac : ∀ t, 0 < t → ∀ i, r.T (point t) i i = 0)
    (lap : ∀ t, 0 < t → HasDerivAt (fun x => sphereArea s A x * deriv V x)
      (sphereArea s A t * r.R (point t) 0 0) t)
    (inner : Tendsto (fun t => sphereArea s A t * deriv V t)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 (A * newtonGd s A F.ħ F.η * M)))
    (decay : Tendsto V atTop (𝓝 0)) : WeakFieldLimit s r F where
  unitSphereArea := A
  unitSphereArea_pos := ha
  sourceMass := M
  sourceMass_pos := hm
  radialPoint := point
  potential := V
  potential_differentiable := diff
  lambda_zero := exterior_constant_zero hs F A ha point V diff vac lap decay
  exterior_static_vacuum := vac
  linearised_ricci00_eq_laplacian := lap
  inner_gauss_flux := inner
  potential_tendsto_zero := decay

#print axioms radial_source_zero
#print axioms exterior_constant_zero
#print axioms radialLimit

/-- With the exterior data, calibrated probes determine the equation
with zero cosmological term without an extra stress reading. -/
theorem radial_count_field (hs : 3 ≤ s) (F : MeasurerField r)
    (A : ℝ) (ha : 0 < A) (point : ℝ → X) (V : ℝ → ℝ)
    (diff : ∀ t, 0 < t → DifferentiableAt ℝ V t)
    (vac : ∀ t, 0 < t → ∀ i, r.T (point t) i i = 0)
    (lap : ∀ t, 0 < t → HasDerivAt (fun x => sphereArea s A x * deriv V x)
      (sphereArea s A t * r.R (point t) 0 0) t)
    {b : ℝ} (decay : Tendsto V atTop (𝓝 b))
    (m : ℕ) [NeZero m] {entropy : ℝ} (cal : entropy = m * Real.log 2) :
    (∀ x v, Probe (by omega : 3 ≤ s+1) v → countProbe (F.measurer x) v m entropy) ↔
      fieldAt F 0 := by
  rw [count_field F (by omega) m cal]
  constructor
  · rintro ⟨Λ,h⟩
    rw [← exterior_constant_zero hs F A ha point V diff vac lap decay Λ h]
    exact h
  · exact fun h => ⟨0,h⟩

#print axioms radial_count_field

/-- Exterior data before assigning a mass or an inner flux. -/
structure RadialData (r : Geometry.Region X (s + 1)) where
  A : ℝ
  positive : 0 < A
  point : ℝ → X
  V : ℝ → ℝ
  diff : ∀ t, 0 < t → DifferentiableAt ℝ V t
  vac : ∀ t, 0 < t → ∀ i, r.T (point t) i i = 0
  lap : ∀ t, 0 < t → HasDerivAt (fun x => sphereArea s A x * deriv V x)
    (sphereArea s A t * r.R (point t) 0 0) t
  decay : Tendsto V atTop (𝓝 0)

namespace RadialData
variable (D : RadialData r)

/-- Same unit orbit test as the compact spine, evaluated directly on V. -/
def boundedOrbit (bath : Landauer.ThermalBath) : Prop :=
  ∃ a : ℝ, 0 < a ∧ deriv (effectivePotential 1 D.V) a = 0 ∧
    BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath
      (PolyaReturns.srwReturnProb s) 1 a
      (deriv (deriv (effectivePotential 1 D.V)) a) 1 1 1 1 1))

theorem critical_slope {a : ℝ} (ha : 0 < a)
    (crit : deriv (effectivePotential 1 D.V) a = 0) :
    deriv D.V a = 1 / a^3 := by
  have h := ((hasDerivAt_const a (1:ℝ)).div ((hasDerivAt_pow 2 a).const_mul 2) (by positivity)).add
    (D.diff a ha).hasDerivAt
  have e := h.deriv.symm.trans (show deriv (fun t => 1 / (2 * t^2) + D.V t) a = 0 by
    unfold effectivePotential at crit; simpa only [one_pow] using crit)
  norm_num at e
  field_simp at e ⊢
  linarith

variable (hs : 3 ≤ s) (F : MeasurerField r) (test : FieldTest F (by omega : 3 ≤ s+1))

include test in
theorem flux (t : ℝ) (ht : 0 < t) :
    sphereArea s D.A t * deriv D.V t = D.A * deriv D.V 1 := by
  obtain ⟨Λ,eq⟩ := (field_equation F (by omega)).mp test
  have zero := exterior_constant_zero hs F D.A D.positive D.point D.V D.diff D.vac D.lap
    D.decay Λ eq
  have flat (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun x => sphereArea s D.A x * deriv D.V x) 0 u := by
    have h := D.lap u hu
    rw [vacuum_component hs (F:=F) (Λ:=Λ) eq _ (D.vac u hu),zero,mul_zero,zero_div,mul_zero] at h
    exact h
  simpa [sphereArea] using constant_radial flat ht

def massAtOne (F : MeasurerField r) : ℝ := deriv D.V 1 / newtonGd s D.A F.ħ F.η

include test in
theorem mass_positive {bath : Landauer.ThermalBath} (orbit : D.boundedOrbit bath) :
    0 < D.massAtOne F := by
  obtain ⟨t,ht,crit,_⟩ := orbit
  have h := D.flux hs F test t ht
  rw [D.critical_slope ht crit] at h
  have pos := mul_pos (sphereArea_pos s D.positive ht) (by positivity : 0 < 1 / t^3)
  rw [h] at pos
  exact div_pos (pos_of_mul_pos_right pos D.positive.le)
    (newtonGd_pos hs D.positive F.ħ_pos F.η_pos)

include test in
theorem inner_iff (M : ℝ) :
    Tendsto (fun t => sphereArea s D.A t * deriv D.V t)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 (D.A * newtonGd s D.A F.ħ F.η * M)) ↔
      M = D.massAtOne F := by
  have lim : Tendsto (fun t => sphereArea s D.A t * deriv D.V t)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 (D.A * deriv D.V 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (D.flux hs F test t ht).symm
  have pos := newtonGd_pos hs D.positive F.ħ_pos F.η_pos
  rw [massAtOne,eq_div_iff pos.ne',mul_comm M, mul_assoc]
  constructor
  · intro h
    exact mul_left_cancel₀ D.positive.ne' (tendsto_nhds_unique h lim)
  · intro h
    rwa [h]


include test in
theorem critical_mass {t : ℝ} (ht : 0 < t)
    (crit : deriv (effectivePotential 1 D.V) t = 0) :
    D.massAtOne F = t ^ ((s:ℝ)-1) / (t^3 * newtonGd s D.A F.ħ F.η) := by
  have h := D.flux hs F test t ht
  rw [D.critical_slope ht crit,sphereArea,mul_assoc] at h
  rw [massAtOne,← mul_left_cancel₀ D.positive.ne' h]
  ring

#print axioms critical_mass

def fromOrbit {bath : Landauer.ThermalBath} (orbit : D.boundedOrbit bath) :
    WeakFieldLimit s r F :=
  radialLimit hs F D.A D.positive (D.massAtOne F) (D.mass_positive hs F test orbit)
    D.point D.V D.diff D.vac D.lap ((D.inner_iff hs F test _).mpr rfl) D.decay

include test in
theorem recovered_orbit {bath : Landauer.ThermalBath} (orbit : D.boundedOrbit bath) :
    OrbitTest (D.fromOrbit hs F test orbit) bath 1 1 1 1 1 1 := orbit

/-- In the s ≥ 3 sector the existing orbit observation also supplies
positive source mass and the inner Gauss law. -/
def complete (x : X) (orbit : D.boundedOrbit (F.measurer x).bath)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {bath : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade bath)
    {v : Fin (s + 1) → ℝ} (hv : IsNull v)
    (budget : ProbeBudget (F.measurer x) (by omega : 3 ≤ s + 1) v
      (4 * Real.log 2 * ErasureIntoGeometry.measurerPlanckArea (F.measurer x) * leastChannels 3 ⌊C.cutoffRatio⌋₊)) :=
  completeOrbitField (by omega) F test x (D.fromOrbit hs F test orbit)
    (D.recovered_orbit hs F test orbit) pc M hM C hv budget

#print axioms critical_slope
#print axioms flux
#print axioms mass_positive
#print axioms inner_iff
#print axioms fromOrbit
#print axioms recovered_orbit
#print axioms complete

/-- A nonzero null vector rules out a purely temporal space. -/
theorem spatial_positive {v : Fin (s+1) → ℝ} (hv : IsNull v) : 1 ≤ s := by
  by_contra! h
  have zero : s = 0 := by omega
  subst s
  have eq := hv.1
  rw [minkowskiForm_eq] at eq
  have val : v 0 = 0 := by
    have empty : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    simpa [empty] using eq
  apply hv.2
  funext i
  rw [show i = 0 by omega]
  exact val

open Unification.RecordMaintenanceCost in
/-- The overwrite part alone bounds the return sum. This deduction uses
neither the radial differential equation nor a weak-field witness. -/
theorem maintenance_floor {bath : Landauer.ThermalBath}
    {v : Fin (s+1) → ℝ} (hv : IsNull v) (orbit : D.boundedOrbit bath) : 3 ≤ s := by
  obtain ⟨t,_,_,bound⟩ := orbit
  let k := deriv (deriv (effectivePotential 1 D.V)) t
  let p := PolyaReturns.srwReturnProb s
  have pricePos := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have bits : BddAbove (Set.range (maintenanceBits p 1 t k 1 1 1 1 1)) :=
    (bddAbove_range_const_mul_iff pricePos _).mp bound
  apply (PolyaReturns.L1_overwrite_heat_bounded_iff_srw (spatial_positive hv)
    (canonicalCleanOverwrite bath)).2.2.2.2.mp
  obtain ⟨B,hB⟩ := bits
  refine ⟨B,?_⟩
  rintro _ ⟨N,rfl⟩
  have nn : 0 ≤ instabilityBits t k 1 1 1 1 ((N:ℝ) * 1) :=
    instabilityBits_nonneg one_pos zero_le_one zero_le_one one_pos (by positivity)
  exact (le_add_of_nonneg_right nn).trans (hB ⟨N,rfl⟩)

theorem selected_dimension {bath : Landauer.ThermalBath} {v : Fin (s+1) → ℝ}
    (hv : IsNull v) (orbit : D.boundedOrbit bath)
    (probes : FieldTest F (Nat.le_succ_of_le (D.maintenance_floor hv orbit))) : s = 3 :=
  (orbit_dimension _ (spatial_positive hv) ((field_registration F _).mp probes)
    bath one_pos one_pos one_pos one_pos one_pos one_pos).mp
    (D.recovered_orbit (D.maintenance_floor hv orbit) F probes orbit)

/-- Both dimension constraints come from the observations. The first
enables radial mass recovery, then the recovered orbit selects s = 3. -/
def completeFromOrbit (x : X) {v : Fin (s+1) → ℝ} (hv : IsNull v)
    (orbit : D.boundedOrbit (F.measurer x).bath)
    (probes : FieldTest F (Nat.le_succ_of_le (D.maintenance_floor hv orbit)))
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {bath : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade bath)
    (budget : ProbeBudget (F.measurer x) (Nat.le_succ_of_le (D.maintenance_floor hv orbit)) v
      (4 * Real.log 2 * ErasureIntoGeometry.measurerPlanckArea (F.measurer x) *
        leastChannels 3 ⌊C.cutoffRatio⌋₊)) :=
  D.complete (D.maintenance_floor hv orbit) F probes x orbit pc M hM C hv budget

#print axioms spatial_positive
#print axioms maintenance_floor
#print axioms selected_dimension
#print axioms completeFromOrbit

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``completeFromOrbit).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 72 && props.size == 35 && result.isConstOf ``SpinePremises do
        throwError "Unexpected orbit signature {xs.size}, {props.size} propositions"


/-- The selected dimension fixes the power of the unit critical radius.
The gravitational normalization is the one supplied by the measured field. -/
theorem orbit_mass {bath : Landauer.ThermalBath} {v : Fin (s+1) → ℝ}
    (hv : IsNull v) (orbit : D.boundedOrbit bath)
    (probes : FieldTest F (Nat.le_succ_of_le (D.maintenance_floor hv orbit)))
    {t : ℝ} (ht : 0 < t) (crit : deriv (effectivePotential 1 D.V) t = 0) :
    D.massAtOne F = 1 / (t * newtonGd s D.A F.ħ F.η) := by
  have dim := D.selected_dimension F hv orbit probes
  have power : t ^ ((s:ℝ)-1) = t ^ 2 := by
    rw [dim]
    norm_num
  rw [D.critical_mass (D.maintenance_floor hv orbit) F probes ht crit,power]
  have pos := newtonGd_pos (D.maintenance_floor hv orbit) D.positive F.ħ_pos F.η_pos
  field_simp

#print axioms orbit_mass

section Matched
open Unification.BlackHole Unification.ErasureIntoGeometry

/-- Use the measurer's k_B = 1 convention. Matching entropy density
fixes G/c³ to the coupling in the measured field. -/
def matchedConstants (H : Measurer d) : PhysicalConstants where
  G := H.c ^ 3 / (4 * H.ħ * H.η)
  c := H.c
  ħ := H.ħ
  kB := 1
  hG := by have := H.c_pos; have := H.ħ_pos; have := H.η_pos; positivity
  hc := H.c_pos
  hħ := H.ħ_pos
  hkB := one_pos

def matchedMass (H : Measurer d) := H.ℓ * H.ħ * H.η / H.c

theorem matched_positive (H : Measurer d) : 0 < matchedMass H :=
  div_pos (mul_pos (mul_pos H.ℓ_pos H.ħ_pos) H.η_pos) H.c_pos

theorem matched_eta (H : Measurer d) : H.η = jacobsonEta (matchedConstants H) := by
  simp only [jacobsonEta,matchedConstants]
  field_simp [H.c_pos.ne',H.ħ_pos.ne',H.η_pos.ne']

theorem matched_diameter (H : Measurer d) :
    H.ℓ = 2 * schwarzschildRadius (matchedConstants H) (matchedMass H) := by
  simp only [schwarzschildRadius,matchedConstants,matchedMass]
  field_simp [H.c_pos.ne',H.ħ_pos.ne',H.η_pos.ne']
  ring

theorem matched_bath (H : Measurer d) :
    hawkingBath (matchedConstants H) (matchedMass H) (matched_positive H) = H.bath := by
  have temp := measurer_temperature_eq_hawking_kT (matchedConstants H) (matched_positive H)
    H rfl rfl (matched_diameter H)
  rw [hawkingBath_kT,show (matchedConstants H).kB = 1 from rfl,one_mul] at temp
  unfold hawkingBath Measurer.bath
  exact ThermalBath.mk.injEq .. |>.mpr ⟨rfl,temp.symm⟩

/-- These equalities are additional cross-sector identifications. They
are not required by the general spine. -/
theorem match_iff (H : Measurer d) (pc : PhysicalConstants) (M : ℝ) (hm : 0 < M) :
    (pc.c = H.c ∧ pc.ħ = H.ħ ∧ H.η = jacobsonEta pc ∧ hawkingBath pc M hm = H.bath) ↔
      pc = matchedConstants H ∧ M = matchedMass H := by
  constructor
  · rintro ⟨hc,hh,eta,bath⟩
    have hk : pc.kB = 1 := congrArg ThermalBath.k bath
    have hg : pc.G = H.c ^ 3 / (4 * H.ħ * H.η) := by
      rw [← hc,← hh,eta,jacobsonEta]
      field_simp [pc.hG.ne',pc.hc.ne',pc.hħ.ne']
    have eq : pc = matchedConstants H := by
      cases pc
      exact (PhysicalConstants.mk.injEq ..).mpr ⟨hg,hc,hh,hk⟩
    subst pc
    have ht : hawkingTemp (matchedConstants H) M =
        hawkingTemp (matchedConstants H) (matchedMass H) :=
      congrArg ThermalBath.T (bath.trans (matched_bath H).symm)
    let p := matchedConstants H
    have pos := matched_positive H
    change hawkingTemp p M = hawkingTemp p (matchedMass H) at ht
    unfold hawkingTemp at ht
    field_simp [p.hG.ne',p.hc.ne',p.hħ.ne',p.hkB.ne',Real.pi_pos.ne'] at ht
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,matched_eta H,matched_bath H⟩


def completeMatched (x : X) {v : Fin (s+1) → ℝ} (hv : IsNull v)
    (orbit : D.boundedOrbit (F.measurer x).bath)
    (probes : FieldTest F (Nat.le_succ_of_le (D.maintenance_floor hv orbit)))
    {bath : Landauer.ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade bath)
    (budget : ProbeBudget (F.measurer x) (Nat.le_succ_of_le (D.maintenance_floor hv orbit)) v
      (4 * Real.log 2 * measurerPlanckArea (F.measurer x) * leastChannels 3 ⌊C.cutoffRatio⌋₊)) :=
  D.completeFromOrbit F x hv orbit probes (matchedConstants (F.measurer x))
    (matchedMass (F.measurer x)) (matched_positive (F.measurer x)) C budget
    (hHorEta := matched_eta (F.measurer x))

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``completeMatched).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 68 && props.size == 33 && result.isConstOf ``SpinePremises do
        throwError "Unexpected matched signature {xs.size}, {props.size} propositions"

/-- Identification with the orbital source needs an independent relation
between the critical radius and the resolution length. -/
theorem same_source_iff {bath : Landauer.ThermalBath} {v : Fin (s+1) → ℝ}
    (hv : IsNull v) (orbit : D.boundedOrbit bath)
    (probes : FieldTest F (Nat.le_succ_of_le (D.maintenance_floor hv orbit)))
    {t : ℝ} (ht : 0 < t) (crit : deriv (effectivePotential 1 D.V) t = 0) (x : X) :
    matchedMass (F.measurer x) = D.massAtOne F ↔
      F.ℓ x * F.ħ * F.η * t * newtonGd s D.A F.ħ F.η = F.c := by
  rw [D.orbit_mass F hv orbit probes ht crit]
  change F.ℓ x * F.ħ * F.η / F.c = _ ↔ _
  have pos := newtonGd_pos (D.maintenance_floor hv orbit) D.positive F.ħ_pos F.η_pos
  rw [div_eq_div_iff F.c_pos.ne' (mul_pos ht pos).ne',one_mul,← mul_assoc]

private theorem quarter_threshold :
    Interlock.horizonInterlockThreshold naturalUnits (1/4) ≤
      Interlock.horizonInterlockThreshold naturalUnits 1 := by
  unfold Interlock.horizonInterlockThreshold
  have pos := bhBits_pos naturalUnits (by norm_num : (0:ℝ) < 1/4)
  apply max_le_max le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [bhBits_natural,bhBits_natural]
  have log := Real.log_pos one_lt_two
  field_simp
  nlinarith [Real.pi_pos]

#print axioms matched_bath
#print axioms match_iff
#print axioms same_source_iff
#print axioms completeMatched

/-- The minimum chart has unit resolution in natural units, hence
diameter matching gives mass 1/4 while the orbital source has mass 1. -/
def matchedMinimum (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :
    SpinePremises :=
  let P := atMinimum ω U
  have hm : (0:ℝ) < 1/4 := by norm_num
  have bal := (field_registration _ _).mp (field_check minimumScale)
  { P with
    M_bh := 1/4
    hM_bh := hm
    maintainsOrbit := (orbit_transfer _ (exterior minimum_gt_one.le) (by decide) bal
      (hawkingBath naturalUnits (1/4) hm) one_pos one_pos one_pos one_pos one_pos one_pos).mp
        (orbit_check minimum_gt_one.le)
    hRe_gt := quarter_threshold.trans_lt P.hRe_gt }

theorem matched_minimum_spec (ω : RootNineFourths.ExternalOmegaNineFourths) (U : Matˣ) :
    let P := matchedMinimum ω U
    P.M_bh = 1/4 ∧ P.weakField.sourceMass = 1 ∧
    hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath ∧
    P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull ∧
    ((BulkClause P ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause P ∧ ObservationMatchClause P ∧ PerPulseLawsClause) ∧
      RegistrationCore.Schwarzschild.EmergentTimeClause) := by
  intro P
  refine ⟨rfl,rfl,?_,exact_cost,emergent_spacetime_with_time _⟩
  have diam : P.horMeasurer.ℓ = 2 * schwarzschildRadius P.pc P.M_bh := by
    change (1:ℝ) = 2 * schwarzschildRadius naturalUnits (1/4)
    rw [schwarzschildRadius_natural]
    norm_num
  have h := measurer_temperature_eq_hawking_kT P.pc P.hM_bh P.horMeasurer rfl rfl diam
  rw [hawkingBath_kT,show P.pc.kB = 1 from rfl,one_mul] at h
  exact (ThermalBath.mk.injEq ..).mpr ⟨rfl,h.symm⟩

#print axioms matched_minimum_spec

/-- Change the resolution by a positive factor. The geometry, pencil,
coupling and stress stay fixed. -/
def retune (H : MeasurerField region) {q : ℝ} (hq : 0 < q) : MeasurerField region :=
  { H with
    ℓ := fun x => q * H.ℓ x
    ℓ_pos := fun x => mul_pos hq (H.ℓ_pos x)
    deltaQ := fun x v => H.deltaQ x v / q
    heat_flux := by
      intro x v hv
      rw [H.heat_flux x v hv]
      field_simp [hq.ne',(H.ℓ_pos x).ne']
    }

theorem retune_price (H : MeasurerField region) {q : ℝ} (hq : 0 < q) (x : X) :
    price ((retune H hq).measurer x) = price (H.measurer x) / q := by
  rw [price,price,bath_kT,bath_kT,measurer_temperature,measurer_temperature]
  change H.ħ * H.c / (2 * Real.pi * (q * H.ℓ x)) * Real.log 2 =
    H.ħ * H.c / (2 * Real.pi * H.ℓ x) * Real.log 2 / q
  ring

theorem retune_fit (H : MeasurerField region) {q : ℝ} (hq : 0 < q) (x : X)
    (k : Fin d → ℝ) (n : ℕ) :
    Fits ((retune H hq).measurer x) k n ↔ Fits (H.measurer x) k n := by
  rw [fixed,fixed,retune_price,div_mul_eq_mul_div]
  exact div_le_div_iff_of_pos_right hq

theorem retune_mass_iff (H : MeasurerField region) {q : ℝ} (hq : 0 < q) (x : X) (M : ℝ) :
    matchedMass ((retune H hq).measurer x) = M ↔
      q = M / matchedMass (H.measurer x) := by
  rw [eq_div_iff (matched_positive _).ne']
  change q * H.ℓ x * H.ħ * H.η / H.c = M ↔ q * (H.ℓ x * H.ħ * H.η / H.c) = M
  ring_nf

def unitData : RadialData (s:=3) (chart minimumScale) where
  A := weak.unitSphereArea
  positive := weak.unitSphereArea_pos
  point := ray
  V := weak.potential
  diff := weak.potential_differentiable
  vac := (exterior minimum_gt_one.le).exterior_static_vacuum
  lap := (exterior minimum_gt_one.le).linearised_ricci00_eq_laplacian
  decay := weak.potential_tendsto_zero

def sharedField := retune (measurements minimumScale) (by norm_num : (0:ℝ) < 4)

theorem shared_probes : FieldTest sharedField (by decide : 3 ≤ 4) :=
  (field_equation _ _).mpr (equation minimumScale)

theorem shared_bath : hawkingBath naturalUnits 1 one_pos = (sharedField.measurer 0).bath := by
  let H := sharedField.measurer 0
  have diam : H.ℓ = 2 * schwarzschildRadius naturalUnits 1 := by
    change (4:ℝ) * 1 = _
    rw [schwarzschildRadius_natural]
    norm_num
  have h := measurer_temperature_eq_hawking_kT naturalUnits one_pos H rfl rfl diam
  rw [hawkingBath_kT,show naturalUnits.kB = 1 from rfl,one_mul] at h
  exact (ThermalBath.mk.injEq ..).mpr ⟨rfl,h.symm⟩

theorem shared_orbit : unitData.boundedOrbit (sharedField.measurer 0).bath := by
  rw [← shared_bath]
  exact ⟨1,one_pos,SpineWitnessCurved.orbit⟩

theorem shared_mass : unitData.massAtOne sharedField = 1 := by
  rw [unitData.orbit_mass sharedField nullVec4_isNull shared_orbit shared_probes
    (t:=1) one_pos SpineWitnessCurved.orbit.1]
  change 1 / (1 * newtonGd 3 (4 * Real.pi) 1 wEta) = 1
  rw [newtonGd_three_eq_newtonG]
  norm_num [newtonG,wEta,jacobsonEta,naturalUnits]

theorem shared_cost :
    (cycleRun (sharedField.measurer 0).bath (leastChannels 3 mK)).totalHeat =
      (sharedField.measurer 0).deltaQ nullVec4 := by
  rw [cycle_price (sharedField.measurer 0)]
  unfold sharedField
  rw [retune_price,div_mul_eq_mul_div,← cycle_price,exact_cost]
  rfl
theorem shared_budget :
    ProbeBudget (sharedField.measurer 0) (by decide : 3 ≤ 4) nullVec4
      (4 * Real.log 2 * measurerPlanckArea (sharedField.measurer 0) * leastChannels 3 mK) := by
  have bal := (finite_balance _ _).mpr (shared_probes 0)
  apply (probe_flow_iff _ _ nullVec4_isNull bal mK).mpr
  refine ⟨_,⟨leastRecorder 3 mK⟩,(fixed _).mpr ?_⟩
  rw [← cycle_price]
  exact shared_cost.le

/-- A common numerical mass and bath, keeping the minimum chart and
the exterior potential. Resolution is chosen to match the diameter. -/
def sharedMinimum (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises :=
  let P := curvedWitness ω
  @completeFromOrbit Plane 3 (chart minimumScale) unitData sharedField 0 nullVec4
    nullVec4_isNull shared_orbit shared_probes naturalUnits 1 one_pos unitBath mCascade
    shared_budget
    P.selfSimilar P.hRe_gt rfl P.flrw P.flrwBalance
    P.cosmicWebMeasure P.instCosmicWebProb P.cosmicWebNeg P.cosmicWebSing P.gwM1 P.hGwM1Lo
    P.hGwM1Hi P.gwM2 P.hGwM2Lo P.hGwM2Hi P.gwMf P.hGwMfLo P.gwChi1 P.hGwChi1Lo P.hGwChi1Hi
    P.gwChi2 P.hGwChi2Lo P.hGwChi2Hi P.gwChif P.hGwChifLo P.hGwChifHi P.gw250114M P.hGw250114M
    P.bellS P.hBellS P.opticalClockV P.hOpticalClockV P.torsionK3 P.hTorsionK3 P.torsionEps
    P.hTorsionEps P.torsionF P.hTorsionFitLo P.hTorsionFitHi P.landauerBath P.landauerProc
    P.landauerBlank P.hLandauerInit P.hLandauerFinal P.hLandauerCeil P.szilardBath P.szilardProc
    P.hSzilardJoint P.hSzilardCeil P.MalamentM₁ P.instTopM₁ P.MalamentM₂ P.instTopM₂ P.malament
    P.hMalamentDist P.omegaLower

theorem shared_minimum_spec (ω : RootNineFourths.ExternalOmegaNineFourths) :
    let P := sharedMinimum ω
    P.M_bh = 1 ∧ P.weakField.sourceMass = P.M_bh ∧
    P.weakField.potential = weak.potential ∧
    P.horMeasurer.ℓ = 2 * schwarzschildRadius P.pc P.M_bh ∧
    hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath ∧
    P.flowChannels = leastChannels 3 mK ∧
    P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull ∧
    P.stepRun.totalHeat = ((measurements minimumScale).measurer 0).deltaQ nullVec4 / 4 ∧
    P.horMeasurer.deltaA P.horNull = ((measurements minimumScale).measurer 0).deltaA nullVec4 ∧
    ((BulkClause P ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause P ∧ ObservationMatchClause P ∧ PerPulseLawsClause) ∧
      RegistrationCore.Schwarzschild.EmergentTimeClause) := by
  intro P
  refine ⟨rfl,shared_mass,rfl,?_,shared_bath,rfl,shared_cost,shared_cost,rfl,
    emergent_spacetime_with_time _⟩
  change (4:ℝ) * 1 = 2 * schwarzschildRadius naturalUnits 1
  rw [schwarzschildRadius_natural]
  norm_num

#print axioms retune_price
#print axioms retune_fit
#print axioms retune_mass_iff
#print axioms shared_mass
#print axioms shared_minimum_spec

section Deposit

/-- A counterfactual endpoint comparison. Assume that all measured flux
becomes mass energy and that the final state is again Schwarzschild
with the same constants. Neither assumption is part of SpinePremises. -/
def depositedArea (P : SpinePremises) :=
  horizonArea P.pc (P.M_bh + P.horMeasurer.deltaQ P.horNull / P.pc.c^2) -
    horizonArea P.pc P.M_bh

theorem measured_ratio (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath) :
    P.horMeasurer.deltaA P.horNull =
      2 * horizonArea P.pc P.M_bh *
        (P.horMeasurer.deltaQ P.horNull / massEnergy P.pc P.M_bh) := by
  have smarr := smarr_half_energy_eq_kT_eta_horizonArea P.pc P.hM_bh
  rw [bath,bath_kT,← P.hHorEta] at smarr
  have pos := mul_pos P.hM_bh (pow_pos P.pc.hc 2)
  have ep : 0 < massEnergy P.pc P.M_bh := pos
  rw [P.horBalanced _ P.hHorNull,← mul_div_assoc,eq_div_iff ep.ne']
  linear_combination 2 * P.horMeasurer.deltaA P.horNull * smarr

theorem flux_floor (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath) :
    1 / 2 < P.horMeasurer.deltaQ P.horNull / massEnergy P.pc P.M_bh := by
  obtain ⟨h,i,j⟩ := viscous_arrow_d3_area_chain_of_premises P
  have lt := h.trans_le (i.trans j)
  rw [measured_ratio P bath] at lt
  exact lt_of_mul_lt_mul_left (by linarith : 2 * horizonArea P.pc P.M_bh * (1/2) <
    2 * horizonArea P.pc P.M_bh * (P.horMeasurer.deltaQ P.horNull /
      massEnergy P.pc P.M_bh)) (by have := horizonArea_pos P.pc P.hM_bh; positivity)

theorem finite_area (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath) :
    depositedArea P = P.horMeasurer.deltaA P.horNull *
      (1 + (P.horMeasurer.deltaQ P.horNull / massEnergy P.pc P.M_bh) / 2) := by
  rw [depositedArea,measured_ratio P bath,horizonArea_eq,horizonArea_eq,massEnergy]
  field_simp [P.pc.hc.ne',P.hM_bh.ne']
  ring

theorem finite_gap (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath) :
    5 / 4 * P.horMeasurer.deltaA P.horNull < depositedArea P := by
  obtain ⟨h,i,j⟩ := viscous_arrow_d3_area_chain_of_premises P
  have pos := (horizonArea_pos P.pc P.hM_bh).trans (h.trans_le (i.trans j))
  rw [finite_area P bath,mul_comm (5/4:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith [flux_floor P bath]) pos

private theorem unit_flux_bound (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath)
    (pc : P.pc = naturalUnits) (mass : P.M_bh = 1)
    (channels : 8976 ≤ P.flowChannels)
    (cost : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull) :
    246 < P.horMeasurer.deltaQ P.horNull / massEnergy P.pc P.M_bh := by
  have n : (8976:ℝ) ≤ P.flowChannels := by exact_mod_cast channels
  rw [← cost,price,← bath,hawkingBath_kT,pc,mass,hawkingTemp_natural,massEnergy]
  change 246 < 1 * (1 / (8 * Real.pi * 1)) * Real.log 2 * P.flowChannels / (1 * 1^2)
  field_simp
  nlinarith [Real.pi_lt_d2,Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_right n (Real.log_pos one_lt_two).le]


/-- The shared example has an exact local ledger. Its flux would be
too large to interpret as a small change of the matched Schwarzschild
mass. The bound uses the certified channel floor, not the exact count. -/
theorem shared_finite_gap (ω : RootNineFourths.ExternalOmegaNineFourths) :
    let P := sharedMinimum ω
    246 * massEnergy P.pc P.M_bh < P.stepRun.totalHeat ∧
    492 * horizonArea P.pc P.M_bh < P.horMeasurer.deltaA P.horNull ∧
    124 * P.horMeasurer.deltaA P.horNull < depositedArea P := by
  let P := sharedMinimum ω
  obtain ⟨mass,_,_,_,bath,count,paid,_⟩ := shared_minimum_spec ω
  have channels : 8976 ≤ P.flowChannels := by
    rw [show P.flowChannels = _ from count]
    exact recorder_floor (leastRecorder 3 mK)
  have cost : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull :=
    (cycle_price P.horMeasurer P.flowChannels).symm.trans paid
  have ratio := unit_flux_bound P bath rfl mass channels cost
  have ep : 0 < massEnergy P.pc P.M_bh := mul_pos P.hM_bh (pow_pos P.pc.hc 2)
  have ap := horizonArea_pos P.pc P.hM_bh
  have area : 492 * horizonArea P.pc P.M_bh < P.horMeasurer.deltaA P.horNull := by
    rw [measured_ratio P bath]
    linarith [mul_lt_mul_of_pos_left ratio ap]
  have pos := lt_trans (mul_pos (by norm_num : (0:ℝ) < 492) ap) area
  refine ⟨((lt_div_iff₀ ep).mp ratio).trans_eq paid.symm,area,?_⟩
  change 124 * P.horMeasurer.deltaA P.horNull < depositedArea P
  rw [finite_area P bath,mul_comm (124:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith) pos

#print axioms measured_ratio
#print axioms flux_floor
#print axioms finite_area
#print axioms finite_gap
#print axioms shared_finite_gap

/-- The equilibrium temperature at the arithmetic midpoint mass gives
the exact energy difference of two Schwarzschild endpoints. This is
a finite difference identity, without a dynamical equilibrium assumption. -/
def intervalHeat (pc : PhysicalConstants) (a b : ℝ) :=
  pc.kB * hawkingTemp pc ((a+b)/2) * jacobsonEta pc *
    (horizonArea pc b - horizonArea pc a)

theorem interval_energy (pc : PhysicalConstants) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    intervalHeat pc a b = massEnergy pc b - massEnergy pc a := by
  rw [intervalHeat,hawkingTemp,jacobsonEta,horizonArea_eq,horizonArea_eq,massEnergy,massEnergy]
  field_simp [pc.hc.ne',pc.hG.ne',pc.hħ.ne',pc.hkB.ne',Real.pi_pos.ne']
  ring

def pathHeat (pc : PhysicalConstants) (m : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, intervalHeat pc (m i) (m (i+1))

theorem path_energy (pc : PhysicalConstants) (m : ℕ → ℝ) (pos : ∀ i, 0 < m i) (n : ℕ) :
    pathHeat pc m n = massEnergy pc (m n) - massEnergy pc (m 0) := by
  unfold pathHeat
  simp_rw [interval_energy pc (pos _) (pos _)]
  exact Finset.sum_range_sub (fun i => massEnergy pc (m i)) n

/-- An area path with one bit of horizon entropy per registration. -/
def bitMass (pc : PhysicalConstants) (M : ℝ) (i : ℕ) :=
  M * Real.sqrt (1 + i * Real.log 2 / (jacobsonEta pc * horizonArea pc M))

theorem bit_positive (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M) (i : ℕ) :
    0 < bitMass pc M i := by
  have := jacobsonEta_pos pc
  have := horizonArea_pos pc hm
  have := Real.log_pos one_lt_two
  unfold bitMass
  positivity

theorem bit_area (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M) (i : ℕ) :
    jacobsonEta pc * (horizonArea pc (bitMass pc M i) - horizonArea pc M) =
      i * Real.log 2 := by
  have eta := jacobsonEta_pos pc
  have area := horizonArea_pos pc hm
  have log := Real.log_pos one_lt_two
  have scale (t : ℝ) : horizonArea pc (M*t) = horizonArea pc M * t^2 := by
    rw [horizonArea_eq,horizonArea_eq]
    ring
  rw [bitMass,scale,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem bit_interval (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M) (i : ℕ) :
    let a := bitMass pc M i
    let b := bitMass pc M (i+1)
    intervalHeat pc a b = pc.kB * hawkingTemp pc ((a+b)/2) * Real.log 2 := by
  intro a b
  rw [intervalHeat,mul_assoc]
  congr 1
  have h := bit_area pc hm (i+1)
  rw [Nat.cast_succ] at h
  unfold a b
  linear_combination h - bit_area pc hm i

/-- At fixed area endpoints the total deposit is independent of the
intermediate partition. Compare with Q priced at the initial bath. -/
theorem path_ratio (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath)
    (m : ℕ → ℝ) (pos : ∀ i, 0 < m i) (n : ℕ) (start : m 0 = P.M_bh)
    (area : horizonArea P.pc (m n) - horizonArea P.pc P.M_bh =
      P.horMeasurer.deltaA P.horNull) :
    (m n + P.M_bh) * pathHeat P.pc m n =
      2 * P.M_bh * P.horMeasurer.deltaQ P.horNull := by
  rw [path_energy P.pc m pos,start,massEnergy,massEnergy]
  rw [measured_ratio P bath,horizonArea_eq,horizonArea_eq,massEnergy] at area
  field_simp [P.pc.hc.ne',P.pc.hG.ne',P.hM_bh.ne',Real.pi_pos.ne'] at area
  nlinarith


theorem path_limit (P : SpinePremises)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath)
    (large : 492 * horizonArea P.pc P.M_bh < P.horMeasurer.deltaA P.horNull)
    (m : ℕ → ℝ) (pos : ∀ i, 0 < m i) (n : ℕ) (start : m 0 = P.M_bh)
    (area : horizonArea P.pc (m n) - horizonArea P.pc P.M_bh =
      P.horMeasurer.deltaA P.horNull) :
    22 * P.M_bh < m n ∧
      23 * pathHeat P.pc m n < 2 * P.horMeasurer.deltaQ P.horNull := by
  have eq := path_ratio P bath m pos n start area
  have final : 22 * P.M_bh < m n := by
    rw [← area,horizonArea_eq,horizonArea_eq] at large
    field_simp [P.pc.hc,P.pc.hG,Real.pi_pos] at large
    nlinarith [pos n,P.hM_bh]
  have pay : 0 < pathHeat P.pc m n := by
    rw [path_energy P.pc m pos,start,massEnergy,massEnergy,sub_pos]
    exact mul_lt_mul_of_pos_right (by linarith [P.hM_bh]) (pow_pos P.pc.hc _)
  refine ⟨final,lt_of_mul_lt_mul_left ?_ P.hM_bh.le⟩
  nlinarith [mul_lt_mul_of_pos_right final pay]

theorem bit_endpoint (P : SpinePremises)
    (cost : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull) :
    horizonArea P.pc (bitMass P.pc P.M_bh P.flowChannels) - horizonArea P.pc P.M_bh =
      P.horMeasurer.deltaA P.horNull := by
  apply mul_left_cancel₀ (jacobsonEta_pos P.pc).ne'
  rw [bit_area P.pc P.hM_bh,← P.hHorEta]
  rw [price,bath_kT,P.horBalanced _ P.hHorNull] at cost
  apply mul_left_cancel₀ (temperature_pos P.horMeasurer).ne'
  linear_combination cost

/-- The area target is attainable by a sequence with exactly one bit
per step. If the original fixed-bath heat is supplied, over 21/23 of
it remains outside the final Schwarzschild mass. -/
theorem shared_path (ω : RootNineFourths.ExternalOmegaNineFourths) :
    let P := sharedMinimum ω
    let m := bitMass P.pc P.M_bh
    let n := P.flowChannels
    m 0 = P.M_bh ∧ (∀ i, 0 < m i) ∧
      (∀ i, intervalHeat P.pc (m i) (m (i+1)) =
        P.pc.kB * hawkingTemp P.pc ((m i + m (i+1))/2) * Real.log 2) ∧
      horizonArea P.pc (m n) - horizonArea P.pc P.M_bh = P.horMeasurer.deltaA P.horNull ∧
      22 * P.M_bh < m n ∧
      21 / 23 * P.stepRun.totalHeat < P.stepRun.totalHeat - pathHeat P.pc m n := by
  intro P m n
  obtain ⟨_,_,_,_,bath,_,paid,_⟩ := shared_minimum_spec ω
  have cost : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull :=
    (cycle_price P.horMeasurer P.flowChannels).symm.trans paid
  have start : m 0 = P.M_bh := by simp [m,bitMass]
  have pos : ∀ i, 0 < m i := bit_positive P.pc P.hM_bh
  have area := bit_endpoint P cost
  obtain ⟨final,limit⟩ := path_limit P bath (shared_finite_gap ω).2.1 m pos n start area
  refine ⟨start,pos,bit_interval P.pc P.hM_bh,area,final,?_⟩
  rw [← show P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull from paid] at limit
  linarith only [limit]

#print axioms interval_energy
#print axioms path_energy
#print axioms bit_area
#print axioms bit_interval
#print axioms path_ratio
#print axioms path_limit
#print axioms bit_endpoint
#print axioms shared_path

section Auxiliary

/-- A fixed charge per request, priced at the initial mass. -/
def chargeAt (pc : PhysicalConstants) (M : ℝ) :=
  pc.kB * hawkingTemp pc M * Real.log 2

/-- The extra energy required at each depth if the mass follows bitMass. -/
def reserveAt (pc : PhysicalConstants) (M : ℝ) (i : ℕ) :=
  chargeAt pc M * i - pathHeat pc (bitMass pc M) i

theorem reserve_strict (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M) :
    StrictMono (reserveAt pc M) := by
  have eta := jacobsonEta_pos pc
  have area := horizonArea_pos pc hm
  have log := Real.log_pos one_lt_two
  have inc : StrictMono (bitMass pc M) := by
    intro i j ij
    unfold bitMass
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
      (add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr ij) log) (mul_pos eta area)) _)) hm
  apply strictMono_nat_of_lt_succ
  intro i
  have start : bitMass pc M 0 = M := by simp [bitMass]
  have mid : M < (bitMass pc M i + bitMass pc M (i+1))/2 := by
    linarith [inc.monotone (Nat.zero_le i),inc (Nat.lt_succ_self i)]
  have heat : intervalHeat pc (bitMass pc M i) (bitMass pc M (i+1)) < chargeAt pc M := by
    rw [bit_interval pc hm,chargeAt]
    apply mul_lt_mul_of_pos_right _ log
    apply mul_lt_mul_of_pos_left _ pc.hkB
    have := pc.hG
    have := pc.hħ
    have := pc.hc
    have := pc.hkB
    unfold hawkingTemp
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left mid (by positivity)) pc.hkB)
  simp only [reserveAt,pathHeat,Finset.sum_range_succ,Nat.cast_succ]
  linarith

/-- Any finite receiver with a fixed energy function realizing every
prefix needs at least L+1 states, even if it stores no tape labels. -/
theorem reserve_capacity (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    {A : Type} [Fintype A] {L : ℕ} (a : Fin (L+1) → A) (E : A → ℝ)
    (balance : ∀ i, pathHeat pc (bitMass pc M) i.val + (E (a i) - E (a 0)) =
      chargeAt pc M * i.val) : L+1 ≤ Fintype.card A := by
  have inj : Function.Injective a := by
    intro i j eq
    apply Fin.ext
    apply (reserve_strict pc hm).injective
    unfold reserveAt
    have h := balance i
    rw [eq] at h
    linarith [balance j]
  simpa using Fintype.card_le_of_injective a inj

variable {L : ℕ}
abbrev Bank (L : ℕ) := Recycling.State 1 1 L × Fin (L+1)

def sync (s : Recycling.State 1 1 L) : Bank L := (s,s.2.2.1)

theorem sync_inj : Function.Injective (sync (L := L)) :=
  fun _ _ h => congrArg Prod.fst h

/- Couple the reserve to the tape depth. Leave unmatched inputs fixed. -/
open scoped Classical in
def depositGate (L : ℕ) : Equiv.Perm (Bank L) :=
  (Recycling.recycle (w := 1) (L := L) (p := 1) one_pos).extendDomain
    (Equiv.ofInjective _ sync_inj)

theorem deposit_sync (s : Recycling.State 1 1 L) :
    depositGate L (sync s) = sync (Recycling.recycle one_pos s) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (Recycling.recycle one_pos)
    (Equiv.ofInjective _ sync_inj) s

def combined (pc : PhysicalConstants) (M : ℝ) (s : Bank L) :=
  (if s.1.2.1 0 then chargeAt pc M else 0) +
    massEnergy pc (bitMass pc M s.1.2.2.1.val) + reserveAt pc M s.2.val

theorem combined_sync (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (s : Recycling.State 1 1 L) :
    combined pc M (sync s) = massEnergy pc M +
      (if s.2.1 0 then chargeAt pc M else 0) + chargeAt pc M * s.2.2.1.val := by
  have start : bitMass pc M 0 = M := by simp [bitMass]
  unfold combined sync
  simp only [reserveAt,path_energy pc _ (bit_positive pc hm),start]
  ring

theorem deposit_conserve (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M) (s : Bank L) :
    combined pc M (depositGate L s) = combined pc M s := by
  classical
  by_cases h : s ∈ Set.range (sync (L := L))
  · obtain ⟨x,rfl⟩ := h
    rw [deposit_sync,combined_sync pc hm,combined_sync pc hm]
    by_cases hx : x ∈ Set.range (Recycling.pair 1)
    · obtain ⟨⟨⟨j,u,v⟩,b⟩,rfl⟩ := hx
      rw [Recycling.recycle_pair]
      cases b <;> simp [Recycling.flipSide,Recycling.pair] <;> ring
    · rw [Recycling.recycle_else one_pos x hx]
  · have fixed : depositGate L s = s :=
      Equiv.Perm.extendDomain_apply_not_subtype (Recycling.recycle one_pos)
        (Equiv.ofInjective _ sync_inj) h
    rw [fixed]

theorem deposit_step (x : Tape 1) (b : Recycling.Bath 1 L) (h : b.1.val < L) :
    let y := depositGate L (sync (Recycling.start 1 x b))
    y.1.1 = (fun _ => false) ∧ y.1.2.1 = (fun _ => false) ∧
      y.1.2.2.1 = y.2 ∧ y.2.val = b.1.val + 1 := by
  rw [deposit_sync]
  obtain ⟨a,c,_⟩ := Recycling.succeeds (p := 1) one_pos x b h
  exact ⟨a,c,rfl,Recycling.advance one_pos x b h⟩

/-- For any supplied word there is a trajectory using the same gate
at every step. Each request brings one charged work bit. -/
theorem deposit_run (xs : ℕ → Tape 1) (L : ℕ) :
    ∃ b : ℕ → Recycling.Bath 1 L,
      (∀ i ≤ L, (b i).1.val = i) ∧
      ∀ i < L, depositGate L (sync (Recycling.start 1 (xs i) (b i))) =
        sync ((fun _ => false),(fun _ => false),b (i+1)) := by
  let next (i : ℕ) (b : Recycling.Bath 1 L) :=
    (Recycling.recycle (p := 1) one_pos (Recycling.start 1 (xs i) b)).2.2
  let b : ℕ → Recycling.Bath 1 L :=
    Nat.rec ⟨0,fun j => Fin.elim0 j⟩ next
  have depth (i : ℕ) (hi : i ≤ L) : (b i).1.val = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have d := ih (by omega)
      exact (Recycling.advance (p := 1) one_pos (xs i) (b i) (by omega)).trans
        (congrArg Nat.succ d)
  refine ⟨b,depth,?_⟩
  intro i hi
  rw [deposit_sync]
  have d := depth i hi.le
  obtain ⟨a,c,_⟩ := Recycling.succeeds (p := 1) one_pos (xs i) (b i) (by omega)
  exact congrArg sync (Prod.ext a (Prod.ext c rfl))

theorem reserve_realizes (pc : PhysicalConstants) (M : ℝ) (i : Fin (L+1)) :
    pathHeat pc (bitMass pc M) i.val +
      (reserveAt pc M i.val - reserveAt pc M 0) = chargeAt pc M * i.val := by
  have z : reserveAt pc M 0 = 0 := by simp [reserveAt,pathHeat]
  rw [z,reserveAt]
  ring

theorem shared_store (ω : RootNineFourths.ExternalOmegaNineFourths) :
    let P := sharedMinimum ω
    let n := P.flowChannels
    let E := reserveAt P.pc P.M_bh
    StrictMono E ∧ E 0 = 0 ∧
      pathHeat P.pc (bitMass P.pc P.M_bh) n + E n = P.stepRun.totalHeat ∧
      21 / 23 * P.stepRun.totalHeat < E n := by
  intro P n E
  obtain ⟨_,_,_,_,bath,_,_,_⟩ := shared_minimum_spec ω
  have eq : chargeAt P.pc P.M_bh = price P.horMeasurer := by
    rw [price,← bath,hawkingBath_kT]
    rfl
  have pay : chargeAt P.pc P.M_bh * n = P.stepRun.totalHeat := by
    rw [eq]
    exact (cycle_price P.horMeasurer P.flowChannels).symm
  refine ⟨reserve_strict P.pc P.hM_bh,by simp [E,reserveAt,pathHeat],?_⟩
  unfold E reserveAt
  rw [pay]
  exact ⟨by ring,(shared_path ω).2.2.2.2.2⟩

#print axioms reserve_strict
#print axioms reserve_capacity
#print axioms deposit_conserve
#print axioms deposit_step
#print axioms deposit_run
#print axioms reserve_realizes
#print axioms shared_store

section DepthEnergy

/-- R may depend on the entire tape history. Only the mass term is
specified as a function of depth. Energies are relative to the initial mass. -/
def tapeHeat (pc : PhysicalConstants) (M : ℝ) (R : Recycling.Bath 1 L → ℝ)
    (b : Recycling.Bath 1 L) :=
  pathHeat pc (bitMass pc M) b.1.val + R b

def tapeTotal (pc : PhysicalConstants) (M : ℝ) (R : Recycling.Bath 1 L → ℝ)
    (s : Recycling.State 1 1 L) :=
  (if s.2.1 0 then chargeAt pc M else 0) + tapeHeat pc M R s.2.2

/-- Conservation for the existing gate determines the whole reserve
function up to a common energy offset, even on different payloads. -/
theorem tape_rigidity (pc : PhysicalConstants) (M : ℝ) (R : Recycling.Bath 1 L → ℝ) :
    (∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s) ↔
      ∃ c : ℝ, ∀ b, R b = c + reserveAt pc M b.1.val := by
  constructor
  · intro conserve
    let empty : Recycling.Bath 1 L := ⟨0,fun _ _ => false⟩
    refine ⟨tapeHeat pc M R empty,?_⟩
    have grow (j : ℕ) (hj : j < L+1) (v : Fin j → Tape 1) :
        tapeHeat pc M R ⟨⟨j,hj⟩,v⟩ = tapeHeat pc M R empty + chargeAt pc M * j := by
      induction j with
      | zero =>
        have e : (⟨⟨0,hj⟩,v⟩ : Recycling.Bath 1 L) = empty := by
          unfold empty
          congr 1
          exact Subsingleton.elim _ _
        rw [e]
        simp
      | succ j ih =>
        let a : Recycling.PairIndex 1 L := ⟨⟨j,by omega⟩,v 0,Fin.tail v⟩
        have h := conserve (Recycling.pair 1 (a,false))
        rw [Recycling.recycle_pair] at h
        simp [tapeTotal,Recycling.pair,Recycling.flipSide,a] at h
        rw [Nat.cast_succ]
        have prev := ih (by omega) (Fin.tail v)
        change tapeHeat pc M R ⟨⟨j+1,hj⟩,Fin.cons (v 0) (Fin.tail v)⟩ =
          chargeAt pc M + tapeHeat pc M R ⟨⟨j,by omega⟩,Fin.tail v⟩ at h
        have ev : (Fin.cons (v 0) (Fin.tail v) : Fin (j+1) → Tape 1) = v := by
          funext i
          cases i using Fin.cases <;> simp [Fin.tail]
        rw [ev] at h
        rw [h,prev]
        ring
    rintro ⟨⟨j,hj⟩,v⟩
    have h := grow j hj v
    unfold reserveAt
    unfold tapeHeat at *
    linarith
  · rintro ⟨c,h⟩ s
    by_cases hx : s ∈ Set.range (Recycling.pair 1)
    · obtain ⟨⟨⟨j,u,v⟩,b⟩,rfl⟩ := hx
      rw [Recycling.recycle_pair]
      cases b <;> simp [Recycling.flipSide,Recycling.pair,tapeTotal,tapeHeat,h,reserveAt] <;> ring
    · rw [Recycling.recycle_else one_pos s hx]

/-- At the initial Hawking temperature the combined tape energy
gives exactly the recycling law, including a common energy offset. -/
theorem tape_gibbs (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)
    (b : Recycling.Bath 1 L) :
    (gibbs (hawkingBath pc M hm) (tapeHeat pc M R)).prob b =
      (gibbs center.bath Recycling.level).prob b := by
  obtain ⟨c,h⟩ := (tape_rigidity pc M R).mp conserve
  let T := hawkingBath pc M hm
  have eq : chargeAt pc M = T.kT * Real.log 2 := by
    unfold T
    rw [hawkingBath_kT]
    rfl
  have factor (a : Recycling.Bath 1 L) :
      boltzmann T (tapeHeat pc M R) a =
        Real.exp (-c / T.kT) * boltzmann center.bath Recycling.level a := by
    rw [boltzmann,boltzmann,← Real.exp_add,tapeHeat,h,reserveAt,eq,Recycling.level,price]
    congr 1
    have := T.kT_pos
    have := center.bath.kT_pos
    field_simp
    ring
  change boltzmann T _ b / partition T _ = boltzmann _ _ b / partition _ _
  unfold partition
  simp_rw [factor]
  rw [← Finset.mul_sum,mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Gibbs preparation at the initial temperature samples all tape
depths, whereas the nominal mass path starts at depth zero. -/
theorem tape_survival (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)
    (xs : List (Tape 1)) :
    (∑ b : Recycling.Bath 1 L,
      if (Recycling.reuse (Recycling.recycle (p := 1) one_pos) xs b).isSome
      then (gibbs (hawkingBath pc M hm) (tapeHeat pc M R)).prob b else 0) =
      ((L+1-xs.length : ℕ) : ℝ) / (L+1 : ℕ) := by
  simp_rw [tape_gibbs pc hm R conserve]
  exact Recycling.survival (p := 1) one_pos xs L

theorem tape_conserve (pc : PhysicalConstants) (M : ℝ) (s : Recycling.State 1 1 L) :
    let E := tapeTotal pc M (fun b : Recycling.Bath 1 L => reserveAt pc M b.1.val)
    E (Recycling.recycle one_pos s) = E s :=
  (tape_rigidity pc M _).mpr ⟨0,fun _ => (zero_add _).symm⟩ s

#print axioms tape_rigidity
#print axioms tape_gibbs
#print axioms tape_survival
#print axioms tape_conserve

theorem shared_full_tape (ω : RootNineFourths.ExternalOmegaNineFourths)
    (xs : List (Tape 1)) (full : xs.length = (sharedMinimum ω).flowChannels) :
    let P := sharedMinimum ω
    let n := P.flowChannels
    let R := fun b : Recycling.Bath 1 n => reserveAt P.pc P.M_bh b.1.val
    (∑ b : Recycling.Bath 1 n,
      if (Recycling.reuse (Recycling.recycle (p := 1) one_pos) xs b).isSome
      then (gibbs P.horMeasurer.bath (tapeHeat P.pc P.M_bh R)).prob b else 0) =
      1 / (n+1 : ℕ) := by
  intro P n R
  obtain ⟨_,_,_,_,bath,_⟩ := shared_minimum_spec ω
  rw [← bath,tape_survival P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)]
  rw [show xs.length = n from full,show n+1-n = 1 by omega,Nat.cast_one]

#print axioms shared_full_tape

section Preparation

open Unification.GibbsClausius

def emptyTape (L : ℕ) : Recycling.Bath 1 L := ⟨0,fun _ _ => false⟩

abbrev Payload (n : ℕ) := Fin n → Tape 1

variable {n : ℕ}

theorem run_exists (h : n ≤ L) (x : Payload n) :
    ∃ b, Recycling.reuse (Recycling.recycle (p := 1) one_pos)
      (List.ofFn x) (emptyTape L) = some b := by
  apply Option.isSome_iff_exists.mp
  rw [Recycling.reuse_iff]
  simpa [emptyTape] using h

def runTape (h : n ≤ L) (x : Payload n) := (run_exists h x).choose

theorem run_injective (h : n ≤ L) : Function.Injective (runTape h) := by
  intro x y eq
  have a := (run_exists h x).choose_spec
  change _ = some (runTape h x) at a
  rw [eq] at a
  exact List.ofFn_injective (Recycling.history _ _ _ (by simp) _ _ _ a
    (run_exists h y).choose_spec).1

theorem run_energy (h : n ≤ L) (q : ProbDist (Payload n)) :
    stateEnergy (pushDist (runTape h) q) Recycling.level = n * price center := by
  unfold stateEnergy
  rw [sum_pushDist_mul]
  have e (x : Payload n) : Recycling.level (runTape h x) = n * price center := by
    have d := Recycling.deposit (p := 1) one_pos _ _ _ (run_exists h x).choose_spec
    simpa [runTape,emptyTape,Recycling.level] using d
  simp_rw [e]
  rw [← Finset.sum_mul,q.sum_eq_one,one_mul]

/-- Excess free energy above Gibbs for a tape prepared empty and then
loaded by the reversible gate. The word can have correlated bits. -/
theorem run_free_energy (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)
    (h : n ≤ L) (q : ProbDist (Payload n)) :
    let T := hawkingBath pc M hm
    let E := tapeHeat pc M R
    FeedbackBound.noneqFreeEnergy T E (pushDist (runTape h) q) - freeEnergy T E =
      T.kT * (Real.log (L+1 : ℕ) + (n * Real.log 2 - shannonEntropy q)) := by
  intro T E
  let p := pushDist (runTape h) q
  have ent : shannonEntropy p = shannonEntropy q :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr (run_injective h).injOn
  have div : FeedbackBound.klDiv p (gibbs T E) =
      -shannonEntropy p + stateEnergy p Recycling.level / center.bath.kT +
        Real.log (partition center.bath (Recycling.level (w := 1) (L := L))) := by
    change GibbsClausius.klDiv p (gibbs T E).prob = _
    rw [show (gibbs T E).prob = (gibbs center.bath Recycling.level).prob from
      funext (tape_gibbs pc hm R conserve)]
    exact klDiv_gibbs _ _
  rw [FeedbackBound.noneqFreeEnergy_eq_freeEnergy_add_klDiv,add_sub_cancel_left]
  change T.kT * FeedbackBound.klDiv p _ = _
  rw [div,ent,Recycling.partition_size,show stateEnergy p Recycling.level = _ from run_energy h q,price]
  have := center.bath.kT_pos
  field_simp
  ring

theorem uniform_run_free_energy (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)
    (h : n ≤ L) :
    let T := hawkingBath pc M hm
    let E := tapeHeat pc M R
    FeedbackBound.noneqFreeEnergy T E (pushDist (runTape h) ProbDist.uniform) - freeEnergy T E =
      T.kT * Real.log (L+1 : ℕ) := by
  have eq : shannonEntropy (ProbDist.uniform : ProbDist (Payload n)) = n * Real.log 2 := by
    rw [shannonEntropy_uniform]
    simp [Payload,Tape,Real.log_pow]
  simpa only [eq,sub_self,add_zero] using run_free_energy pc hm R conserve h ProbDist.uniform

/-- Work supplied equals energy gained plus heat sent to the bath.
This contract permits every Clausius-compatible transition. -/
def CanPrepare (T : ThermalBath) (E : Recycling.Bath 1 L → ℝ)
    (q : ProbDist (Recycling.Bath 1 L)) (W : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := Recycling.Bath 1 L) T,
    d.initial = gibbs T E ∧ d.final = q ∧
    W = FeedbackBound.meanEnergy d.final E - FeedbackBound.meanEnergy d.initial E + d.heat

theorem prepare_iff (T : ThermalBath) (E : Recycling.Bath 1 L → ℝ)
    (q : ProbDist (Recycling.Bath 1 L)) (W : ℝ) :
    CanPrepare T E q W ↔ FeedbackBound.noneqFreeEnergy T E q - freeEnergy T E ≤ W := by
  rw [← FeedbackBound.noneqFreeEnergy_gibbs]
  unfold FeedbackBound.noneqFreeEnergy
  constructor
  · rintro ⟨d,a,b,w⟩
    have le := heat_ge_of_second_law d
    rw [a,b] at le w
    linarith
  · intro le
    let Q := W - (FeedbackBound.meanEnergy q E - FeedbackBound.meanEnergy (gibbs T E) E)
    have ok : T.kT * (shannonEntropy (gibbs T E) - shannonEntropy q) ≤ Q := by
      unfold Q
      linarith
    refine ⟨⟨_,_,Q,second_law_of_heat_ge_entropy_drop _ _ ok⟩,rfl,rfl,?_⟩
    dsimp [Q]
    ring

/-- At n=0 this is empty preparation. At n=L it prices a uniform
full tape directly from equilibrium, without a prescribed writing path. -/
theorem prepare_uniform_iff (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)
    (h : n ≤ L) (W : ℝ) :
    let T := hawkingBath pc M hm
    CanPrepare T (tapeHeat pc M R) (pushDist (runTape h) ProbDist.uniform) W ↔
      T.kT * Real.log (L+1 : ℕ) ≤ W := by
  intro T
  rw [prepare_iff,uniform_run_free_energy pc hm R conserve h]

#print axioms run_free_energy
#print axioms uniform_run_free_energy
#print axioms prepare_iff
#print axioms prepare_uniform_iff

theorem shared_preparation (ω : RootNineFourths.ExternalOmegaNineFourths) (W : ℝ) :
    let P := sharedMinimum ω
    let N := P.flowChannels
    let T := P.horMeasurer.bath
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    let cost := T.kT * Real.log (N+1 : ℕ)
    (CanPrepare T (tapeHeat P.pc P.M_bh R)
      (pushDist (runTape (Nat.zero_le N)) ProbDist.uniform) W ↔ cost ≤ W) ∧
    P.horMeasurer.deltaQ P.horNull + 13 * price P.horMeasurer < P.stepRun.totalHeat + cost := by
  intro P N T R cost
  obtain ⟨_,_,_,_,bath,count,paid,_⟩ := shared_minimum_spec ω
  constructor
  · have eq := prepare_uniform_iff P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)
      (Nat.zero_le N) W
    have e : hawkingBath P.pc P.M_bh P.hM_bh = T := bath
    simpa only [e] using eq
  · have channels : 8976 ≤ N := by
      rw [show N = _ from count]
      exact recorder_floor (leastRecorder 3 mK)
    have lt : (2:ℝ)^13 < ((N+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2^13 < N+1 by omega)
    have log := Real.log_lt_log (by positivity) lt
    rw [Real.log_pow] at log
    norm_num at log
    rw [show P.stepRun.totalHeat = P.horMeasurer.deltaQ P.horNull from paid,price,add_lt_add_iff_left]
    unfold cost T
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [mul_lt_mul_of_pos_left log P.horMeasurer.bath.kT_pos]

#print axioms shared_preparation

section Return

variable (h : n ≤ L) (hn : 0 < n)

theorem run_level (x : Payload n) :
    Recycling.level (runTape h x) = Recycling.level (emptyTape L) + price center * n := by
  have d := Recycling.deposit (p := 1) one_pos _ _ _ (run_exists h x).choose_spec
  simpa [runTape,mul_comm] using d

include hn in
theorem run_nonempty (x : Payload n) : runTape h x ≠ emptyTape L := by
  intro eq
  have d := run_level h x
  rw [eq] at d
  linarith [mul_pos (price_pos center) (Nat.cast_pos.mpr hn : (0:ℝ) < n)]

/- A fixed-length loaded tape goes to empty. Empty resamples a
uniform word of the same length. All other states are fixed. -/
open scoped Classical in
def returnLaw (b : Recycling.Bath 1 L) (h : n ≤ L) :=
  if b = emptyTape L then pushDist (runTape h) ProbDist.uniform
  else if b ∈ Set.range (runTape h) then ProbDist.pointMass (emptyTape L)
  else ProbDist.pointMass b

include hn in
theorem return_loaded (x : Payload n) :
    returnLaw (runTape h x) h = ProbDist.pointMass (emptyTape L) := by
  simp [returnLaw,run_nonempty h hn x]

theorem return_empty :
    returnLaw (emptyTape L) h = pushDist (runTape h) ProbDist.uniform := by
  simp [returnLaw]

include hn in
theorem return_balance (a b : Recycling.Bath 1 L) :
    let g := gibbs center.bath (Recycling.level (w := 1) (L := L))
    g.prob a * (returnLaw a h).prob b = g.prob b * (returnLaw b h).prob a := by
  classical
  intro g
  have edge (y : Recycling.Bath 1 L) :
      g.prob (emptyTape L) * (returnLaw (emptyTape L) h).prob y =
      g.prob y * (returnLaw y h).prob (emptyTape L) := by
    by_cases e : y = emptyTape L
    · rw [e]
    rw [return_empty,pushDist_prob]
    by_cases r : y ∈ Set.range (runTape h)
    · obtain ⟨x,rfl⟩ := r
      have singleton : Finset.univ.filter (fun z => runTape h z = runTape h x) = {x} := by
        ext z
        simp [(run_injective h).eq_iff]
      rw [singleton,Finset.sum_singleton,return_loaded h hn]
      have ratio : g.prob (runTape h x) = g.prob (emptyTape L) / (2:ℝ)^n :=
        shifted_mass n Recycling.level _ _ (run_level h x)
      rw [ratio]
      simp [ProbDist.uniform,ProbDist.pointMass,Payload,Tape,div_eq_mul_inv]
    · have none : ∀ x, runTape h x ≠ y := fun x eq => r ⟨x,eq⟩
      simp [none,returnLaw,e,r,ProbDist.pointMass,Ne.symm e]
  by_cases ea : a = emptyTape L
  · rw [ea]; exact edge b
  by_cases eb : b = emptyTape L
  · rw [eb]; exact (edge a).symm
  by_cases ab : a = b
  · rw [ab]
  simp only [returnLaw,ea,eb,↓reduceIte]
  split_ifs <;> simp [ProbDist.pointMass,ea,eb,ab,Ne.symm ab]

variable (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)

include conserve hn in
theorem return_protocol :
    ∃ P : Protocol (Recycling.Bath 1 L) (hawkingBath pc M hm) 1,
      (∀ i, P.energy i = tapeHeat pc M R) ∧
      (∀ x, P.kernel 0 (runTape h x) = ProbDist.pointMass (emptyTape L)) ∧
      P.kernel 0 (emptyTape L) = pushDist (runTape h) ProbDist.uniform := by
  refine ⟨⟨fun _ => tapeHeat pc M R,fun _ b => returnLaw b h,?_⟩,
    fun _ => rfl,return_loaded h hn,return_empty h⟩
  intro i x y
  simp only [tape_gibbs pc hm R conserve]
  exact return_balance h hn x y

include conserve hm in
theorem return_drop (x : Payload n) :
    tapeHeat pc M R (runTape h x) - tapeHeat pc M R (emptyTape L) =
      (hawkingBath pc M hm).kT * Real.log 2 * n := by
  obtain ⟨c,r⟩ := (tape_rigidity pc M R).mp conserve
  have depth : (runTape h x).1.val = n := by
    have d := run_level h x
    apply Nat.cast_injective (R := ℝ)
    apply mul_left_cancel₀ (price_pos center).ne'
    simpa [Recycling.level,emptyTape] using d
  simp only [tapeHeat,r,reserveAt,depth,emptyTape,Fin.val_zero,Nat.cast_zero,chargeAt,hawkingBath_kT]
  ring

/- Exact return for a whole depth exhausts the reverse probability
from empty. The same kernel cannot also return a different depth. -/
include conserve in
theorem return_depth_unique (P : Protocol (Recycling.Bath 1 L) (hawkingBath pc M hm) 1)
    (energy : P.energy 0 = tapeHeat pc M R)
    (all : ∀ x, (P.kernel 0 (runTape h x)).prob (emptyTape L) = 1)
    {m : ℕ} (k : m ≤ L) (y : Payload m)
    (other : 0 < (P.kernel 0 (runTape k y)).prob (emptyTape L)) : m = n := by
  classical
  let p := P.kernel 0 (emptyTape L)
  let g := gibbs center.bath (Recycling.level (w := 1) (L := L))
  have bal (b : Recycling.Bath 1 L) :
      g.prob (emptyTape L) * p.prob b = g.prob b * (P.kernel 0 b).prob (emptyTape L) := by
    have d := P.detailedBalance 0 (emptyTape L) b
    rw [show (0 : Fin 1).castSucc = 0 by rfl,energy,tape_gibbs pc hm R conserve,
      tape_gibbs pc hm R conserve] at d
    exact d
  have pos (b) : 0 < g.prob b := FeedbackBound.gibbs_prob_pos _ _ _
  have each (x : Payload n) : p.prob (runTape h x) = ((2:ℝ)^n)⁻¹ := by
    apply mul_left_cancel₀ (pos (emptyTape L)).ne'
    rw [bal,all,mul_one,← div_eq_mul_inv]
    exact shifted_mass n Recycling.level _ _ (run_level h x)
  let S := Finset.univ.image (runTape h)
  have total : ∑ b ∈ S, p.prob b = 1 := by
    unfold S
    rw [Finset.sum_image (run_injective h).injOn]
    simp [each,Payload,Tape]
  have mem : runTape k y ∈ S := by
    by_contra miss
    have add := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (insert (runTape k y) S)) (f := p.prob) (fun b _ _ => p.nonneg b)
    rw [Finset.sum_insert miss,total,p.sum_eq_one] at add
    have plus := mul_pos (pos (runTape k y)) other
    rw [← bal] at plus
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (pos _).le
      (show p.prob (runTape k y) ≤ 0 by linarith))) plus
  obtain ⟨x,_,eq⟩ := Finset.mem_image.mp mem
  have a := run_level h x
  rw [eq,run_level k y] at a
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (price_pos center).ne' (add_left_cancel a))

include conserve hn hm in
theorem finite_return_limit {A : Type} [Fintype A] [Nonempty A] (E : A → ℝ)
    (U : Equiv.Perm (Recycling.Bath 1 L × A))
    (law : ∀ s, tapeHeat pc M R (U s).1 + E (U s).2 = tapeHeat pc M R s.1 + E s.2)
    (x : Payload n) :
    (∑ a : A, if (U (runTape h x,a)).1 = emptyTape L then
      (gibbs (hawkingBath pc M hm) E).prob a else 0) < 1 := by
  obtain ⟨a,_,maxE⟩ := Finset.exists_max_image Finset.univ E Finset.univ_nonempty
  have miss : (U (runTape h x,a)).1 ≠ emptyTape L := by
    intro eq
    have d := law (runTape h x,a)
    rw [eq] at d
    have pos := mul_pos (mul_pos (hawkingBath pc M hm).kT_pos (Real.log_pos one_lt_two))
      (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    have drop := return_drop h pc hm R conserve x
    have cap := maxE (U (runTape h x,a)).2 (Finset.mem_univ _)
    dsimp only at d
    linarith
  let g := gibbs (hawkingBath pc M hm) E
  refine lt_of_lt_of_eq (Finset.sum_lt_sum ?_ ?_) g.sum_eq_one
  · intro b _
    split
    · exact le_rfl
    · exact g.nonneg _
  · refine ⟨a,Finset.mem_univ _,?_⟩
    rw [ite_eq_right miss]
    exact FeedbackBound.gibbs_prob_pos _ _ _

#print axioms return_protocol
#print axioms return_drop
#print axioms return_depth_unique
#print axioms finite_return_limit

end Return

theorem shared_return (ω : RootNineFourths.ExternalOmegaNineFourths) :
    let P := sharedMinimum ω
    let N := P.flowChannels
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    let h : N ≤ N := le_rfl
    ∃ U : Protocol (Recycling.Bath 1 N) P.horMeasurer.bath 1,
      (∀ i, U.energy i = tapeHeat P.pc P.M_bh R) ∧
      ∀ x, U.kernel 0 (runTape h x) = ProbDist.pointMass (emptyTape N) ∧
        U.energy 0 (runTape h x) - U.energy 1 (emptyTape N) = P.horMeasurer.deltaQ P.horNull := by
  intro P N R h
  obtain ⟨_,_,_,_,bath,count,paid,_⟩ := shared_minimum_spec ω
  have pos : 0 < N := by
    rw [show N = _ from count]
    exact lt_of_lt_of_le (by decide : 0 < 8976) (recorder_floor (leastRecorder 3 mK))
  have e : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath := bath
  have law := return_protocol h pos P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)
  rw [e] at law
  obtain ⟨U,energy,reset,_⟩ := law
  refine ⟨U,energy,fun x => ⟨reset x,?_⟩⟩
  rw [energy,energy,return_drop h P.pc P.hM_bh R (tape_conserve P.pc P.M_bh),e]
  exact (cycle_price P.horMeasurer P.flowChannels).symm.trans paid

#print axioms shared_return

section MixedDepth

/-- A requested lower bound at every tape state, including the
probability of staying empty. Payloads may have different targets. -/
def SupportsReturn (T : ThermalBath) (E r : Recycling.Bath 1 L → ℝ) :=
  ∃ P : Protocol (Recycling.Bath 1 L) T 1, (∀ i, P.energy i = E) ∧
    ∀ b, r b ≤ (P.kernel 0 b).prob (emptyTape L)

variable (pc : PhysicalConstants) {M : ℝ} (hm : 0 < M)
    (R : Recycling.Bath 1 L → ℝ)
    (conserve : ∀ s, tapeTotal pc M R (Recycling.recycle one_pos s) = tapeTotal pc M R s)

include conserve in
theorem return_budget (r : Recycling.Bath 1 L → ℝ) (lo : ∀ b, 0 ≤ r b) (hi : ∀ b, r b ≤ 1) :
    SupportsReturn (hawkingBath pc M hm) (tapeHeat pc M R) r ↔
      (∑ b, r b / (2:ℝ)^b.1.val) ≤ 1 := by
  classical
  let T := hawkingBath pc M hm
  let E := tapeHeat pc M R
  let g := gibbs T E
  let z := emptyTape L
  let w := fun b : Recycling.Bath 1 L => r b / (2:ℝ)^b.1.val
  have pos : 0 < g.prob z := FeedbackBound.gibbs_prob_pos _ _ _
  have flux (b) : g.prob z * w b = g.prob b * r b := by
    have ratio : g.prob b = g.prob z / (2:ℝ)^b.1.val := by
      unfold g T E
      rw [tape_gibbs pc hm R conserve,tape_gibbs pc hm R conserve]
      apply shifted_mass
      simp [z,emptyTape,Recycling.level]
    rw [ratio]
    unfold w
    ring
  constructor
  · rintro ⟨P,e,ok⟩
    refine le_trans (Finset.sum_le_sum ?_) (P.kernel 0 z).sum_eq_one.le
    intro b _
    apply le_of_mul_le_mul_left _ pos
    change g.prob z * w b ≤ _
    rw [flux]
    have bal := P.detailedBalance 0 z b
    rw [e] at bal
    exact (mul_le_mul_of_nonneg_left (ok b) (g.nonneg b)).trans_eq bal.symm
  · intro budget
    let slack := 1 - ∑ b, w b
    have sp : 0 ≤ slack := sub_nonneg.mpr budget
    let back : ProbDist (Recycling.Bath 1 L) := {
      prob := fun b => w b + if b = z then slack else 0
      nonneg := fun b => add_nonneg (div_nonneg (lo b) (by positivity))
        (ite_nonneg sp le_rfl)
      sum_eq_one := by rw [Finset.sum_add_distrib]; simp [slack] }
    let step (b : Recycling.Bath 1 L) : ProbDist (Recycling.Bath 1 L) := {
      prob := fun a => (if a = z then r b else 0) + if a = b then 1-r b else 0
      nonneg := fun _ => add_nonneg (ite_nonneg (lo b) le_rfl)
        (ite_nonneg (sub_nonneg.mpr (hi b)) le_rfl)
      sum_eq_one := by rw [Finset.sum_add_distrib]; simp }
    let K := fun b => if b = z then back else step b
    have edge (b) : g.prob z * (K z).prob b = g.prob b * (K b).prob z := by
      by_cases eq : b = z
      · rw [eq]
      simpa [K,eq,Ne.symm eq,back,step] using flux b
    have bal (a b) : g.prob a * (K a).prob b = g.prob b * (K b).prob a := by
      by_cases ea : a = z
      · rw [ea]; exact edge b
      by_cases eb : b = z
      · rw [eb]; exact (edge a).symm
      by_cases ab : a = b
      · rw [ab]
      simp [K,ea,eb,ab,Ne.symm ab,step]
    refine ⟨⟨fun _ => E,fun _ => K,fun _ => bal⟩,fun _ => rfl,?_⟩
    intro b
    change r b ≤ (K b).prob z
    by_cases eq : b = z
    · subst b
      have wz : w z = r z := by simp [w,z,emptyTape]
      simpa [K,back,wz] using sp
    · simp [K,eq,Ne.symm eq,step]

include conserve in
theorem depth_budget (p : Fin (L+1) → ℝ) (lo : ∀ j, 0 ≤ p j) (hi : ∀ j, p j ≤ 1) :
    SupportsReturn (hawkingBath pc M hm) (tapeHeat pc M R) (fun b => p b.1) ↔
      ∑ j, p j ≤ 1 := by
  rw [return_budget pc hm R conserve _ (fun b => lo b.1) (fun b => hi b.1),Fintype.sum_sigma]
  have term (j : Fin (L+1)) :
      (∑ _ : Fin j.val → Tape 1, p j / (2:ℝ)^j.val) = p j := by
    simp [Tape]
    field_simp
  simp only [term]

/- A single protocol may target a sparse family across many depths.
The support test depends on the selected words and their lengths. -/
include conserve in
theorem code_budget (S : Finset (Recycling.Bath 1 L)) :
    SupportsReturn (hawkingBath pc M hm) (tapeHeat pc M R)
      (fun b => if b ∈ S then 1 else 0) ↔
      (∑ b ∈ S, ((2:ℝ)^b.1.val)⁻¹) ≤ 1 := by
  rw [return_budget pc hm R conserve _ (by intro b; split <;> norm_num)
    (by intro b; split <;> norm_num)]
  simp [ite_div]

variable {C : Type} [DecidableEq C]

/-- Only positive depths request recovery. A setting selects one
kernel, with the same guarantee for all payloads assigned to it. -/
def Controlled (T : ThermalBath) (E : Recycling.Bath 1 L → ℝ)
    (label : Fin L → C) (p : ℝ) :=
  ∀ c, SupportsReturn T E (fun b => Fin.cases 0
    (fun j => if label j = c then p else 0) b.1)

include conserve in
theorem control_budget (label : Fin L → C) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    Controlled (hawkingBath pc M hm) (tapeHeat pc M R) label p ↔
      ∀ c, ((Finset.univ.filter fun j => label j = c).card : ℝ) * p ≤ 1 := by
  unfold Controlled
  apply forall_congr'
  intro c
  let f : Fin (L+1) → ℝ := Fin.cases 0 (fun j => if label j = c then p else 0)
  have a : ∀ i, 0 ≤ f i := by
    intro i
    cases i using Fin.cases <;> simp [f]
    split <;> first | exact lo | exact le_rfl
  have b : ∀ i, f i ≤ 1 := by
    intro i
    cases i using Fin.cases <;> simp [f]
    split <;> first | exact hi | exact zero_le_one
  rw [depth_budget pc hm R conserve f a b,Fin.sum_univ_succ]
  simp [f,← Finset.sum_filter]

include conserve in
theorem exact_control (label : Fin L → C) :
    Controlled (hawkingBath pc M hm) (tapeHeat pc M R) label 1 ↔ Function.Injective label := by
  rw [control_budget pc hm R conserve label zero_le_one le_rfl]
  simp only [mul_one,Nat.cast_le_one,Finset.card_le_one,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · intro ok i j eq
    exact ok (label j) i eq j rfl
  · intro inj c i hi j hj
    exact inj (hi.trans hj.symm)

#print axioms return_budget
#print axioms depth_budget
#print axioms code_budget
#print axioms control_budget
#print axioms exact_control

/-- If every positive prefix of the shared run can request exact
recovery for every payload, a binary controller needs at least 14 bits.
This does not require the fixed-length shared run to support early stops. -/
theorem shared_control_bits (ω : RootNineFourths.ExternalOmegaNineFourths)
    (k : ℕ) (label : Fin (sharedMinimum ω).flowChannels → Tape k) :
    let P := sharedMinimum ω
    let N := P.flowChannels
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    Controlled P.horMeasurer.bath (tapeHeat P.pc P.M_bh R) label 1 → 14 ≤ k := by
  intro P N R ok
  obtain ⟨_,_,_,_,bath,count,_⟩ := shared_minimum_spec ω
  have channels : 8976 ≤ N := by
    rw [show N = _ from count]
    exact recorder_floor (leastRecorder 3 mK)
  have e : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath := bath
  rw [← e,exact_control P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)] at ok
  have size : N ≤ 2^k := by
    simpa [N,P,Tape] using Fintype.card_le_of_injective label ok
  by_contra! small
  have bound : 2^k ≤ (2:ℕ)^13 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms shared_control_bits

end MixedDepth

section Trigger

open SpineFlowSignal MeasureTheory
open scoped ENNReal

/-- Every word occurs at every first-trigger index with positive
probability, even if the allowed observation error depends on the word. -/
theorem trigger_support (P : SpinePremises) {T : Word P × ℝ → ℕ}
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) (w : Word P) (t : ℕ) :
    0 < source P {i | i.1 = w ∧ T i = t} := by
  let u : ℝ := (2^t : ℝ)⁻¹
  have up : 0 < u := by unfold u; positivity
  have ul : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let I := Set.Ioo (7/8*u) u
  have sub : I ⊆ Set.Ioc (0:ℝ) 1 :=
    fun r hr => ⟨lt_trans (by positivity) hr.1,hr.2.le.trans ul⟩
  have mass : 0 < source P ({w} ×ˢ I) := by
    rw [rectangle,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_self_of_subset_left sub,
      Real.volume_Ioo,Measure.count_singleton,one_mul]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine mass.trans_le (measure_mono_ae ?_)
  filter_upwards [time] with i hi
  intro mem
  refine ⟨mem.1,le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro lt
    have low := mem.2.1
    unfold u at low
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm] at low
    exact (hi.2 t lt).not_ge low.le
  · intro lt
    have high := mem.2.2
    unfold u at high
    rw [← one_div,lt_div_iff₀ (by positivity),mul_comm] at high
    exact high.not_ge (hi.1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) lt) (sub mem.2).1.le))

/-- Keep the registrar word, followed by one blank per elapsed
pair and d additional blanks. Total tape depth encodes the index. -/
def padWord (m j : ℕ) (x : Payload m) : Payload (m+j) :=
  fun i => if h : i.val < m then x ⟨i.val,h⟩ else fun _ => false

theorem pad_inj (m j : ℕ) : Function.Injective (padWord m j) := by
  intro x y eq
  funext i
  simpa [padWord,i.isLt] using congrFun eq (⟨i.val,by omega⟩ : Fin (m+j))

variable (P : SpinePremises) (bits : Word P ≃ Payload P.flowChannels) (k d : ℕ)

def frame (x : Fin (k+1) × Word P) : Recycling.Bath 1 (P.flowChannels+(k+d)) :=
  runTape (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_of_lt_succ x.1.isLt) d)
    P.flowChannels) (padWord _ (x.1.val+d) (bits x.2))

theorem frame_depth (x : Fin (k+1) × Word P) :
    (frame P bits k d x).1.val = P.flowChannels + (x.1.val+d) := by
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ (price_pos center).ne'
  unfold frame
  have h := run_level (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.le_of_lt_succ x.1.isLt) d) P.flowChannels) (padWord _ (x.1.val+d) (bits x.2))
  simpa [Recycling.level,emptyTape] using h

theorem frame_inj : Function.Injective (frame P bits k d) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have h := frame_depth P bits k d (i,x)
  rw [eq,frame_depth] at h
  dsimp only at h
  have ij : i = j := Fin.ext (by omega)
  subst j
  have e := (run_injective _ eq)
  exact Prod.ext rfl (bits.injective (pad_inj _ _ e))

def frames := Finset.univ.image (frame P bits k d)

theorem frame_weight :
    (∑ b ∈ frames P bits k d, ((2:ℝ)^b.1.val)⁻¹) =
      (2 - (2:ℝ)⁻¹ ^ k) / 2^d := by
  unfold frames
  rw [Finset.sum_image (frame_inj P bits k d).injOn,Fintype.sum_prod_type]
  simp only [frame_depth,Finset.sum_const,Finset.card_univ,Word,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have term (t : ℕ) : (2:ℝ)^P.flowChannels * (2^(P.flowChannels+(t+d)))⁻¹ =
      (2:ℝ)⁻¹ ^ t / 2^d := by
    rw [pow_add,pow_add,inv_pow]
    field_simp
  simp_rw [term]
  rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)⁻¹ ^ i)]
  congr 1
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring


/-- For at least two possible firing times, one extra slot is
necessary and sufficient within this padding family. -/
theorem frame_recovery (hk : 0 < k) :
    let N := P.flowChannels+(k+d)
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    SupportsReturn (hawkingBath P.pc P.M_bh P.hM_bh) (tapeHeat P.pc P.M_bh R)
      (fun b => if b ∈ frames P bits k d then 1 else 0) ↔ 0 < d := by
  intro N R
  rw [code_budget P.pc P.hM_bh R (tape_conserve P.pc P.M_bh),frame_weight,
    div_le_iff₀ (by positivity),one_mul]
  constructor
  · intro le
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at le
    have lt : (2:ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
    linarith
  · intro hd
    have le : (2:ℝ)^1 ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
    rw [pow_one] at le
    exact (sub_le_self _ (by positivity)).trans le

theorem trigger_return {T : Word P × ℝ → ℕ} (time : ∀ᵐ i ∂source P, Deadline i.2 (T i))
    (hk : 0 < k) :
    let N := P.flowChannels+(k+1)
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    ∃ U : Protocol (Recycling.Bath 1 N) (hawkingBath P.pc P.M_bh P.hM_bh) 1,
      (∀ j, U.energy j = tapeHeat P.pc P.M_bh R) ∧
      (∀ i : Word P × ℝ, ∀ h : T i ≤ k,
        (U.kernel 0 (frame P bits k 1 (⟨T i,Nat.lt_succ_of_le h⟩,i.1))).prob (emptyTape N) = 1) ∧
      ENNReal.ofReal (1/2 * (1/2)^k) ≤ source P {i | k < T i} ∧
      source P {i | k < T i} ≤ ENNReal.ofReal (7/8 * (1/2)^k) := by
  intro N R
  obtain ⟨U,energy,ok⟩ := (frame_recovery P bits k 1 hk).mpr one_pos
  refine ⟨U,energy,?_,deadline_tail P time k⟩
  intro i h
  let x : Fin (k+1) × Word P := (⟨T i,Nat.lt_succ_of_le h⟩,i.1)
  have mem : frame P bits k 1 x ∈ frames P bits k 1 :=
    Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have a := ok (frame P bits k 1 x)
  simp only [mem,↓reduceIte] at a
  exact le_antisymm (ProbDist.prob_le_one _ _) a

theorem frame_cost (x : Fin (k+1) × Word P)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath)
    (paid : price P.horMeasurer * P.flowChannels = P.stepRun.totalHeat) :
    let N := P.flowChannels+(k+d)
    let E := tapeHeat P.pc P.M_bh (fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val)
    E (frame P bits k d x) - E (emptyTape N) =
      P.stepRun.totalHeat + price P.horMeasurer * (x.1.val+d : ℕ) := by
  intro N E
  have eq : chargeAt P.pc P.M_bh = price P.horMeasurer := by
    rw [price,← bath,hawkingBath_kT]
    rfl
  simp only [E,tapeHeat,reserveAt]
  rw [frame_depth,eq,← paid]
  simp only [emptyTape,Fin.val_zero,Nat.cast_zero,Nat.cast_add]
  ring

#print axioms trigger_support
#print axioms frame_depth
#print axioms frame_inj
#print axioms frame_weight
#print axioms frame_recovery
#print axioms trigger_return
#print axioms frame_cost

section Overflow

/-- At the last available position write a one for a late trigger.
All earlier padding and every on-time frame have zero padding. -/
def lateWord (w : Word P) : Payload (P.flowChannels+(k+1)) :=
  fun i => if h : i.val < P.flowChannels then bits w ⟨i.val,h⟩
    else fun _ => decide (i.val = P.flowChannels+k)

def lateFrame (w : Word P) := runTape (le_refl _) (lateWord P bits k w)

theorem late_inj : Function.Injective (lateFrame P bits k) := by
  intro u v eq
  have e := run_injective (le_refl _) eq
  apply bits.injective
  funext i
  simpa [lateWord,i.isLt] using congrFun e
    (⟨i.val,by omega⟩ : Fin (P.flowChannels+(k+1)))

theorem late_depth (w : Word P) :
    (lateFrame P bits k w).1.val = P.flowChannels+(k+1) := by
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ (price_pos center).ne'
  simpa [lateFrame,Recycling.level,emptyTape] using
    run_level (le_refl _) (lateWord P bits k w)

theorem late_distinct (x : Fin (k+1) × Word P) (w : Word P) :
    frame P bits k 1 x ≠ lateFrame P bits k w := by
  rintro eq
  have depth := frame_depth P bits k 1 x
  rw [eq,late_depth] at depth
  obtain ⟨i,u⟩ := x
  have last : i = Fin.last k := Fin.ext (by simp at depth ⊢; omega)
  subst i
  have same : padWord _ (k+1) (bits u) = lateWord P bits k w :=
    run_injective (le_refl _) eq
  let j : Fin (P.flowChannels+(k+1)) := ⟨P.flowChannels+k,by omega⟩
  have bad := congrFun (congrFun same j) 0
  simp [padWord,lateWord,j] at bad

def records := frames P bits k 1 ∪ Finset.univ.image (lateFrame P bits k)

theorem records_weight :
    (∑ b ∈ records P bits k, ((2:ℝ)^b.1.val)⁻¹) = 1 := by
  have disj : Disjoint (frames P bits k 1) (Finset.univ.image (lateFrame P bits k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro b a c
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨w,_,e⟩ := Finset.mem_image.mp c
    exact late_distinct P bits k x w e.symm
  rw [records,Finset.sum_union disj,frame_weight,Finset.sum_image (late_inj P bits k).injOn]
  simp only [late_depth,Finset.sum_const,Finset.card_univ,Word,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_one,inv_pow]
  rw [pow_add,pow_succ]
  field_simp
  ring

def recordAt (w : Word P) (t : ℕ) :=
  if h : t ≤ k then frame P bits k 1 (⟨t,Nat.lt_succ_of_le h⟩,w) else lateFrame P bits k w

theorem record_eq (w v : Word P) (t s : ℕ) :
    recordAt P bits k w t = recordAt P bits k v s ↔
      w = v ∧ min t (k+1) = min s (k+1) := by
  unfold recordAt
  split_ifs with ht hs hs
  · rw [(frame_inj P bits k 1).eq_iff]
    simp [Fin.ext_iff,min_eq_left (show t ≤ k+1 by omega),min_eq_left (show s ≤ k+1 by omega),
      and_comm]
  · exact iff_of_false (late_distinct P bits k _ _) (by omega)
  · exact iff_of_false (Ne.symm (late_distinct P bits k _ _)) (by omega)
  · rw [(late_inj P bits k).eq_iff]
    simp [min_eq_right (show k+1 ≤ t by omega),min_eq_right (show k+1 ≤ s by omega)]

theorem record_depth (w : Word P) (t : ℕ) :
    (recordAt P bits k w t).1.val = P.flowChannels + (min t k + 1) := by
  unfold recordAt
  split
  · rw [frame_depth,min_eq_left (by assumption)]
  · rw [late_depth,min_eq_right (by omega)]

theorem return_all :
    let N := P.flowChannels+(k+1)
    let R := fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val
    ∃ U : Protocol (Recycling.Bath 1 N) (hawkingBath P.pc P.M_bh P.hM_bh) 1,
      (∀ j, U.energy j = tapeHeat P.pc P.M_bh R) ∧
      ∀ w t, (U.kernel 0 (recordAt P bits k w t)).prob (emptyTape N) = 1 := by
  intro N R
  obtain ⟨U,energy,ok⟩ := (code_budget P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)
    (records P bits k)).mpr (records_weight P bits k).le
  refine ⟨U,energy,fun w t => le_antisymm (ProbDist.prob_le_one _ _) ?_⟩
  have mem : recordAt P bits k w t ∈ records P bits k := by
    unfold recordAt
    split
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  simpa only [mem,↓reduceIte] using ok (recordAt P bits k w t)


/-- The overflow family uses all remaining probability from empty.
Even one more distinct state cannot share perfect recovery. -/
theorem records_maximal (b : Recycling.Bath 1 (P.flowChannels+(k+1))) :
    let N := P.flowChannels+(k+1)
    let R := fun a : Recycling.Bath 1 N => reserveAt P.pc P.M_bh a.1.val
    SupportsReturn (hawkingBath P.pc P.M_bh P.hM_bh) (tapeHeat P.pc P.M_bh R)
      (fun a => if a ∈ insert b (records P bits k) then 1 else 0) ↔
      b ∈ records P bits k := by
  intro N R
  rw [code_budget P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)]
  by_cases mem : b ∈ records P bits k
  · rw [Finset.insert_eq_of_mem mem,records_weight]
    simp [mem]
  · rw [Finset.sum_insert mem,records_weight]
    exact iff_of_false (by linarith [show 0 < ((2:ℝ)^b.1.val)⁻¹ by positivity]) mem

theorem record_cost (w : Word P) (t : ℕ)
    (bath : hawkingBath P.pc P.M_bh P.hM_bh = P.horMeasurer.bath)
    (paid : price P.horMeasurer * P.flowChannels = P.stepRun.totalHeat) :
    let N := P.flowChannels+(k+1)
    let E := tapeHeat P.pc P.M_bh (fun b : Recycling.Bath 1 N => reserveAt P.pc P.M_bh b.1.val)
    E (recordAt P bits k w t) - E (emptyTape N) =
      P.stepRun.totalHeat + price P.horMeasurer * (min t k + 1 : ℕ) := by
  intro N E
  let x : Fin (k+1) × Word P := (⟨min t k,Nat.lt_succ_of_le (min_le_right _ _)⟩,w)
  have same : E (recordAt P bits k w t) = E (frame P bits k 1 x) := by
    simp only [E,tapeHeat,record_depth,frame_depth,x]
  rw [same]
  exact frame_cost P bits k 1 x bath paid

theorem mean_padding {T : Word P × ℝ → ℕ} (hm : Measurable T) :
    (∫⁻ i, ((min (T i) k + 1 : ℕ) : ℝ≥0∞) ∂source P) =
      (∑ j ∈ Finset.range k, source P {i | j < T i}) + 1 := by
  let f (j : ℕ) := {i | j < T i}.indicator (1 : Word P × ℝ → ℝ≥0∞)
  have sets (j : ℕ) : MeasurableSet {i | j < T i} :=
    measurableSet_lt measurable_const hm
  have count (i) : (min (T i) k : ℕ) = (Finset.range k |>.filter fun j => j < T i).card := by
    have eq : (Finset.range k).filter (fun j => j < T i) = Finset.range (min (T i) k) := by
      ext j
      simp [lt_min_iff,and_comm]
    rw [eq,Finset.card_range]
  have sum (i) : ((min (T i) k : ℕ) : ℝ≥0∞) = ∑ j ∈ Finset.range k, f j i := by
    rw [count]
    simp [f,Set.indicator]
  simp only [Nat.cast_add,Nat.cast_one,sum]
  rw [lintegral_add_right _ measurable_const,lintegral_finsetSum (f := f) _ (fun j _ =>
    (measurable_const.indicator (sets j)))]
  have integral (j) : (∫⁻ i, f j i ∂source P) = source P {i | j < T i} :=
    lintegral_indicator_one (sets j)
  simp [integral]

theorem padding_bound {T : Word P × ℝ → ℕ} (hm : Measurable T)
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) :
    (∫⁻ i, ((min (T i) k + 1 : ℕ) : ℝ≥0∞) ∂source P) ≤ ENNReal.ofReal (11/4) := by
  rw [mean_padding P k hm]
  have high := tsum_le_tsum (fun n => (deadline_tail P time n).2)
  rw [geometric_mass (by norm_num)] at high
  have sub := sum_le_tsum (Finset.range k) (f := fun j => source P {i | j < T i})
  refine (add_le_add_left (sub.trans high) 1).trans ?_
  rw [show (11:ℝ)/4 = 2 * (7/8) + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms record_eq
#print axioms record_depth
#print axioms records_weight
#print axioms return_all
#print axioms records_maximal
#print axioms record_cost
#print axioms mean_padding
#print axioms padding_bound

section Timing

variable {T : Word P × ℝ → ℕ} (hm : Measurable T)
  (time : ∀ᵐ i ∂source P, Deadline i.2 (T i))

def atTime (T : Word P × ℝ → ℕ) (w : Word P) (j : ℕ) :=
  (source P).real {i | i.1 = w ∧ T i = j}

def later (T : Word P × ℝ → ℕ) (w : Word P) (j : ℕ) :=
  (source P).real {i | i.1 = w ∧ j < T i}

include hm in
theorem split_time (w : Word P) (j : ℕ) :
    atTime P T w j + later P T w j = (source P).real {i | i.1 = w ∧ j ≤ T i} := by
  let A := {i : Word P × ℝ | i.1 = w ∧ T i = j}
  let B := {i : Word P × ℝ | i.1 = w ∧ j < T i}
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ h g => (ne_of_gt g.2) h.2
  have mb : MeasurableSet B :=
    (measurable_fst (measurableSet_singleton w)).inter (measurableSet_lt measurable_const hm)
  have union : A ∪ B = {i | i.1 = w ∧ j ≤ T i} := by
    ext i
    simp only [A,B,Set.mem_union,Set.mem_ofPred_eq,← and_or_left]
    exact and_congr_right fun _ => by omega
  exact (measureReal_union dis mb).symm.trans (congrArg (source P).real union)

include hm in
theorem split_late (w : Word P) (j : ℕ) :
    atTime P T w (j+1) + later P T w (j+1) = later P T w j :=
  split_time P hm w (j+1)

include hm in
theorem time_total (w : Word P) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), atTime P T w i) + later P T w j = (repack P).pA.prob w := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one,split_time P hm]
    simpa [Measure.real] using word_law P w
  | succ j ih =>
    rw [Finset.sum_range_succ,add_assoc,split_late P hm,ih]

/-- Joint law of the word and the capped index, including overflow. -/
def timedLaw (hm : Measurable T) : ProbDist (Word P × Fin (k+2)) where
  prob x := if x.2.val < k+1 then atTime P T x.1 x.2.val else later P T x.1 k
  nonneg _ := by split <;> exact ENNReal.toReal_nonneg
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (repack P).pA.sum_eq_one
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.isLt,↓reduceIte,Fin.val_last,lt_self_iff_false]
    rw [Fin.sum_univ_eq_sum_range (atTime P T w)]
    exact time_total P hm w k

theorem timed_entropy (w : Word P) :
    (∑ i : Fin (k+2), Real.negMulLog ((timedLaw P k hm).prob (w,i))) =
      (∑ j ∈ Finset.range (k+1), Real.negMulLog (atTime P T w j)) +
      Real.negMulLog (later P T w k) := by
  rw [Fin.sum_univ_castSucc]
  simp only [timedLaw,Fin.val_castSucc,Fin.isLt,↓reduceIte,Fin.val_last,lt_self_iff_false]
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.negMulLog (atTime P T w j))]

def splitInfo (T : Word P × ℝ → ℕ) (w : Word P) (j : ℕ) :=
  later P T w j * Real.binEntropy (atTime P T w (j+1) / later P T w j)

include time hm in
theorem split_info (w : Word P) (j : ℕ) :
    0 < splitInfo P T w j ∧ splitInfo P T w j ≤ later P T w j * Real.log 2 ∧
    Real.negMulLog (atTime P T w (j+1)) + Real.negMulLog (later P T w (j+1)) =
      Real.negMulLog (later P T w j) + splitInfo P T w j := by
  have pos (i) : 0 < atTime P T w i :=
    ENNReal.toReal_pos (trigger_support P time w i).ne' (measure_ne_top _ _)
  have a := pos (j+1)
  have b : 0 < later P T w (j+1) := by
    rw [← split_late P hm]
    exact add_pos_of_pos_of_nonneg (pos _) ENNReal.toReal_nonneg
  have eq := split_late P hm w j
  have c : 0 < later P T w j := eq ▸ add_pos a b
  let p := atTime P T w (j+1) / later P T w j
  have lt : p < 1 := (div_lt_one c).mpr (by linarith)
  refine ⟨mul_pos c (Real.binEntropy_pos (div_pos a c) lt),
    mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two c.le,?_⟩
  have yes : atTime P T w (j+1) = later P T w j * p := (mul_div_cancel₀ _ c.ne').symm
  have no : later P T w (j+1) = later P T w j * (1-p) := by
    rw [mul_sub,mul_one,← yes]; linarith
  change _ = _ + later P T w j * Real.binEntropy p
  rw [yes,no,Real.negMulLog_mul,Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring


include hm in
theorem later_sum (j : ℕ) :
    ∑ w, later P T w j = (source P).real {i | j < T i} := by
  let A (w : Word P) := {i : Word P × ℝ | i.1 = w ∧ j < T i}
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Word P))) A := by
    intro w _ v _ ne
    exact Set.disjoint_left.mpr fun _ a b => ne (a.1.symm.trans b.1)
  have meas (w) (_ : w ∈ (Finset.univ : Finset (Word P))) : MeasurableSet (A w) :=
    (measurable_fst (measurableSet_singleton w)).inter (measurableSet_lt measurable_const hm)
  have union : (⋃ w ∈ (Finset.univ : Finset (Word P)), A w) = {i | j < T i} := by
    ext; simp [A]
  rw [← union,measureReal_biUnion_finset dis meas]
  rfl

include time in
theorem refine_price :
    let δ := shannonEntropy (timedLaw P (k+1) hm) - shannonEntropy (timedLaw P k hm)
    δ = ∑ w, splitInfo P T w k ∧ 0 < δ ∧
      δ ≤ (source P).real {i | k < T i} * Real.log 2 := by
  intro δ
  have eq : δ = ∑ w, splitInfo P T w k := by
    unfold δ shannonEntropy
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [timed_entropy,timed_entropy,Finset.sum_range_succ]
    linarith only [(split_info P hm time w k).2.2]
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    exact Finset.sum_pos (fun w _ => (split_info P hm time w k).1) Finset.univ_nonempty
  · rw [eq,← later_sum P hm k,Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => (split_info P hm time w k).2.1

def padMean (T : Word P × ℝ → ℕ) (j : ℕ) :=
  (∑ i ∈ Finset.range j, (source P).real {x | i < T x}) + 1

include time in
theorem merge_price {J : ℕ} (lt : k < J) :
    let δ := shannonEntropy (timedLaw P J hm) - shannonEntropy (timedLaw P k hm)
    0 < δ ∧ δ ≤ (padMean P T J - padMean P T k) * Real.log 2 := by
  induction J,lt using Nat.le_induction with
  | base =>
    simpa [padMean,Finset.sum_range_succ] using (refine_price P k hm time).2
  | succ j _ ih =>
    obtain ⟨a,b⟩ := (refine_price P j hm time).2
    obtain ⟨c,d⟩ := ih
    dsimp only
    unfold padMean at d ⊢
    rw [Finset.sum_range_succ]
    constructor <;> linarith

theorem timed_prob (x : Word P × Fin (k+2)) :
    (timedLaw P k hm).prob x =
      (source P).real {i | i.1 = x.1 ∧ min (T i) (k+1) = x.2.val} := by
  simp only [timedLaw]
  split <;> simp only [atTime,later] <;> apply congrArg (source P).real <;> ext i <;>
    simp only [Set.mem_ofPred_eq] <;> apply and_congr_right <;> intro _ <;> omega

/-- Both timing records are embedded in the same logical register.
An isolated merge leaves the word and the capped time accessible. -/
def coarse {J : ℕ} (lt : k < J) (x : Word P × Fin (k+2)) : Word P × Fin (J+2) :=
  (x.1,⟨x.2.val,lt_of_lt_of_le x.2.isLt (Nat.add_le_add_right lt.le 2)⟩)

theorem coarse_inj {J : ℕ} (lt : k < J) : Function.Injective (coarse P k lt) := by
  intro x y e
  have a := congrArg Prod.fst e
  have b := congrArg (fun z => z.2.val) e
  exact Prod.ext a (Fin.ext b)

def MergeAt {J : ℕ} (lt : k < J) (hm : Measurable T) (Q : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := Word P × Fin (J+2)) P.horMeasurer.bath,
    d.initial = timedLaw P J hm ∧ d.final = pushDist (coarse P k lt) (timedLaw P k hm) ∧
    d.heat ≤ Q

theorem merge_iff {J : ℕ} (lt : k < J) (Q : ℝ) :
    MergeAt P k lt hm Q ↔ P.horMeasurer.bath.kT *
      (shannonEntropy (timedLaw P J hm) - shannonEntropy (timedLaw P k hm)) ≤ Q := by
  have ent := (shannonEntropy_push_eq_iff_injOn (coarse P k lt) (timedLaw P k hm)).mpr
    (coarse_inj P k lt).injOn
  rw [← ent]
  constructor
  · rintro ⟨d,a,b,c⟩
    have le := heat_ge_of_second_law d
    rw [a,b] at le
    exact le.trans c
  · intro le
    exact ⟨⟨_,_,Q,second_law_of_heat_ge_entropy_drop _ _ le⟩,rfl,rfl,le_rfl⟩

include time in
theorem merge_funded {J : ℕ} (lt : k < J) :
    ¬ MergeAt P k lt hm 0 ∧
    MergeAt P k lt hm (price P.horMeasurer * (padMean P T J - padMean P T k)) := by
  obtain ⟨pos,le⟩ := merge_price P k hm time lt
  rw [merge_iff,merge_iff,price]
  exact ⟨not_le.mpr (mul_pos P.horMeasurer.bath.kT_pos pos),
    by linarith only [mul_le_mul_of_nonneg_left le P.horMeasurer.bath.kT_pos.le]⟩

include hm in
theorem pad_mean_real :
    (∫⁻ i, ((min (T i) k + 1 : ℕ) : ℝ≥0∞) ∂source P).toReal = padMean P T k := by
  rw [mean_padding P k hm,ENNReal.toReal_add (ENNReal.sum_ne_top.mpr
    (fun _ _ => measure_ne_top _ _)) ENNReal.one_ne_top,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),ENNReal.toReal_one]
  rfl

#print axioms timed_prob
#print axioms split_info
#print axioms refine_price
#print axioms merge_price
#print axioms merge_iff
#print axioms merge_funded
#print axioms pad_mean_real

section PhysicalMerge
open Unification.WriteFluctuation

variable {J D : ℕ}

/-- The register holds elapsed pairs capped at the current cutoff,
and a flag which is true for an on-time trigger. -/
abbrev ClockCell (J D : ℕ) := Fin (J+1) × Bool × Recycling.Bath 1 D

def stamp {j : ℕ} (h : j ≤ J) (t : ℕ) (b : Recycling.Bath 1 D) : ClockCell J D :=
  (⟨min t j, Nat.lt_succ_of_le ((min_le_right t j).trans h)⟩,decide (t ≤ j),b)

def units (z : ClockCell J D) := z.1.val + z.2.2.1.val

def locate (j : Fin J) (s : Recycling.State 1 1 D) : ClockCell J D :=
  (if s.2.1 0 then j.succ else j.castSucc,s.1 0,s.2.2)

theorem locate_inj (j : Fin J) : Function.Injective (locate (D := D) j) := by
  intro a b eq
  have x := congrArg (fun z => z.2.1) eq
  have y := congrArg (fun z => z.1.val) eq
  refine Prod.ext ?_ (Prod.ext ?_ (congrArg (fun z => z.2.2) eq))
  · funext i
    fin_cases i
    exact x
  · funext i
    fin_cases i
    change a.2.1 0 = b.2.1 0
    by_cases ha : a.2.1 0 <;> by_cases hb : b.2.1 0 <;>
      simp [locate,ha,hb] at y ⊢

open scoped Classical in
def lowerGate (j : Fin J) (D : ℕ) : Equiv.Perm (ClockCell J D) :=
  (Recycling.recycle (w := 1) (p := 1) (L := D) one_pos).extendDomain
    (Equiv.ofInjective _ (locate_inj j))

theorem lower_locate (j : Fin J) (s : Recycling.State 1 1 D) :
    lowerGate j D (locate j s) = locate j (Recycling.recycle one_pos s) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (Recycling.recycle one_pos)
    (Equiv.ofInjective _ (locate_inj j)) s

theorem lower_conserve (j : Fin J) (z : ClockCell J D) :
    units (lowerGate j D z) = units z := by
  classical
  by_cases h : z ∈ Set.range (locate j)
  · obtain ⟨s,rfl⟩ := h
    rw [lower_locate]
    by_cases hx : s ∈ Set.range (Recycling.pair 1)
    · obtain ⟨⟨⟨i,u,v⟩,b⟩,rfl⟩ := hx
      rw [Recycling.recycle_pair]
      cases b <;> simp [units,locate,Recycling.pair,Recycling.flipSide] <;> omega
    · rw [Recycling.recycle_else one_pos s hx]
  · have fixed : lowerGate j D z = z :=
      Equiv.Perm.extendDomain_apply_not_subtype (Recycling.recycle one_pos)
        (Equiv.ofInjective _ (locate_inj j)) h
    rw [fixed]

theorem early_fixed (j : Fin J) (t : ℕ) (b : Recycling.Bath 1 D) (early : t ≤ j.val) :
    lowerGate j D (stamp j.isLt t b) = stamp j.isLt t b := by
  classical
  by_cases h : stamp j.isLt t b ∈ Set.range (locate j)
  · obtain ⟨s,eq⟩ := h
    have out := congrArg (fun z => z.2.1) eq
    have idx := congrArg (fun z => z.1.val) eq
    rw [← eq,lower_locate,Recycling.recycle_else]
    rintro ⟨⟨⟨i,u,v⟩,a⟩,rfl⟩
    cases a <;> simp [locate,stamp,Recycling.pair,Nat.le_succ_of_le early] at idx out; omega
  · exact Equiv.Perm.extendDomain_apply_not_subtype (Recycling.recycle one_pos)
      (Equiv.ofInjective _ (locate_inj j)) h

theorem lower_step (j : Fin J) (t : ℕ) (b : Recycling.Bath 1 D)
    (room : b.1.val + (min t (j.val+1) - min t j.val) ≤ D) :
    ∃ c, lowerGate j D (stamp j.isLt t b) = stamp j.isLt.le t c := by
  by_cases ht : t ≤ j.val
  · refine ⟨b,?_⟩
    rw [early_fixed j t b ht]
    simp [stamp,ht,Nat.le_succ_of_le ht]
  · have late : j.val + 1 ≤ t := by omega
    let x : Tape 1 := fun _ => decide (t ≤ j.val+1)
    have h : b.1.val < D := by omega
    have eq : stamp j.isLt t b = locate j (Recycling.start 1 x b) := by
      simp [stamp,locate,Recycling.start,x,min_eq_right late,Fin.succ]
    rw [eq,lower_locate]
    obtain ⟨a,c,_⟩ := Recycling.succeeds (p := 1) one_pos x b h
    refine ⟨(Recycling.recycle one_pos (Recycling.start 1 x b)).2.2,?_⟩
    simp [stamp,locate,a,c,ht,min_eq_right (by omega : j.val ≤ t),Fin.castSucc]
    rfl

theorem lower_many {j : ℕ} (hj : j ≤ J) (hk : k ≤ j) (D : ℕ) :
    ∃ U : Equiv.Perm (ClockCell J D), (∀ z, units (U z) = units z) ∧
      ∀ t (b : Recycling.Bath 1 D), b.1.val + (min t j - min t k) ≤ D →
        ∃ c, U (stamp hj t b) = stamp (hk.trans hj) t c := by
  induction j,hk using Nat.le_induction with
  | base => exact ⟨Equiv.refl _,fun _ => rfl,fun _ b _ => ⟨b,rfl⟩⟩
  | succ j hk ih =>
    let i : Fin J := ⟨j,hj⟩
    obtain ⟨V,cons,ok⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨(lowerGate i D).trans V,fun z => (cons _).trans (lower_conserve i z),?_⟩
    intro t b room
    obtain ⟨c,step⟩ := lower_step i t b (by dsimp [i]; omega)
    have bal := lower_conserve i (stamp hj t b)
    rw [step] at bal
    simp only [units,stamp,i] at bal
    obtain ⟨a,done⟩ := ok t c (by omega)
    exact ⟨a,(congrArg V step).trans done⟩

theorem merge_path (hk : k ≤ J) (D : ℕ) :
    ∃ U : Equiv.Perm (ClockCell J D), (∀ z, units (U z) = units z) ∧
      ∀ t (b : Recycling.Bath 1 D),
        (∃ c, U (stamp le_rfl t b) = stamp hk t c) ↔
          b.1.val + (min t J - min t k) ≤ D := by
  obtain ⟨U,law,ok⟩ := lower_many k (le_refl J) hk D
  refine ⟨U,law,fun t b => ⟨?_,ok t b⟩⟩
  rintro ⟨c,eq⟩
  have bal := law (stamp le_rfl t b)
  rw [eq] at bal
  simp only [units,stamp] at bal
  omega

theorem merge_probability (hk : k ≤ J) (U : Equiv.Perm (ClockCell J D))
    (ok : ∀ t (b : Recycling.Bath 1 D),
      (∃ c, U (stamp le_rfl t b) = stamp hk t c) ↔
        b.1.val + (min t J - min t k) ≤ D) (t : ℕ) :
    (∑ b : Recycling.Bath 1 D,
      if (U (stamp le_rfl t b)).1 = (stamp hk t b).1 ∧
        (U (stamp le_rfl t b)).2.1 = (stamp hk t b).2.1 then
        (gibbs center.bath Recycling.level).prob b else 0) =
      ((D+1-(min t J - min t k) : ℕ) : ℝ) / (D+1 : ℕ) := by
  let xs : List (Tape 1) := List.replicate (min t J - min t k) (fun _ => false)
  have size : xs.length = min t J - min t k := by simp [xs]
  have target := Recycling.survival (p := 1) one_pos xs D
  rw [size] at target
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) target
  have eq : ((U (stamp le_rfl t b)).1 = (stamp hk t b).1 ∧
      (U (stamp le_rfl t b)).2.1 = (stamp hk t b).2.1) ↔
      ∃ c, U (stamp le_rfl t b) = stamp hk t c := by
    constructor
    · rintro ⟨a,d⟩
      refine ⟨(U (stamp le_rfl t b)).2.2,?_⟩
      exact Prod.ext a (Prod.ext d rfl)
    · rintro ⟨c,e⟩
      rw [e]
      exact ⟨rfl,rfl⟩
  simp only [eq,ok,Recycling.reuse_iff,size]


theorem stamp_record {j : ℕ} (hj : j ≤ J) (b : Recycling.Bath 1 D)
    (w v : Word P) (t s : ℕ) :
    (w,stamp hj t b) = (v,stamp hj s b) ↔
      recordAt P bits j w t = recordAt P bits j v s := by
  rw [record_eq]
  simp only [stamp,Prod.mk.injEq,Fin.mk.injEq,decide_eq_decide, and_true]
  exact and_congr_right fun _ => by omega

theorem thermal_merge (hk : k ≤ J) (D : ℕ) :
    let R := fun b : Recycling.Bath 1 D => reserveAt P.pc P.M_bh b.1.val
    let g := gibbs (hawkingBath P.pc P.M_bh P.hM_bh) (tapeHeat P.pc P.M_bh R)
    ∃ U : Equiv.Perm (ClockCell J D), (∀ z, units (U z) = units z) ∧
      ∀ t, (∑ b : Recycling.Bath 1 D,
        if (U (stamp le_rfl t b)).1 = (stamp hk t b).1 ∧
          (U (stamp le_rfl t b)).2.1 = (stamp hk t b).2.1 then g.prob b else 0) =
        ((D+1-(min t J - min t k) : ℕ) : ℝ) / (D+1 : ℕ) := by
  intro R g
  obtain ⟨U,law,ok⟩ := merge_path k hk D
  refine ⟨U,law,fun t => ?_⟩
  unfold g
  simp_rw [tape_gibbs P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)]
  exact merge_probability k hk U ok t

#print axioms stamp_record
#print axioms thermal_merge


/-- The gate acts on the timing code and sink alone. Its energy
uses the matched price per stored bit. The word is a spectator. -/
theorem word_merge (hk : k ≤ J) (D : ℕ) :
    ∃ V : Equiv.Perm (Word P × ClockCell J D),
      (∀ z, (V z).1 = z.1 ∧ units (V z).2 = units z.2) ∧
      ∀ w t (b : Recycling.Bath 1 D),
        (∃ c, V (w,stamp le_rfl t b) = (w,stamp hk t c) ∧
          price P.horMeasurer * c.1.val - price P.horMeasurer * b.1.val =
            price P.horMeasurer * ((recordAt P bits J w t).1.val : ℝ) -
            price P.horMeasurer * ((recordAt P bits k w t).1.val : ℝ)) ↔
          b.1.val + (min t J - min t k) ≤ D := by
  obtain ⟨U,law,ok⟩ := merge_path k hk D
  refine ⟨(Equiv.refl _).prodCongr U,fun z => ⟨rfl,law z.2⟩,?_⟩
  intro w t b
  constructor
  · rintro ⟨c,eq,_⟩
    exact (ok t b).mp ⟨c,congrArg Prod.snd eq⟩
  · intro room
    obtain ⟨c,eq⟩ := (ok t b).mpr room
    refine ⟨c,congrArg (fun a => (w,a)) eq,?_⟩
    have bal := law (stamp le_rfl t b)
    rw [eq] at bal
    simp only [units,stamp] at bal
    have e : ((min t k : ℕ) : ℝ) + c.1.val = ((min t J : ℕ) : ℝ) + b.1.val := by
      exact_mod_cast bal
    rw [record_depth,record_depth]
    simp only [Nat.cast_add]
    linear_combination price P.horMeasurer * e

#print axioms lower_conserve
#print axioms lower_step
#print axioms merge_path
#print axioms merge_probability
#print axioms word_merge

section Series

/-- A successful series threads the actual output bath into the next
request. The word passes unchanged as in word_merge. -/
def Through (hk : k ≤ J) (U : Equiv.Perm (ClockCell J D)) :
    List ℕ → Recycling.Bath 1 D → Recycling.Bath 1 D → Prop
  | [], b, c => b = c
  | t :: ts, b, c => ∃ a, U (stamp le_rfl t b) = stamp hk t a ∧ Through hk U ts a c

def slotsUsed (J k : ℕ) (ts : List ℕ) := (ts.map fun t => min t J - min t k).sum

variable (hk : k ≤ J) (U : Equiv.Perm (ClockCell J D))

theorem through_balance (law : ∀ z, units (U z) = units z) (ts : List ℕ)
    (b c : Recycling.Bath 1 D) (ok : Through k hk U ts b c) :
    c.1.val = b.1.val + slotsUsed J k ts := by
  induction ts generalizing b with
  | nil =>
    change b = c at ok
    simp [ok,slotsUsed]
  | cons t ts ih =>
    obtain ⟨a,step,tail⟩ := ok
    have e := law (stamp le_rfl t b)
    rw [step] at e
    simp only [units,stamp] at e
    rw [ih a tail]
    simp only [slotsUsed,List.map_cons,List.sum_cons]
    omega

theorem through_capacity (law : ∀ z, units (U z) = units z)
    (step : ∀ t (b : Recycling.Bath 1 D),
      (∃ c, U (stamp le_rfl t b) = stamp hk t c) ↔
        b.1.val + (min t J - min t k) ≤ D)
    (ts : List ℕ) (b : Recycling.Bath 1 D) :
    (∃ c, Through k hk U ts b c) ↔ b.1.val + slotsUsed J k ts ≤ D := by
  constructor
  · rintro ⟨c,ok⟩
    rw [← through_balance k hk U law ts b c ok]
    exact Nat.le_of_lt_succ c.1.isLt
  · induction ts generalizing b with
    | nil => exact fun _ => ⟨b,rfl⟩
    | cons t ts ih =>
      intro room
      simp only [slotsUsed,List.map_cons,List.sum_cons] at room
      obtain ⟨a,eq⟩ := (step t b).mpr (by omega)
      have e := law (stamp le_rfl t b)
      rw [eq] at e
      simp only [units,stamp] at e
      obtain ⟨c,tail⟩ := ih a (by unfold slotsUsed; omega)
      exact ⟨c,a,eq,tail⟩

open scoped Classical in
def seriesChance (ts : List ℕ) :=
  ∑ b : Recycling.Bath 1 D, if ∃ c, Through k hk U ts b c
    then (gibbs center.bath Recycling.level).prob b else 0

theorem best_series (hk : k ≤ J) (D : ℕ) :
    ∃ U : Equiv.Perm (ClockCell J D), (∀ z, units (U z) = units z) ∧
      ∀ ts, seriesChance k hk U ts =
        ((D+1-slotsUsed J k ts : ℕ) : ℝ) / (D+1 : ℕ) ∧
      ∀ V : Equiv.Perm (ClockCell J D), (∀ z, units (V z) = units z) →
        seriesChance k hk V ts ≤ seriesChance k hk U ts := by
  classical
  obtain ⟨A,law,step⟩ := merge_path k hk D
  refine ⟨A,law,fun ts => ?_⟩
  have fits := through_capacity k hk A law step ts
  constructor
  · let xs : List (Tape 1) := List.replicate (slotsUsed J k ts) (fun _ => false)
    have size : xs.length = slotsUsed J k ts := by simp [xs]
    have target := Recycling.survival (p := 1) one_pos xs D
    rw [size] at target
    unfold seriesChance
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) target
    simp only [fits,Recycling.reuse_iff,size]
  · intro V cons
    apply Finset.sum_le_sum
    intro b _
    split
    next h =>
      obtain ⟨c,hc⟩ := h
      have room := through_balance k hk V cons ts b c hc
      rw [ite_eq_left ((fits b).mpr (by omega))]
    next =>
      exact ite_nonneg ((gibbs center.bath Recycling.level).nonneg b) le_rfl

theorem pad_integral {T : Word P × ℝ → ℕ} (hm : Measurable T) :
    Integrable (fun i => ((min (T i) k + 1 : ℕ) : ℝ)) (source P) ∧
    (∫ i, ((min (T i) k + 1 : ℕ) : ℝ) ∂source P) = padMean P T k := by
  have am : AEStronglyMeasurable (fun i => ((min (T i) k + 1 : ℕ) : ℝ)) (source P) := by fun_prop
  constructor
  · apply (integrable_const ((k:ℝ)+1)).mono'
    · exact am
    · filter_upwards with i
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      exact add_le_add_left (min_le_right _ _) _
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun i => Nat.cast_nonneg _) am]
    simp only [ENNReal.ofReal_natCast]
    rw [mean_padding P k hm,ENNReal.toReal_add (ENNReal.sum_ne_top.mpr
      (fun _ _ => measure_ne_top _ _)) ENNReal.one_ne_top,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),ENNReal.toReal_one]
    rfl

include hk in
theorem slots_average (ts : List (Word P × ℝ → ℕ)) (meas : ∀ T ∈ ts, Measurable T) :
    let load := fun i => (slotsUsed J k (ts.map fun T => T i) : ℝ)
    Integrable load (source P) ∧
    (∫ i, load i ∂source P) =
      (ts.map fun T => padMean P T J - padMean P T k).sum := by
  induction ts with
  | nil => simp [slotsUsed]
  | cons T ts ih =>
    have mt := meas T (by simp)
    obtain ⟨ij,ej⟩ := pad_integral P J mt
    obtain ⟨ik,ek⟩ := pad_integral P k mt
    obtain ⟨it,et⟩ := ih (fun S h => meas S (List.mem_cons_of_mem _ h))
    let g := fun i => (slotsUsed J k (ts.map fun S => S i) : ℝ)
    have eq : (fun i => (slotsUsed J k ((T :: ts).map fun S => S i) : ℝ)) =
        fun i => ((min (T i) J + 1 : ℕ) : ℝ) - ((min (T i) k + 1 : ℕ) : ℝ) + g i := by
      funext i
      simp only [slotsUsed,g,List.map_cons,List.sum_cons,Nat.cast_add,
        Nat.cast_sub (min_le_min_left (T i) hk)]
      ring
    dsimp only
    rw [eq]
    refine ⟨(ij.sub ik).add it,?_⟩
    have sub : Integrable (fun i => ((min (T i) J + 1 : ℕ) : ℝ) - ((min (T i) k + 1 : ℕ) : ℝ)) (source P) := ij.sub ik
    unfold g
    rw [integral_add sub it,integral_sub ij ik,ej,ek,et]
    rfl

theorem series_failure (best : ∀ ts, seriesChance k hk U ts =
    ((D+1-slotsUsed J k ts : ℕ) : ℝ) / (D+1 : ℕ)) (ts : List ℕ) :
    1 - seriesChance k hk U ts =
      (min (slotsUsed J k ts) (D+1) : ℕ) / ((D+1 : ℕ) : ℝ) := by
  rw [best,sub_div' (by positivity : (0:ℝ) < ((D+1 : ℕ) : ℝ)).ne']
  have eq : D+1-slotsUsed J k ts + min (slotsUsed J k ts) (D+1) = D+1 := by omega
  congr 1
  rw [one_mul,sub_eq_iff_eq_add']
  exact_mod_cast eq.symm

/-- For a sink large enough for an empty start on every stream,
the loss in success probability at a thermal start depends only on
the marginal timing laws. The trigger indices may be correlated. -/
theorem mean_failure (best : ∀ ts, seriesChance k hk U ts =
    ((D+1-slotsUsed J k ts : ℕ) : ℝ) / (D+1 : ℕ))
    (ts : List (Word P × ℝ → ℕ)) (meas : ∀ T ∈ ts, Measurable T)
    (room : ∀ i, slotsUsed J k (ts.map fun T => T i) ≤ D) :
    (∫ i, 1 - seriesChance k hk U (ts.map fun T => T i) ∂source P) =
      (ts.map fun T => padMean P T J - padMean P T k).sum / ((D+1 : ℕ) : ℝ) := by
  have eq (i) := series_failure k hk U best (ts.map fun T => T i)
  simp_rw [eq,fun i => min_eq_left (Nat.le_succ_of_le (room i))]
  rw [integral_div]
  exact congrArg (fun x : ℝ => x / ((D+1 : ℕ) : ℝ)) (slots_average P k hk ts meas).2

#print axioms through_balance
#print axioms through_capacity
#print axioms best_series
#print axioms slots_average
#print axioms series_failure
#print axioms mean_failure

open scoped Classical in
theorem matched_series (ts : List ℕ) :
    let R := fun b : Recycling.Bath 1 D => reserveAt P.pc P.M_bh b.1.val
    let g := gibbs (hawkingBath P.pc P.M_bh P.hM_bh) (tapeHeat P.pc P.M_bh R)
    (∑ b : Recycling.Bath 1 D, if ∃ c, Through k hk U ts b c then g.prob b else 0) =
      seriesChance k hk U ts := by
  intro R g
  unfold g seriesChance
  simp_rw [tape_gibbs P.pc P.hM_bh R (tape_conserve P.pc P.M_bh)]

include time in
theorem failure_heat (lt : k < J) (room : J-k ≤ D)
    (best : ∀ ts, seriesChance k hk U ts =
      ((D+1-slotsUsed J k ts : ℕ) : ℝ) / (D+1 : ℕ)) (hm : Measurable T) :
    let fail := ∫ i, 1 - seriesChance k hk U [T i] ∂source P
    0 < fail ∧ MergeAt P k lt hm (price P.horMeasurer * (fail * ((D+1 : ℕ) : ℝ))) := by
  intro fail
  have room' : ∀ i, slotsUsed J k ([T].map fun S => S i) ≤ D := by
    intro i
    simp [slotsUsed]
    omega
  have eq : fail = (padMean P T J - padMean P T k) / ((D+1 : ℕ) : ℝ) := by
    simpa [fail] using mean_failure P k hk U best [T] (by simp [hm]) room'
  rw [eq,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨pos,le⟩ := merge_price P k hm time lt
  exact ⟨div_pos (pos_of_mul_pos_left (pos.trans_le le) (Real.log_pos one_lt_two).le)
    (by positivity),(merge_funded P k hm time lt).2⟩

#print axioms matched_series
#print axioms failure_heat

section Restoration

abbrev Tick (J : ℕ) := Fin (J+1) × Bool
abbrev LogState (J D : ℕ) := List (Tick J) × Recycling.Bath 1 D

def ticks {j : ℕ} (hj : j ≤ J) (ts : List ℕ) : List (Tick J) :=
  ts.map fun t => (⟨min t j,Nat.lt_succ_of_le ((min_le_right t j).trans hj)⟩,decide (t ≤ j))

def chronological (U : Equiv.Perm (ClockCell J D)) (x : Tick J) (b : Recycling.Bath 1 D) :=
  let y := U (x.1,x.2,b)
  ((y.1,y.2.1),y.2.2)

def forward (U : Equiv.Perm (ClockCell J D)) :
    List (Tick J) → Recycling.Bath 1 D → LogState J D
  | [], b => ([],b)
  | x :: xs, b =>
    let y := chronological U x b
    let z := forward U xs y.2
    (y.1 :: z.1,z.2)

def backward (U : Equiv.Perm (ClockCell J D)) :
    List (Tick J) → Recycling.Bath 1 D → LogState J D
  | [], b => ([],b)
  | x :: xs, b =>
    let z := backward U xs b
    let y := chronological U.symm x z.2
    (y.1 :: z.1,y.2)

theorem undo_tick (x : Tick J) (b : Recycling.Bath 1 D) :
    chronological U.symm (chronological U x b).1 (chronological U x b).2 = (x,b) := by
  simp [chronological]

def logGate (U : Equiv.Perm (ClockCell J D)) : Equiv.Perm (LogState J D) where
  toFun z := forward U z.1 z.2
  invFun z := backward U z.1 z.2
  left_inv := by
    rintro ⟨xs,b⟩
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      simp only [forward,backward,ih,undo_tick]
  right_inv := by
    rintro ⟨xs,b⟩
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      have inv := undo_tick U.symm x (backward U xs b).2
      simp only [Equiv.symm_symm] at inv
      simp only [backward,forward,inv,ih]

def logUnits (z : LogState J D) := (z.1.map fun x => x.1.val).sum + z.2.1.val

theorem log_conserve (law : ∀ z, units (U z) = units z) (z : LogState J D) :
    logUnits (logGate U z) = logUnits z := by
  obtain ⟨xs,b⟩ := z
  change logUnits (forward U xs b) = _
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have step := law (x.1,x.2,b)
    specialize ih (chronological U x b).2
    simp only [forward,logUnits,List.map_cons,List.sum_cons,chronological,units] at ih step ⊢
    omega

theorem log_through (ts : List ℕ) (b c : Recycling.Bath 1 D)
    (ok : Through k hk U ts b c) :
    logGate U (ticks (le_refl J) ts,b) = (ticks hk ts,c) := by
  change forward U (ticks (le_refl J) ts) b = _
  induction ts generalizing b with
  | nil => rw [show b = c from ok]; rfl
  | cons t ts ih =>
    obtain ⟨a,step,tail⟩ := ok
    specialize ih a tail
    unfold stamp at step
    simp only [ticks,List.map_cons,forward,chronological,step] at ih ⊢
    rw [ih]

variable {Bcap : ℕ}

abbrev Twin (J D Bcap : ℕ) := List (Tick J) × Recycling.Bath 1 D × Recycling.Bath 1 Bcap

def twinUnits (z : Twin J D Bcap) := logUnits (z.1,z.2.1) + z.2.2.1.val

/-- Undo the original timing merge, then replay it into a fresh sink.
The same permutation handles every list length without a trigger oracle. -/
def transfer (U : Equiv.Perm (ClockCell J D)) (V : Equiv.Perm (ClockCell J Bcap)) :
    Equiv.Perm (Twin J D Bcap) :=
  let e := (Equiv.prodAssoc (List (Tick J)) (Recycling.Bath 1 D) (Recycling.Bath 1 Bcap)).symm
  let f := ((Equiv.refl (List (Tick J))).prodCongr
    (Equiv.prodComm (Recycling.Bath 1 D) (Recycling.Bath 1 Bcap))).trans
      (Equiv.prodAssoc _ _ _).symm
  (e.trans (((logGate U).symm.prodCongr (Equiv.refl _)).trans e.symm)).trans
    (f.trans (((logGate V).prodCongr (Equiv.refl _)).trans f.symm))

theorem transfer_apply (V : Equiv.Perm (ClockCell J Bcap)) (z : Twin J D Bcap) :
    let a := (logGate U).symm (z.1,z.2.1)
    let b := logGate V (a.1,z.2.2)
    transfer U V z = (b.1,a.2,b.2) := rfl

theorem transfer_conserve (V : Equiv.Perm (ClockCell J Bcap))
    (law : ∀ z, units (U z) = units z) (other : ∀ z, units (V z) = units z)
    (z : Twin J D Bcap) : twinUnits (transfer U V z) = twinUnits z := by
  let a := (logGate U).symm (z.1,z.2.1)
  have old := log_conserve U law a
  rw [show logGate U a = (z.1,z.2.1) from (logGate U).apply_symm_apply _] at old
  have fresh := log_conserve V other (a.1,z.2.2)
  change twinUnits ((logGate V (a.1,z.2.2)).1,a.2,(logGate V (a.1,z.2.2)).2) = _
  unfold twinUnits logUnits at *
  dsimp only at old fresh ⊢
  omega

theorem transfer_success (V : Equiv.Perm (ClockCell J Bcap))
    (ts : List ℕ) {b c : Recycling.Bath 1 D} {s f : Recycling.Bath 1 Bcap}
    (old : Through k hk U ts b c) (fresh : Through k hk V ts s f) :
    transfer U V (ticks hk ts,c,s) = (ticks hk ts,b,f) := by
  have a := (logGate U).symm_apply_eq.mpr (log_through k hk U ts b c old).symm
  have d := log_through k hk V ts s f fresh
  simp only [transfer_apply,a,d]

theorem transfer_necessary (law : ∀ z, units (U z) = units z)
    (ts : List ℕ) {b c : Recycling.Bath 1 D} (old : Through k hk U ts b c)
    (W : Equiv.Perm (Twin J D Bcap)) (cons : ∀ z, twinUnits (W z) = twinUnits z)
    {s f : Recycling.Bath 1 Bcap} (back : W (ticks hk ts,c,s) = (ticks hk ts,b,f)) :
    f.1.val = s.1.val + slotsUsed J k ts := by
  have e := cons (ticks hk ts,c,s)
  rw [back] at e
  simp only [twinUnits,logUnits] at e
  have d := through_balance k hk U law ts b c old
  omega

open scoped Classical in
def restoreChance (W : Equiv.Perm (Twin J D Bcap)) (ts : List ℕ)
    (b c : Recycling.Bath 1 D) :=
  ∑ s : Recycling.Bath 1 Bcap, if ∃ f, W (ticks hk ts,c,s) = (ticks hk ts,b,f)
    then (gibbs center.bath Recycling.level).prob s else 0

/-- A single energy-conserving restoration works for every successful
history of the original gate. It is optimal even against competitors
chosen after the history is known. -/
theorem restore_series (law : ∀ z, units (U z) = units z) (Bcap : ℕ) :
    ∃ W : Equiv.Perm (Twin J D Bcap), (∀ z, twinUnits (W z) = twinUnits z) ∧
      ∀ ts b c, Through k hk U ts b c →
        (∀ s, (∃ f, W (ticks hk ts,c,s) = (ticks hk ts,b,f)) ↔
          s.1.val + slotsUsed J k ts ≤ Bcap) ∧
        restoreChance k hk W ts b c = ((Bcap+1-slotsUsed J k ts : ℕ) : ℝ) / (Bcap+1 : ℕ) ∧
        ∀ A : Equiv.Perm (Twin J D Bcap), (∀ z, twinUnits (A z) = twinUnits z) →
          restoreChance k hk A ts b c ≤ restoreChance k hk W ts b c := by
  classical
  obtain ⟨V,other,step⟩ := merge_path k hk Bcap
  let W := transfer U V
  have cons := transfer_conserve U V law other
  refine ⟨W,cons,?_⟩
  intro ts b c old
  have must (A : Equiv.Perm (Twin J D Bcap)) (keep : ∀ z, twinUnits (A z) = twinUnits z)
      (s : Recycling.Bath 1 Bcap) (ok : ∃ f, A (ticks hk ts,c,s) = (ticks hk ts,b,f)) :
      s.1.val + slotsUsed J k ts ≤ Bcap := by
    obtain ⟨f,h⟩ := ok
    rw [← transfer_necessary k hk U law ts old A keep h]
    exact Nat.le_of_lt_succ f.1.isLt
  have exactFit (s : Recycling.Bath 1 Bcap) :
      (∃ f, W (ticks hk ts,c,s) = (ticks hk ts,b,f)) ↔ s.1.val + slotsUsed J k ts ≤ Bcap := by
    refine ⟨must W cons s,?_⟩
    intro room
    obtain ⟨f,fresh⟩ := (through_capacity k hk V other step ts s).mpr room
    exact ⟨f,transfer_success k hk U V ts old fresh⟩
  refine ⟨exactFit,?_,?_⟩
  · let xs : List (Tape 1) := List.replicate (slotsUsed J k ts) (fun _ => false)
    have size : xs.length = slotsUsed J k ts := by simp [xs]
    have target := Recycling.survival (p := 1) one_pos xs Bcap
    rw [size] at target
    unfold restoreChance
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) target
    simp only [exactFit,Recycling.reuse_iff,size]
  · intro A keep
    apply Finset.sum_le_sum
    intro s _
    split
    next h => rw [ite_eq_left ((exactFit s).mpr (must A keep s h))]
    next => exact ite_nonneg ((gibbs center.bath Recycling.level).nonneg s) le_rfl

theorem history_recovered (ts vs : List ℕ) {b a c : Recycling.Bath 1 D}
    (old : Through k hk U ts b c) (other : Through k hk U vs a c)
    (eq : ticks hk ts = ticks hk vs) :
    ticks (le_refl J) ts = ticks (le_refl J) vs ∧ b = a := by
  have e := (logGate U).injective ((log_through k hk U ts b c old).trans
    ((congrArg (fun x => (x,c)) eq).trans (log_through k hk U vs a c other).symm))
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

/-- For an adjacent cutoff drop, each late record hides a binary
choice. All these choices give the same visible coarse list. -/
def lateSeries (n : ℕ) (x : Fin n → Bool) :=
  List.ofFn fun i => if x i then k+1 else k+2

theorem late_codes (n : ℕ) (x : Fin n → Bool) :
    slotsUsed (k+1) k (lateSeries k n x) = n ∧
    ticks (Nat.le_succ k) (lateSeries k n x) =
      List.replicate n ((Fin.last k).castSucc,false) ∧
    ticks (le_refl (k+1)) (lateSeries k n x) =
      List.ofFn (fun i => (Fin.last (k+1),x i)) := by
  have cost (i : Fin n) : min (if x i then k+1 else k+2) (k+1) -
      min (if x i then k+1 else k+2) k = 1 := by split <;> omega
  have short (i : Fin n) :
      ((ticks (Nat.le_succ k) [if x i then k+1 else k+2]).head (by simp [ticks])) =
      ((Fin.last k).castSucc,false) := by
    cases x i <;> simp [ticks,Fin.ext_iff]
  have long (i : Fin n) :
      ((ticks (le_refl (k+1)) [if x i then k+1 else k+2]).head (by simp [ticks])) =
      (Fin.last (k+1),x i) := by
    cases x i <;> simp [ticks,Fin.ext_iff]
  simp only [ticks,lateSeries,slotsUsed,List.map_ofFn,Function.comp_def]
  constructor
  · simp [cost,List.ofFn_const]
  constructor
  · rw [← List.ofFn_const]
    exact congrArg List.ofFn (funext short)
  · exact congrArg List.ofFn (funext long)

/-- The receiving system must distinguish all 2^n histories at
the same energy. E is measured in units of one bit charge. -/
theorem restoration_capacity {A : Type} [Fintype A] (E : A → ℝ) (s : A)
    (n : ℕ) (b : Recycling.Bath 1 D) (G : Equiv.Perm (ClockCell (k+1) D))
    (law : ∀ z, units (G z) = units z)
    (W : Equiv.Perm (LogState (k+1) D × A))
    (cons : ∀ z, (logUnits (W z).1 : ℝ) + E (W z).2 = logUnits z.1 + E z.2)
    (ok : ∀ x : Fin n → Bool, ∃ c a,
      Through k (Nat.le_succ k) G (lateSeries k n x) b c ∧
      W ((ticks (Nat.le_succ k) (lateSeries k n x),c),s) =
        ((ticks (Nat.le_succ k) (lateSeries k n x),b),a)) :
    2^n ≤ Nat.card {a // E a = E s + n} := by
  classical
  choose c a h eq using ok
  have level (x) : E (a x) = E s + n := by
    have d := through_balance k (Nat.le_succ k) G law _ _ _ (h x)
    rw [(late_codes k n x).1] at d
    have e := cons ((ticks (Nat.le_succ k) (lateSeries k n x),c x),s)
    rw [eq x] at e
    simp only [logUnits,d,Nat.cast_add] at e
    linarith
  let f : (Fin n → Bool) → {a // E a = E s + n} := fun x => ⟨a x,level x⟩
  have inj : Function.Injective f := by
    intro x y he
    have same := (late_codes k n x).2.1.trans (late_codes k n y).2.1.symm
    have ax : a x = a y := congrArg Subtype.val he
    have start := W.injective ((eq x).trans ((congrArg₂ Prod.mk
      (congrArg (fun z => (z,b)) same) ax).trans (eq y).symm))
    have cx : c x = c y := congrArg (fun z => z.1.2) start
    have hx := h x
    rw [cx] at hx
    have hist := (history_recovered k (Nat.le_succ k) G _ _ hx (h y) same).1
    rw [(late_codes k n x).2.2,(late_codes k n y).2.2] at hist
    funext i
    exact congrArg Prod.snd (congrFun (List.ofFn_injective hist) i)
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

#print axioms log_conserve
#print axioms log_through
#print axioms transfer_conserve
#print axioms transfer_success
#print axioms transfer_necessary
#print axioms restore_series
#print axioms history_recovered
#print axioms late_codes
#print axioms restoration_capacity

section Receiver

variable {A : Type} [Fintype A]

/-- Receiver energies are measured in units of one fixed bit charge.
All seeds at the specified energy must work under one permutation. -/
def RestoresLevel (E : A → ℝ) (u : ℝ) (n : ℕ) (b : Recycling.Bath 1 D)
    (c : (Fin n → Bool) → Recycling.Bath 1 D) :=
  ∃ W : Equiv.Perm (Recycling.Bath 1 D × A),
    (∀ z, ((W z).1.1.val : ℝ) + E (W z).2 = z.1.1.val + E z.2) ∧
    ∀ x (s : A), E s = u → (W (c x,s)).1 = b

def statesAt (E : A → ℝ) (u : ℝ) := Nat.card {s // E s = u}

theorem restore_level_iff (E : A → ℝ) (u : ℝ) (n : ℕ) (b : Recycling.Bath 1 D)
    (c : (Fin n → Bool) → Recycling.Bath 1 D)
    (inj : Function.Injective c) (rise : ∀ x, (c x).1.val = b.1.val + n) :
    RestoresLevel E u n b c ↔ 2^n * statesAt E u ≤ statesAt E (u+n) := by
  classical
  let I := (Fin n → Bool) × {s // E s = u}
  let O := {s // E s = u+n}
  have count : Fintype.card I = 2^n * statesAt E u := by
    simp [I,statesAt,Nat.card_eq_fintype_card]
  have target : Fintype.card O = statesAt E (u+n) := by
    simp [O,statesAt,Nat.card_eq_fintype_card]
  rw [← count,← target]
  constructor
  · rintro ⟨W,law,back⟩
    have output (i : I) : E (W (c i.1,i.2.val)).2 = u+n := by
      have h := law (c i.1,i.2.val)
      rw [back _ _ i.2.property] at h
      simp only [rise,i.2.property,Nat.cast_add] at h
      linarith
    let f : I → O := fun i => ⟨_,output i⟩
    apply Fintype.card_le_of_injective f
    intro i j eq
    have same := W.injective (show W (c i.1,i.2.val) = W (c j.1,j.2.val) from
      Prod.ext ((back _ _ i.2.property).trans (back _ _ j.2.property).symm)
        (congrArg Subtype.val eq))
    exact Prod.ext (inj (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))
  · intro room
    let f : I ↪ O := Classical.choice (Function.Embedding.nonempty_of_card_le room)
    let H := fun z : Recycling.Bath 1 D × A => (z.1.1.val : ℝ) + E z.2
    let shell := fun z => H z = b.1.val + (u+n)
    let src : I → Subtype shell := fun i => ⟨(c i.1,i.2.val),by
      simp only [shell,H,rise,Nat.cast_add,i.2.property]; ring⟩
    let dst : I → Subtype shell := fun i => ⟨(b,(f i).val),by
      simp only [shell,H,(f i).property]⟩
    have hi : Function.Injective src := by
      intro i j eq
      have e := congrArg Subtype.val eq
      exact Prod.ext (inj (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
    have ho : Function.Injective dst := by
      intro i j eq
      exact f.injective (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val eq)))
    obtain ⟨V,ok⟩ := Equiv.Perm.exists_extending_pair src dst hi ho
    let W := V.extendDomain (Equiv.refl (Subtype shell))
    refine ⟨W,?_,?_⟩
    · intro z
      by_cases hz : shell z
      · have e : W z = (V ⟨z,hz⟩).val :=
          Equiv.Perm.extendDomain_apply_image V (Equiv.refl _) ⟨z,hz⟩
        rw [e]
        exact (V ⟨z,hz⟩).property.trans hz.symm
      · have e : W z = z := Equiv.Perm.extendDomain_apply_not_subtype V (Equiv.refl _) hz
        rw [e]
    · intro x s hs
      let i : I := (x,⟨s,hs⟩)
      have e : W (c x,s) = (V (src i)).val :=
        Equiv.Perm.extendDomain_apply_image V (Equiv.refl _) (src i)
      rw [e,ok]

theorem late_level_iff (E : A → ℝ) (u : ℝ) (n : ℕ) (b : Recycling.Bath 1 D)
    (G : Equiv.Perm (ClockCell (k+1) D)) (law : ∀ z, units (G z) = units z)
    (c : (Fin n → Bool) → Recycling.Bath 1 D)
    (ok : ∀ x, Through k (Nat.le_succ k) G (lateSeries k n x) b (c x)) :
    RestoresLevel E u n b c ↔ 2^n * statesAt E u ≤ statesAt E (u+n) := by
  apply restore_level_iff
  · intro x y eq
    have hx := ok x
    rw [eq] at hx
    have same := (late_codes k n x).2.1.trans (late_codes k n y).2.1.symm
    have hist := (history_recovered k (Nat.le_succ k) G _ _ hx (ok y) same).1
    rw [(late_codes k n x).2.2,(late_codes k n y).2.2] at hist
    funext i
    exact congrArg Prod.snd (congrFun (List.ofFn_injective hist) i)
  · intro x
    rw [through_balance k (Nat.le_succ k) G law _ _ _ (ok x),(late_codes k n x).1]


theorem area_capacity (pc : PhysicalConstants) {M : ℝ} (hmass : 0 < M)
    (a r n : ℕ) (ha : 0 < a) :
    2^n * a ≤ r ↔ 0 < r ∧ jacobsonEta pc *
      (horizonArea pc (bitMass pc M n) - horizonArea pc M) ≤
        Real.log r - Real.log a := by
  rw [bit_area pc hmass]
  by_cases hr : 0 < r
  · rw [and_iff_right hr,le_sub_iff_add_le]
    have eq : n * Real.log 2 + Real.log a = Real.log (((2^n*a : ℕ) : ℝ)) := by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity)
        (by positivity),Real.log_pow]
    rw [eq,Real.log_le_log_iff (by positivity) (by positivity)]
    exact Nat.cast_le.symm
  · exact iff_of_false (fun h => hr (lt_of_lt_of_le (by positivity) h)) (fun h => hr h.1)

theorem restore_area_iff (pc : PhysicalConstants) {M : ℝ} (hmass : 0 < M)
    (E : A → ℝ) (u : ℝ) (live : 0 < statesAt E u) (n : ℕ) (b : Recycling.Bath 1 D)
    (G : Equiv.Perm (ClockCell (k+1) D)) (law : ∀ z, units (G z) = units z)
    (c : (Fin n → Bool) → Recycling.Bath 1 D)
    (ok : ∀ x, Through k (Nat.le_succ k) G (lateSeries k n x) b (c x)) :
    RestoresLevel E u n b c ↔ 0 < statesAt E (u+n) ∧
      jacobsonEta pc * (horizonArea pc (bitMass pc M n) - horizonArea pc M) ≤
        Real.log (statesAt E (u+n)) - Real.log (statesAt E u) :=
  (late_level_iff k E u n b G law c ok).trans (area_capacity pc hmass _ _ _ live)

#print axioms restore_level_iff
#print axioms late_level_iff
#print axioms area_capacity
#print axioms restore_area_iff

end Receiver

section Anchor

/- The pattern returns to its starting state. Each isolated anchor
reset has the same fine and coarse laws. External input covers heat
and the change in stored energy. Duration is a local reading. -/
include time in
theorem anchor_power {X : Type} (orbit : Equiv.Perm X) (x : X) (energy : X → ℝ)
    (n : ℕ) (active : 0 < n) (cycle : orbit^[n] x = x)
    (lt : k < J) (hm : Measurable T) (input heat : ℕ → ℝ)
    (reset : ∀ i < n, MergeAt P k lt hm (heat i))
    (balance : ∀ i < n, input i = heat i + (energy (orbit^[i+1] x) - energy (orbit^[i] x)))
    (duration : ℝ) (elapsed : 0 < duration) :
    let loss := shannonEntropy (timedLaw P J hm) - shannonEntropy (timedLaw P k hm)
    let rate := (n : ℝ) / duration
    0 < rate * (P.horMeasurer.bath.kT * loss) ∧
      rate * (P.horMeasurer.bath.kT * loss) ≤ (∑ i ∈ Finset.range n, input i) / duration := by
  intro loss rate
  have pos : 0 < loss := (merge_price P k hm time lt).1
  have total : (∑ i ∈ Finset.range n, input i) = ∑ i ∈ Finset.range n, heat i := by
    rw [Finset.sum_congr rfl (fun i hi => balance i (Finset.mem_range.mp hi)),
      Finset.sum_add_distrib,Finset.sum_range_sub (fun i => energy (orbit^[i] x)),cycle]
    simp
  have lower : (n : ℝ) * (P.horMeasurer.bath.kT * loss) ≤ ∑ i ∈ Finset.range n, heat i := by
    have le := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
      (merge_iff P k hm lt (heat i)).mp (reset i (Finset.mem_range.mp hi))
    simpa [loss] using le
  refine ⟨mul_pos (div_pos (Nat.cast_pos.mpr active) elapsed)
    (mul_pos P.horMeasurer.bath.kT_pos pos),?_⟩
  unfold rate
  rw [total,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right lower elapsed.le

#print axioms anchor_power

/-- Multiplication by i retains the whole phase and advances a quarter turn. -/
def quarterTurn : Equiv.Perm ℂ where
  toFun z := z * Complex.I
  invFun z := -(z * Complex.I)
  left_inv z := by simp [mul_assoc]
  right_inv z := by simp [mul_assoc]

theorem phase_orbit (z : ℂ) :
    ‖quarterTurn z‖ = ‖z‖ ∧ quarterTurn^[4] z = z ∧
    (quarterTurn z).re = -z.im ∧ (quarterTurn^[2] z).re = -z.re := by
  change ‖z * Complex.I‖ = _ ∧ (((z * Complex.I) * Complex.I) * Complex.I) * Complex.I = _ ∧
    (z * Complex.I).re = _ ∧ ((z * Complex.I) * Complex.I).re = _
  simp [mul_assoc]

/-- A real projection closes under a complex multiplier precisely when
the unobserved quadrature does not contribute to the next reading. -/
theorem phase_prediction (u : ℂ) :
    (∃ f : ℝ → ℝ, ∀ z : ℂ, f z.re = (z*u).re) ↔ u.im = 0 := by
  constructor
  · rintro ⟨f,h⟩
    have a := h 0
    have b := h Complex.I
    simp at a b
    linarith
  · intro h
    exact ⟨fun x => x * u.re,fun z => by simp [Complex.mul_re,h]⟩

theorem phase_pair : Function.Injective (fun z : ℂ => (z.re,(quarterTurn z).re)) := by
  intro z w eq
  simp only [Prod.mk.injEq,(phase_orbit _).2.2.1,neg_inj] at eq
  exact Complex.ext eq.1 eq.2

open Unification.RootNineFourths Whole in
theorem internal_duration {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n) (alg : BilinearAlg ℝ law ι)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (throughput duration : ℝ) (positive : 0 < throughput)
    (budget : (Fintype.card ι : ℝ) ≤ throughput * duration) :
    ω.c * (n : ℝ)^((9:ℝ)/4) / throughput ≤ duration := by
  rw [div_le_iff₀ positive,mul_comm duration]
  exact (ω.rankLower n hn).trans ((Nat.cast_le.mpr
    (separatedRank_le_card_of_linearContains r alg)).trans budget)

#print axioms phase_orbit
#print axioms phase_prediction
#print axioms phase_pair
#print axioms internal_duration

include time in
theorem phase_anchor (z : ℂ) (lt : k < J) (hm : Measurable T) (input heat : ℕ → ℝ)
    (reset : ∀ i < 4, MergeAt P k lt hm (heat i))
    (balance : ∀ i < 4, input i = heat i +
      (‖quarterTurn^[i+1] z‖^2 - ‖quarterTurn^[i] z‖^2))
    (duration : ℝ) (elapsed : 0 < duration) :
    let loss := shannonEntropy (timedLaw P J hm) - shannonEntropy (timedLaw P k hm)
    0 < (4 / duration) * (P.horMeasurer.bath.kT * loss) ∧
      (4 / duration) * (P.horMeasurer.bath.kT * loss) ≤
        (∑ i ∈ Finset.range 4, input i) / duration := by
  simpa only [Nat.cast_ofNat] using anchor_power P k time quarterTurn z (fun w => ‖w‖^2)
    4 (by decide) (phase_orbit z).2.1 lt hm input heat reset balance duration elapsed

#print axioms phase_anchor

section PhaseRecord

/-- Four equally weighted phases. The real sign is the anchor's bit. -/
abbrev Signs := Bool × Bool

def signAmp (b : Bool) : ℝ := if b then 1 else -1

def wavePoint (q : Signs) : ℂ := ⟨signAmp q.1,signAmp q.2⟩

def spin : Equiv.Perm Signs where
  toFun q := (!q.2,q.1)
  invFun q := (q.2,!q.1)
  left_inv q := by simp
  right_inv q := by simp

theorem spin_phase (q : Signs) :
    wavePoint (spin q) = quarterTurn (wavePoint q) ∧
    (0 < (wavePoint q).re ↔ q.1 = true) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> constructor
  all_goals try apply Complex.ext
  all_goals norm_num [spin,wavePoint,signAmp,quarterTurn]

def phaseBit (t : ℕ) (q : Signs) := ((spin ^ t) q).1
def phaseLog (n : ℕ) (q : Signs) : Fin n → Bool := fun i => phaseBit i.val q

theorem phase_read (t : ℕ) (q : Signs) :
    (0 < (quarterTurn^[t] (wavePoint q)).re ↔ phaseBit t q = true) := by
  have eq : wavePoint ((spin ^ t) q) = quarterTurn^[t] (wavePoint q) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,(spin_phase _).1,ih,Function.iterate_succ_apply']
  rw [← eq]
  exact (spin_phase _).2

theorem phase_bit_law (t : ℕ) :
    pushDist (phaseBit t) ProbDist.uniform = ProbDist.uniformBit := by
  ext b
  rw [pushDist_prob,Finset.sum_filter]
  let f := fun q : Signs => if q.1 = b then (ProbDist.uniform : ProbDist Signs).prob q else 0
  change (∑ q : Signs, f ((spin ^ t) q)) = _
  rw [Equiv.sum_comp (spin ^ t) f]
  cases b <;> norm_num [f,Signs,Fintype.sum_prod_type,Fintype.sum_bool,ProbDist.uniformBit,
    ProbDist.uniform]

theorem phase_log_inj (n : ℕ) (hn : 2 ≤ n) : Function.Injective (phaseLog n) := by
  intro x y e
  have a := congrFun e ⟨0,by omega⟩
  have b := congrFun e ⟨1,by omega⟩
  change x.1 = y.1 at a
  change (!x.2) = (!y.2) at b
  exact Prod.ext a (by simpa using b)

theorem phase_log_entropy (n : ℕ) (hn : 2 ≤ n) :
    shannonEntropy (pushDist (phaseLog n) ProbDist.uniform) = 2 * Real.log 2 := by
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr (phase_log_inj n hn).injOn,
    shannonEntropy_uniform]
  have size : (Fintype.card Signs : ℝ) = 2^2 := by norm_num [Signs]
  rw [size,Real.log_pow]
  norm_num

def Clearable {X : Type} [Fintype X] [DecidableEq X] (bath : ThermalBath)
    (p : ProbDist X) (blank : X) (Q : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := X) bath, d.initial = p ∧
    d.final = ProbDist.pointMass blank ∧ d.heat ≤ Q

theorem clearable_iff {X : Type} [Fintype X] [DecidableEq X] (bath : ThermalBath)
    (p : ProbDist X) (blank : X) (Q : ℝ) :
    Clearable bath p blank Q ↔ bath.kT * shannonEntropy p ≤ Q := by
  have z := shannonEntropy_pointMass blank
  constructor
  · rintro ⟨d,a,b,c⟩
    have le := heat_ge_of_second_law d
    rw [a,b,z,sub_zero] at le
    exact le.trans c
  · intro h
    exact ⟨⟨p,ProbDist.pointMass blank,Q,
      second_law_of_heat_ge_entropy_drop _ _ (by rw [z,sub_zero]; exact h)⟩,rfl,rfl,le_rfl⟩

def SeparateClears (bath : ThermalBath) (n : ℕ) (Q : ℝ) :=
  ∃ q : ℕ → ℝ, (∀ t < n, Clearable bath (pushDist (phaseBit t) ProbDist.uniform) false (q t)) ∧
    (∑ t ∈ Finset.range n, q t) ≤ Q

theorem separate_clears_iff (bath : ThermalBath) (n : ℕ) (Q : ℝ) :
    SeparateClears bath n Q ↔ n * (bath.kT * Real.log 2) ≤ Q := by
  unfold SeparateClears
  simp_rw [clearable_iff,phase_bit_law,shannonEntropy_uniformBit]
  constructor
  · rintro ⟨q,le,h⟩
    have low := Finset.sum_le_sum (s := Finset.range n) fun i hi => le i (Finset.mem_range.mp hi)
    simpa using low.trans h
  · intro h
    exact ⟨fun _ => _,fun _ _ => le_rfl,by simpa using h⟩

theorem joint_clear_iff (bath : ThermalBath) (n : ℕ) (hn : 2 ≤ n) (Q : ℝ) :
    Clearable bath (pushDist (phaseLog n) ProbDist.uniform) (fun _ => false) Q ↔
      2 * (bath.kT * Real.log 2) ≤ Q := by
  rw [clearable_iff,phase_log_entropy n hn,mul_left_comm]

/-- Retain a chosen reading of the final phase while clearing the log.
The endpoint laws include correlations between that reading and the log. -/
def Assisted {Y : Type} [Fintype Y] [DecidableEq Y] (bath : ThermalBath)
    (n : ℕ) (read : Signs → Y) (Q : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := Y × (Fin n → Bool)) bath,
    d.initial = pushDist (fun q => (read ((spin ^ n) q),phaseLog n q)) ProbDist.uniform ∧
    d.final = pushDist (fun q => (read ((spin ^ n) q),fun _ => false)) ProbDist.uniform ∧
    d.heat ≤ Q

theorem assisted_iff {Y : Type} [Fintype Y] [DecidableEq Y] (bath : ThermalBath)
    (n : ℕ) (hn : 2 ≤ n) (read : Signs → Y) (Q : ℝ) :
    Assisted bath n read Q ↔ bath.kT * (2 * Real.log 2 -
      shannonEntropy (pushDist (fun q => read ((spin ^ n) q)) ProbDist.uniform)) ≤ Q := by
  let f := fun q => (read ((spin ^ n) q),phaseLog n q)
  let g := fun y : Y => (y,fun _ : Fin n => false)
  let h := fun q => read ((spin ^ n) q)
  have fi : Function.Injective f := fun _ _ e => phase_log_inj n hn (congrArg Prod.snd e)
  have gi : Function.Injective g := fun _ _ e => congrArg Prod.fst e
  have a : shannonEntropy (pushDist f ProbDist.uniform) = 2 * Real.log 2 := by
    rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr fi.injOn,← phase_log_entropy n hn,
      (shannonEntropy_push_eq_iff_injOn _ _).mpr (phase_log_inj n hn).injOn]
  have b : shannonEntropy (pushDist (g ∘ h) ProbDist.uniform) =
      shannonEntropy (pushDist h ProbDist.uniform) := by
    rw [← pushDist_pushDist,(shannonEntropy_push_eq_iff_injOn _ _).mpr gi.injOn]
  rw [← a,← b]
  constructor
  · rintro ⟨d,x,y,le⟩
    have low := heat_ge_of_second_law d
    rw [x,y] at low
    exact low.trans le
  · intro le
    exact ⟨⟨_,_,Q,second_law_of_heat_ge_entropy_drop _ _ le⟩,rfl,rfl,le_rfl⟩

theorem one_read_iff (bath : ThermalBath) (n : ℕ) (hn : 2 ≤ n) (Q : ℝ) :
    Assisted bath n Prod.fst Q ↔ bath.kT * Real.log 2 ≤ Q := by
  rw [assisted_iff bath n hn]
  change bath.kT * (2 * Real.log 2 - shannonEntropy
    (pushDist (phaseBit n) ProbDist.uniform)) ≤ Q ↔ _
  rw [phase_bit_law,shannonEntropy_uniformBit]
  ring_nf

theorem full_phase_free (bath : ThermalBath) (n : ℕ) (hn : 2 ≤ n) :
    Assisted bath n id 0 := by
  rw [assisted_iff bath n hn]
  change bath.kT * (2 * Real.log 2 - shannonEntropy (pushDist (spin ^ n) ProbDist.uniform)) ≤ 0
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr
    (spin ^ n).injective.injOn,← phase_log_entropy n hn,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr (phase_log_inj n hn).injOn]
  simp

/-- The anchor writes the sign and advances the phase. The new
imaginary sign is the previous real sign, so it can clear the anchor
without reversing the motion. -/
def takeSign : Equiv.Perm (Signs × Bool) where
  toFun x := (spin x.1,x.2 ^^ x.1.1)
  invFun x := (spin.symm x.1,x.2 ^^ x.1.2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_inv := by rintro ⟨⟨a,b⟩,c⟩; cases a <;> cases b <;> cases c <;> rfl

def clearSign : Equiv.Perm (Signs × Bool) where
  toFun x := (x.1,x.2 ^^ x.1.2)
  invFun x := (x.1,x.2 ^^ x.1.2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; cases b <;> cases c <;> rfl
  right_inv := by rintro ⟨⟨a,b⟩,c⟩; cases b <;> cases c <;> rfl

theorem phase_stream (n : ℕ) (q : Signs) :
    let gate := takeSign.trans clearSign
    let x := gate^[n] (q,false)
    x = ((spin ^ n) q,false) ∧ (takeSign x).2 = phaseBit n q ∧
      gate^[4] x = x := by
  intro gate x
  have step (s : Signs) : gate (s,false) = (spin s,false) := by
    rcases s with ⟨a,b⟩
    cases a <;> rfl
  have loop (s : Signs) : gate^[4] (s,false) = (s,false) := by
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have eq (j : ℕ) : gate^[j] (q,false) = ((spin ^ j) q,false) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,step,pow_succ',Equiv.Perm.mul_apply]
  have e : x = ((spin ^ n) q,false) := eq n
  rw [e]
  exact ⟨rfl,by simp [takeSign,phaseBit],loop _⟩

theorem streaming_zero_heat (bath : ThermalBath) (n : ℕ) :
    let gate := takeSign.trans clearSign
    let before := fun q : Signs => gate^[n] (q,false)
    let written := takeSign ∘ before
    let after := clearSign ∘ written
    ∃ d : ThermodynamicProcess (Ω := Signs × Bool) bath,
      d.initial = pushDist written ProbDist.uniform ∧
      d.final = pushDist after ProbDist.uniform ∧ d.heat = 0 := by
  intro gate before written after
  have inj : Function.Injective before := by
    intro x y eq
    exact congrArg Prod.fst ((gate.injective.iterate n) eq)
  have read := takeSign.injective.comp inj
  have undo := clearSign.injective.comp read
  refine ⟨⟨pushDist written ProbDist.uniform,pushDist after ProbDist.uniform,0,
    second_law_of_heat_ge_entropy_drop _ _ ?_⟩,rfl,rfl,rfl⟩
  have r : Function.Injective written := read
  have u : Function.Injective after := undo
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr r.injOn,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr u.injOn,sub_self,mul_zero]

#print axioms phase_read
#print axioms phase_bit_law
#print axioms phase_log_entropy
#print axioms separate_clears_iff
#print axioms joint_clear_iff
#print axioms assisted_iff
#print axioms one_read_iff
#print axioms full_phase_free
#print axioms phase_stream
#print axioms streaming_zero_heat

section RelativePhase

variable {Mode Sample : Type}

/-- Each complex amplitude is fixed during the observation window.
The multiplier gives its phase relative to the reference at a sample.
The readout keeps one real coordinate per resolved mode. -/
def projections (ρ : Mode → Sample → ℂ) (z : Mode → ℂ) :=
  fun i t => (z i * ρ i t).re

def transverse (a b : ℂ) := a.re * b.im - a.im * b.re

theorem phase_axes [Nonempty Sample] (ρ : Mode → Sample → ℂ)
    (unit : ∀ i t, ‖ρ i t‖ = 1) :
    Function.Injective (projections ρ) ↔
      ∀ i, ∃ t u, transverse (ρ i t) (ρ i u) ≠ 0 := by
  classical
  constructor
  · intro inj i
    by_contra! h
    obtain ⟨t⟩ := ‹Nonempty Sample›
    let a := ρ i t
    let v : ℂ := ⟨a.im,a.re⟩
    let z := fun j => if j = i then v else (0 : ℂ)
    have invisible : projections ρ z = projections ρ 0 := by
      funext j u
      by_cases e : j = i
      · subst j
        have d := h t u
        simp only [transverse] at d
        simp [projections,z,v,a,Complex.mul_re]
        linarith
      · simp [projections,z,e]
    have zero : v = 0 := by simpa [z] using congrFun (inj invisible) i
    have az : ρ i t = 0 := Complex.ext (congrArg Complex.im zero) (congrArg Complex.re zero)
    simpa [az] using unit i t
  · intro axes z w eq
    funext i
    obtain ⟨t,u,ne⟩ := axes i
    have h := congrFun (congrFun eq i) t
    have g := congrFun (congrFun eq i) u
    simp only [projections,Complex.mul_re] at h g
    apply Complex.ext
    · apply mul_left_cancel₀ ne
      unfold transverse
      linear_combination (ρ i u).im * h - (ρ i t).im * g
    · apply mul_left_cancel₀ ne
      unfold transverse
      linear_combination (ρ i u).re * h - (ρ i t).re * g

theorem quarter_axes (Mode : Type) :
    Function.Injective (projections (fun (_ : Mode) (b : Bool) =>
      if b then Complex.I else 1)) := by
  rw [phase_axes _ (by intro i t; cases t <;> simp)]
  intro i
  exact ⟨false,true,by simp [transverse]⟩

theorem locked_blind [Nonempty Mode] [Nonempty Sample] (ρ : Mode → Sample → ℂ)
    (unit : ∀ i t, ‖ρ i t‖ = 1) (fixed : ∀ i t u, ρ i t = ρ i u) :
    ¬ Function.Injective (projections ρ) := by
  intro inj
  obtain ⟨i⟩ := ‹Nonempty Mode›
  obtain ⟨t,u,ne⟩ := (phase_axes ρ unit).mp inj i
  apply ne
  rw [fixed i t u,transverse]
  ring

theorem real_quarter (x y : ℝ) :
    quarterTurn (⟨x,y⟩ : ℂ) = ⟨-y,x⟩ := by
  apply Complex.ext <;> simp [quarterTurn]

#print axioms phase_axes
#print axioms quarter_axes
#print axioms locked_blind
#print axioms real_quarter

/-- An integer label for an arbitrary choice of origin. Each mode
uses its own phase advance. Only the relative amplitude is registered. -/
def relative (u : Mode → ℂ) (e : ℤ) (z : Mode → ℂ) :=
  fun i => z i * (u i)^(-e)

def readings (ρ : Mode → Sample → ℂ) (u : Mode → ℂ) (e : ℤ) (z : Mode → ℂ) :=
  projections ρ (relative u e z)

theorem origin_shift (ρ : Mode → Sample → ℂ) (u : Mode → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (e d : ℤ) (z : Mode → ℂ) :
    readings ρ u (e+d) (fun i => z i * (u i)^d) = readings ρ u e z := by
  apply congrArg (projections ρ)
  funext i
  have ne : u i ≠ 0 := fun h => by simpa [h] using hu i
  simp only [relative,mul_assoc,← zpow_add₀ ne,show d + -(e+d) = -e by ring]

theorem same_record_iff [Nonempty Sample] (ρ : Mode → Sample → ℂ)
    (unit : ∀ i t, ‖ρ i t‖ = 1)
    (axes : ∀ i, ∃ t v, transverse (ρ i t) (ρ i v) ≠ 0)
    (u : Mode → ℂ) (hu : ∀ i, ‖u i‖ = 1) (e f : ℤ) (z w : Mode → ℂ) :
    readings ρ u e z = readings ρ u f w ↔
      w = fun i => z i * (u i)^(f-e) := by
  constructor
  · intro eq
    have same := (phase_axes ρ unit).mpr axes eq
    funext i
    have h := congrFun same i
    have ne : u i ≠ 0 := fun h => by simpa [h] using hu i
    have b := congrArg (fun x => x * (u i)^f) h
    simpa only [relative,mul_assoc,← zpow_add₀ ne,neg_add_cancel,zpow_zero,mul_one,
      show -e+f = f-e by ring] using b.symm
  · rintro rfl
    simpa using (origin_shift ρ u hu e (f-e) z).symm

/-- Even a decoder with the entire record cannot assign an absolute
origin to every realization. A local first firing remains definable. -/
theorem no_absolute_origin (ρ : Mode → Sample → ℂ) (u : Mode → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (z : Mode → ℂ) :
    ¬ ∃ decode : (Mode → Sample → ℝ) → ℤ, ∀ e : ℤ,
      decode (readings ρ u e (fun i => z i * (u i)^e)) = e := by
  rintro ⟨decode,h⟩
  have fixed (e : ℤ) : decode (readings ρ u 0 z) = e := by
    simpa only [zero_add] using (congrArg decode (origin_shift ρ u hu 0 e z)).symm.trans
      (by simpa only [zero_add] using h e)
  exact zero_ne_one ((fixed 0).symm.trans (fixed 1))

#print axioms origin_shift
#print axioms same_record_iff
#print axioms no_absolute_origin

end RelativePhase

section Driven

def signedSpin (b : Bool) : Equiv.Perm Signs := if b then spin.symm else spin

theorem drive_phase (b : Bool) (q : Signs) :
    wavePoint (signedSpin b q) = wavePoint q * (if b then -Complex.I else Complex.I) ∧
    ‖wavePoint (signedSpin b q)‖ = ‖wavePoint q‖ := by
  have eq : wavePoint (signedSpin b q) =
      wavePoint q * (if b then -Complex.I else Complex.I) := by
    rcases q with ⟨x,y⟩
    cases b <;> cases x <;> cases y <;> apply Complex.ext <;>
      norm_num [signedSpin,spin,wavePoint,signAmp]
  exact ⟨eq,by rw [eq,norm_mul]; cases b <;> simp⟩

theorem drive_step_inj : Function.Injective
    (fun z : Signs × Bool => (signedSpin z.2 z.1,z.1.1)) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,d⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases d <;> decide

def driven : (n : ℕ) → Signs × Tape n → Signs × Tape n
  | 0, z => z
  | n+1, z =>
    let next := driven n (signedSpin (z.2 0) z.1,Fin.tail z.2)
    (next.1,Fin.cons z.1.1 next.2)

theorem driven_inj (n : ℕ) : Function.Injective (driven n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    rintro ⟨q,x⟩ ⟨r,y⟩ eq
    have head := congrFun (congrArg Prod.snd eq) 0
    simp only [driven,Fin.cons_zero] at head
    have rest : (signedSpin (x 0) q,Fin.tail x) = (signedSpin (y 0) r,Fin.tail y) := by
      apply ih
      apply Prod.ext
      · simpa only [driven] using congrArg Prod.fst eq
      funext i
      simpa only [driven,Fin.cons_succ] using congrFun (congrArg Prod.snd eq) i.succ
    have first : (q,x 0) = (r,y 0) :=
      drive_step_inj (Prod.ext (Prod.mk.inj rest).1 head)
    refine Prod.ext (Prod.mk.inj first).1 ?_
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd first
    | succ i => exact congrFun (congrArg Prod.snd rest) i

def finish : (n : ℕ) → Tape n → Equiv.Perm Signs
  | 0, _ => Equiv.refl _
  | n+1, x => (signedSpin (x 0)).trans (finish n (Fin.tail x))

theorem driven_final (n : ℕ) (z : Signs × Tape n) :
    (driven n z).1 = finish n z.2 z.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [driven,finish]; exact ih _

def hiddenInput (n : ℕ) (z : Signs × Tape n) := ((driven n z).1,z.2)

theorem drive_independent (n : ℕ) (p : ProbDist (Tape n)) :
    pushDist (hiddenInput n) (ProbDist.uniform.prod p) = ProbDist.uniform.prod p := by
  ext z
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single z.2]
  · let f := fun q : Signs => if q = z.1 then
      (ProbDist.uniform : ProbDist Signs).prob q * p.prob z.2 else 0
    have e : (∑ q, f (finish n z.2 q)) = ∑ q, f q := Equiv.sum_comp _ f
    have h : (∑ q, f q) = (ProbDist.uniform.prod p).prob z := by simp [f,ProbDist.prod]
    rw [h] at e
    simpa [f,hiddenInput,driven_final,ProbDist.prod,ProbDist.uniform,Prod.ext_iff] using e
  · intro x _ ne
    simp [hiddenInput,Prod.ext_iff,ne]
  · simp

variable {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}

def driveStart (read : Tape n → Y) (z : Signs × Tape n) :=
  (((driven n z).1,read z.2),(driven n z).2)

def driveEnd (read : Tape n → Y) (z : Signs × Tape n) :=
  (((driven n z).1,read z.2),fun _ : Fin n => false)

def DriveReset (bath : ThermalBath) (p : ProbDist (Tape n)) (read : Tape n → Y) (Q : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := (Signs × Y) × Tape n) bath,
    d.initial = pushDist (driveStart read) (ProbDist.uniform.prod p) ∧
    d.final = pushDist (driveEnd read) (ProbDist.uniform.prod p) ∧ d.heat ≤ Q

theorem drive_reset_iff (bath : ThermalBath) (p : ProbDist (Tape n)) (read : Tape n → Y) (Q : ℝ) :
    DriveReset bath p read Q ↔
      bath.kT * (shannonEntropy p - shannonEntropy (pushDist read p)) ≤ Q := by
  let init := (ProbDist.uniform : ProbDist Signs).prod p
  let f := fun z : Signs × Tape n => (z.1,read z.2)
  let g := fun a : Signs × Y => (a,fun _ : Fin n => false)
  have ginj : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have inj : Function.Injective (driveStart read) := by
    intro x y h
    apply driven_inj n
    exact Prod.ext (congrArg (fun z => z.1.1) h) (Prod.mk.inj h).2
  have eq : driveEnd read = g ∘ f ∘ hiddenInput n := rfl
  have fin : pushDist (driveEnd read) init =
      pushDist g ((ProbDist.uniform : ProbDist Signs).prod (pushDist read p)) := by
    unfold init
    rw [eq,← pushDist_pushDist,← pushDist_pushDist,drive_independent]
    exact congrArg (pushDist g) (pushDist_prod_map_snd _ _ read)
  have loss : shannonEntropy (pushDist (driveStart read) init) -
      shannonEntropy (pushDist (driveEnd read) init) =
      shannonEntropy p - shannonEntropy (pushDist read p) := by
    rw [fin,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
      (shannonEntropy_push_eq_iff_injOn _ _).mpr ginj.injOn]
    unfold init
    rw [shannonEntropy_prod,shannonEntropy_prod,add_sub_add_left_eq_sub]
  rw [← loss]
  constructor
  · rintro ⟨d,a,b,c⟩
    have low := heat_ge_of_second_law d
    rw [a,b] at low
    exact low.trans c
  · intro le
    exact ⟨⟨_,_,Q,second_law_of_heat_ge_entropy_drop _ _ le⟩,rfl,rfl,le_rfl⟩

theorem drive_uniform (bath : ThermalBath) (n : ℕ) (Q : ℝ) :
    DriveReset bath (ProbDist.uniform : ProbDist (Tape n)) (fun _ => ()) Q ↔
      bath.kT * Real.log 2 * n ≤ Q := by
  rw [drive_reset_iff,shannonEntropy_uniform]
  have z : pushDist (fun _ : Tape n => ()) ProbDist.uniform = ProbDist.pointMass () := by
    ext x
    simp [pushDist_prob,ProbDist.pointMass,ProbDist.sum_eq_one]
  rw [z,shannonEntropy_pointMass]
  simp [Tape,Real.log_pow,mul_comm,mul_assoc]

#print axioms drive_phase
#print axioms driven_inj
#print axioms drive_independent
#print axioms drive_reset_iff
#print axioms drive_uniform

theorem shared_drive (ω : RootNineFourths.ExternalOmegaNineFourths) (Q : ℝ) :
    let P := sharedMinimum ω
    DriveReset P.horMeasurer.bath (ProbDist.uniform : ProbDist (Tape P.flowChannels))
      (fun _ => ()) Q ↔ P.horMeasurer.deltaQ P.horNull ≤ Q := by
  intro P
  obtain ⟨_,_,_,_,_,_,paid,_⟩ := shared_minimum_spec ω
  have eq : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull :=
    (cycle_price P.horMeasurer P.flowChannels).symm.trans paid
  rw [drive_uniform,← eq,price]

#print axioms shared_drive

section Exposure

variable {Sample : Type}

/-- Each drive bit controls the imaginary sign of one mode. -/
def driveView (ρ : Fin n → Sample → ℂ) (x : Tape n) :=
  projections ρ (fun i => wavePoint (true,x i))

open scoped Classical in
def exposed (ρ : Fin n → Sample → ℂ) :=
  Finset.univ.filter fun i => ∃ t, (ρ i t).im ≠ 0

def visibleBits (S : Finset (Fin n)) (x : Tape n) : S → Bool := fun i => x i

theorem driveView_eq (ρ : Fin n → Sample → ℂ) (x y : Tape n) :
    driveView ρ x = driveView ρ y ↔ visibleBits (exposed ρ) x = visibleBits (exposed ρ) y := by
  classical
  constructor
  · intro h
    funext ⟨i,hi⟩
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hi).2
    have e := congrFun (congrFun h i) t
    change x i = y i
    simp only [driveView,projections,Complex.mul_re,wavePoint,sub_right_inj] at e
    have eq := mul_right_cancel₀ ht e
    cases a : x i <;> cases b : y i <;> first | rfl | norm_num [a,b,signAmp] at eq
  · intro h
    funext i t
    by_cases hz : (ρ i t).im = 0
    · simp [driveView,projections,Complex.mul_re,wavePoint,hz]
    have eq : x i = y i := congrFun h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hz⟩⟩
    simp [driveView,projections,eq]

theorem visible_uniform (S : Finset (Fin n)) :
    pushDist (visibleBits S) ProbDist.uniform = ProbDist.uniform := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)
  ext y
  let f := fun z : (S → Bool) × ({i // i ∉ S} → Bool) =>
    if z.1 = y then (Fintype.card (Tape n) : ℝ)⁻¹ else 0
  rw [pushDist_prob,Finset.sum_filter]
  change (∑ x, f (e x)) = _
  rw [Equiv.sum_comp e f,Fintype.sum_prod_type_right]
  have card : Fintype.card (Tape n) = Fintype.card (S → Bool) *
      Fintype.card ({i // i ∉ S} → Bool) := (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  simp only [f,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,card,Nat.cast_mul,ProbDist.uniform]
  field_simp

/-- Any finite encoding preserving exactly the distinctions of the real
measurements gives the same entropy, including for correlated input. -/
theorem view_entropy (ρ : Fin n → Sample → ℂ) (read : Tape n → Y)
    (faithful : ∀ x y, read x = read y ↔ driveView ρ x = driveView ρ y)
    (p : ProbDist (Tape n)) :
    shannonEntropy (pushDist read p) =
      shannonEntropy (pushDist (visibleBits (exposed ρ)) p) := by
  let v := visibleBits (exposed ρ)
  have mass (x : Tape n) : (pushDist read p).prob (read x) = (pushDist v p).prob (v x) := by
    rw [pushDist_prob,pushDist_prob]
    congr 1
    ext y
    simp only [Finset.mem_filter,faithful,driveView_eq,v]
  rw [shannonEntropy_eq_neg_sum,shannonEntropy_eq_neg_sum,
    sum_pushDist_mul read p (fun y => Real.log ((pushDist read p).prob y)),
    sum_pushDist_mul v p (fun y => Real.log ((pushDist v p).prob y))]
  simp only [mass,v]

theorem view_reset (bath : ThermalBath) (ρ : Fin n → Sample → ℂ) (read : Tape n → Y)
    (faithful : ∀ x y, read x = read y ↔ driveView ρ x = driveView ρ y) (Q : ℝ) :
    DriveReset bath ProbDist.uniform read Q ↔
      bath.kT * Real.log 2 * ((n : ℝ) - (exposed ρ).card) ≤ Q := by
  rw [drive_reset_iff,view_entropy ρ read faithful,visible_uniform,
    shannonEntropy_uniform,shannonEntropy_uniform]
  simp [Tape,Real.log_pow]
  ring_nf

/-- Sample through local tick d, with an independent first quarter turn
for each mode. A mode may have no turn in the sampled window. -/
def delayedAxes (delay : Fin n → ℕ) (d : ℕ) (i : Fin n) (t : Fin (d+1)) : ℂ :=
  if delay i ≤ t.val then Complex.I else 1

theorem delayed_exposure (delay : Fin n → ℕ) (d : ℕ) :
    exposed (delayedAxes delay d) = Finset.univ.filter (fun i => delay i ≤ d) := by
  classical
  ext i
  simp only [exposed,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨t,h⟩
    by_contra late
    have e : ¬delay i ≤ t.val := fun a => late (a.trans (Nat.le_of_lt_succ t.isLt))
    simp [delayedAxes,e] at h
  · intro h
    exact ⟨Fin.last d,by simp [delayedAxes,h]⟩

#print axioms driveView_eq
#print axioms visible_uniform
#print axioms view_entropy
#print axioms view_reset
#print axioms delayed_exposure

theorem shared_delayed_drive (ω : RootNineFourths.ExternalOmegaNineFourths)
    (delay : Fin (sharedMinimum ω).flowChannels → ℕ) (d : ℕ) (Q : ℝ) :
    let P := sharedMinimum ω
    let seen := Finset.univ.filter (fun i => delay i ≤ d)
    DriveReset P.horMeasurer.bath ProbDist.uniform (visibleBits seen) Q ↔
      P.horMeasurer.deltaQ P.horNull ≤ Q + price P.horMeasurer * seen.card := by
  intro P seen
  obtain ⟨_,_,_,_,_,_,paid,_⟩ := shared_minimum_spec ω
  have eq : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull :=
    (cycle_price P.horMeasurer P.flowChannels).symm.trans paid
  have faithful (x y) : visibleBits seen x = visibleBits seen y ↔
      driveView (delayedAxes delay d) x = driveView (delayedAxes delay d) y := by
    rw [driveView_eq,delayed_exposure]
  rw [view_reset _ _ _ faithful,delayed_exposure,mul_sub,sub_le_iff_le_add,← eq]
  rfl

#print axioms shared_delayed_drive

section Resolution

variable {ρ : Fin n → Sample → ℂ} {ε : ℝ}

open scoped Classical in
def resolved (ρ : Fin n → Sample → ℂ) (ε : ℝ) :=
  Finset.univ.filter fun i => ∃ t, ε < |(ρ i t).im|

def Fits (ρ : Fin n → Sample → ℂ) (ε : ℝ) (x : Tape n) (r : Fin n → Sample → ℝ) :=
  ∀ i t, |r i t - driveView ρ x i t| ≤ ε

/-- A fixed decoder must give the same answer for all admissible errors. -/
def Reliable (ρ : Fin n → Sample → ℂ) (ε : ℝ) {Z : Type} (read : Tape n → Z) :=
  ∃ decode : (Fin n → Sample → ℝ) → Z, ∀ x r, Fits ρ ε x r → decode r = read x

theorem common_reading {x y : Tape n} (he : 0 ≤ ε) :
    (∃ r, Fits ρ ε x r ∧ Fits ρ ε y r) ↔
      visibleBits (resolved ρ ε) x = visibleBits (resolved ρ ε) y := by
  classical
  constructor
  · rintro ⟨r,hx,hy⟩
    funext ⟨i,hi⟩
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hi).2
    have a := abs_le.mp (hx i t)
    have b := abs_le.mp (hy i t)
    change x i = y i
    cases ex : x i <;> cases ey : y i <;> try rfl
    all_goals
      simp [driveView,projections,wavePoint,signAmp,ex,ey] at a b
      exact False.elim (ht.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩))
  · intro h
    let r := fun i t => if i ∈ resolved ρ ε then driveView ρ x i t else (ρ i t).re
    have fit (z : Tape n) (hz : visibleBits (resolved ρ ε) x = visibleBits (resolved ρ ε) z) :
        Fits ρ ε z r := by
      intro i t
      by_cases hi : i ∈ resolved ρ ε
      · have eq : x i = z i := congrFun hz ⟨i,hi⟩
        simp [r,hi,driveView,projections,eq,he]
      · have bd : |(ρ i t).im| ≤ ε := le_of_not_gt fun gt =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,gt⟩)
        cases ez : z i <;> simpa [r,hi,driveView,projections,wavePoint,signAmp,ez] using bd
    exact ⟨r,fit x rfl,fit y h⟩

theorem reliable_iff (he : 0 ≤ ε) {Z : Type} (read : Tape n → Z) :
    Reliable ρ ε read ↔
      ∃ g : (↥(resolved ρ ε) → Bool) → Z, read = g ∘ visibleBits (resolved ρ ε) := by
  classical
  constructor
  · rintro ⟨decode,ok⟩
    let extend := fun (v : ↥(resolved ρ ε) → Bool) (i : Fin n) =>
      if h : i ∈ resolved ρ ε then v ⟨i,h⟩ else false
    refine ⟨read ∘ extend,?_⟩
    funext x
    obtain ⟨r,hx,hy⟩ := (common_reading (ρ := ρ) (x := x)
      (y := extend (visibleBits (resolved ρ ε) x)) he).mpr (by
        funext i
        simp [visibleBits,extend,i.property])
    exact (ok x r hx).symm.trans (ok _ r hy)
  · rintro ⟨g,rfl⟩
    let pick := fun r => if h : ∃ x, Fits ρ ε x r then h.choose else fun _ => false
    refine ⟨fun r => g (visibleBits (resolved ρ ε) (pick r)),?_⟩
    intro x r hx
    have h : ∃ y, Fits ρ ε y r := ⟨x,hx⟩
    have hp : Fits ρ ε (pick r) r := by simpa only [pick,dite_eq_left h] using h.choose_spec
    exact congrArg g ((common_reading he).mp ⟨r,hp,hx⟩)

/-- Optimise over finite records that can be recovered with zero error.
The retained record itself remains available after the reset. -/
def ReliableReset (bath : ThermalBath) (ρ : Fin n → Sample → ℂ) (ε : ℝ)
    (p : ProbDist (Tape n)) (Q : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (read : Tape n → Z),
    Reliable ρ ε read ∧ DriveReset bath p read Q

theorem reliable_reset_iff (bath : ThermalBath) (he : 0 ≤ ε) (p : ProbDist (Tape n)) (Q : ℝ) :
    ReliableReset bath ρ ε p Q ↔ DriveReset bath p (visibleBits (resolved ρ ε)) Q := by
  constructor
  · rintro ⟨Z,inst,dec,read,h,ok⟩
    obtain ⟨g,rfl⟩ := (reliable_iff he read).mp h
    rw [drive_reset_iff] at ok ⊢
    apply le_trans _ ok
    apply mul_le_mul_of_nonneg_left _ bath.kT_pos.le
    apply sub_le_sub_left
    simpa only [pushDist_pushDist,Function.comp_def] using
      shannonEntropy_push_le g (pushDist (visibleBits (resolved ρ ε)) p)
  · intro ok
    exact ⟨_,inferInstance,inferInstance,_,(reliable_iff he _).mpr ⟨id,rfl⟩,ok⟩

theorem resolution_cost (bath : ThermalBath) (he : 0 ≤ ε) (Q : ℝ) :
    ReliableReset bath ρ ε ProbDist.uniform Q ↔
      bath.kT * Real.log 2 * ((n : ℝ) - (resolved ρ ε).card) ≤ Q := by
  rw [reliable_reset_iff bath he,drive_reset_iff,visible_uniform,
    shannonEntropy_uniform,shannonEntropy_uniform]
  simp [Tape,Real.log_pow]
  ring_nf

theorem resolution_zero (ρ : Fin n → Sample → ℂ) : resolved ρ 0 = exposed ρ := by
  classical
  ext i
  simp [resolved,exposed]

#print axioms common_reading
#print axioms reliable_iff
#print axioms reliable_reset_iff
#print axioms resolution_cost
#print axioms resolution_zero

/-- A fixed relative rotation per tick. The first resolved tick now
depends on the rotation and tolerance. Some modes never resolve. -/
def rotatingAxes (u : Fin n → ℂ) (d : ℕ) (i : Fin n) (t : Fin (d+1)) := u i ^ t.val

theorem mem_resolved (ρ : Fin n → Sample → ℂ) (i : Fin n) (ε : ℝ) :
    i ∈ resolved ρ ε ↔ ∃ t, ε < |(ρ i t).im| := by
  classical
  simp [resolved]

theorem rotating_resolution (u : Fin n → ℂ) (d : ℕ) (i : Fin n) (ε : ℝ) :
    i ∈ resolved (rotatingAxes u d) ε ↔ ∃ j ≤ d, ε < |(u i ^ j).im| := by
  rw [mem_resolved]
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,Nat.le_of_lt_succ t.isLt,h⟩,
    fun ⟨j,hj,h⟩ => ⟨⟨j,Nat.lt_succ_of_le hj⟩,h⟩⟩

#print axioms mem_resolved
#print axioms rotating_resolution

theorem shared_resolution (ω : RootNineFourths.ExternalOmegaNineFourths)
    (u : Fin (sharedMinimum ω).flowChannels → ℂ) (d : ℕ) (he : 0 ≤ ε) (Q : ℝ) :
    let P := sharedMinimum ω
    ReliableReset P.horMeasurer.bath (rotatingAxes u d) ε ProbDist.uniform Q ↔
      P.horMeasurer.deltaQ P.horNull ≤
        Q + price P.horMeasurer * (resolved (rotatingAxes u d) ε).card := by
  intro P
  obtain ⟨_,_,_,_,_,_,paid,_⟩ := shared_minimum_spec ω
  have eq : price P.horMeasurer * P.flowChannels = P.horMeasurer.deltaQ P.horNull :=
    (cycle_price P.horMeasurer P.flowChannels).symm.trans paid
  rw [resolution_cost _ he,mul_sub,sub_le_iff_le_add,← eq]
  rfl

#print axioms shared_resolution

end Resolution

section Pool

variable {a : Sample → ℂ} {ε : ℝ}

/-- The anchor receives one real sum at each sample. All modes share
a relative phase. The error bound applies after summation. -/
def pooled (a : Sample → ℂ) (x : Tape n) (t : Sample) :=
  ∑ i, driveView (fun _ => a) x i t

def population (x : Tape n) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => x i).card,Nat.lt_succ_of_le (by
    simpa using (Finset.card_filter_le Finset.univ (fun i => x i = true)))⟩

theorem population_onto (n : ℕ) : Function.Surjective (population (n := n)) := by
  intro k
  obtain ⟨s,_,hk⟩ := Finset.exists_subset_card_eq
    (show k.val ≤ (Finset.univ : Finset (Fin n)).card by simpa using Nat.le_of_lt_succ k.isLt)
  refine ⟨fun i => decide (i ∈ s),Fin.ext ?_⟩
  simp [population,hk]

def sumSignal (a : Sample → ℂ) (k : Fin (n+1)) (t : Sample) :=
  n * ((a t).re + (a t).im) - 2 * k.val * (a t).im

theorem pooled_eq (a : Sample → ℂ) (x : Tape n) : pooled a x = sumSignal a (population x) := by
  funext t
  have term (i : Fin n) : driveView (fun _ => a) x i t =
      ((a t).re + (a t).im) - (if x i then 2 * (a t).im else 0) := by
    cases ex : x i <;> simp [driveView,projections,wavePoint,signAmp,ex]
    ring
  simp only [pooled,term,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,sumSignal,population]
  ring

def PoolRead (a : Sample → ℂ) (ε : ℝ) {Z : Type} (read : Tape n → Z) :=
  ∃ decode : (Sample → ℝ) → Z, ∀ x r, (∀ t, |r t - pooled a x t| ≤ ε) → decode r = read x

open scoped Classical in
def poolCode (a : Sample → ℂ) (ε : ℝ) (x : Tape n) : Fin (n+1) :=
  if ∃ t, ε < |(a t).im| then population x else 0

theorem pool_factor (he : 0 ≤ ε) {Z : Type} {read : Tape n → Z} (h : PoolRead a ε read) :
    ∃ g : Fin (n+1) → Z, read = g ∘ poolCode a ε := by
  classical
  obtain ⟨decode,ok⟩ := h
  let g := fun k : Fin (n+1) => decode (sumSignal a k)
  have val (k : Fin (n+1)) (r : Sample → ℝ) (hr : ∀ t, |r t - sumSignal a k t| ≤ ε) :
      decode r = g k := by
    obtain ⟨x,rfl⟩ := population_onto n k
    exact (ok x r (by rwa [pooled_eq])).trans
      (ok x _ (by simp [pooled_eq,he])).symm
  refine ⟨g,?_⟩
  funext x
  have eq : read x = g (population x) := (ok x _ (by simp [pooled_eq,he])).symm
  rw [eq,Function.comp_apply,poolCode]
  split
  · rfl
  · next blind =>
    push Not at blind
    suffices all : ∀ k : Fin (n+1), g k = g 0 from all _
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ i ih =>
      let r := fun t => sumSignal a i.castSucc t - (a t).im
      have right : decode r = g i.succ := by
        apply val
        intro t
        convert blind t using 2
        simp [r,sumSignal]
        ring
      have left : decode r = g i.castSucc := by
        apply val
        intro t
        simpa [r] using blind t
      exact right.symm.trans (left.trans ih)

theorem pool_attained (a : Sample → ℂ) (ε : ℝ) (n : ℕ) :
    PoolRead a ε (poolCode (n := n) a ε) := by
  classical
  by_cases hit : ∃ t, ε < |(a t).im|
  · let fits := fun (r : Sample → ℝ) (k : Fin (n+1)) => ∀ t, |r t - sumSignal a k t| ≤ ε
    let pick := fun r => if h : ∃ k, fits r k then h.choose else 0
    refine ⟨pick,?_⟩
    intro x r hr
    rw [pooled_eq] at hr
    have h : ∃ k, fits r k := ⟨population x,hr⟩
    have hp : fits r (pick r) := by simpa only [pick,dite_eq_left h] using h.choose_spec
    simp only [poolCode,ite_eq_left hit]
    obtain ⟨t,ht⟩ := hit
    have unique (j k : Fin (n+1)) (hj : fits r j) (hk : fits r k) (lt : j < k) : False := by
      have gap : (1 : ℝ) ≤ k.val - (j.val : ℝ) := by
        rw [le_sub_iff_add_le,add_comm]
        exact_mod_cast (show j.val + 1 ≤ k.val from lt)
      have A := abs_le.mp (hj t)
      have B := abs_le.mp (hk t)
      unfold sumSignal at A B
      have he := (abs_nonneg _).trans (hj t)
      rcases lt_abs.mp ht with pos | neg
      · have := mul_le_mul_of_nonneg_right gap (show 0 ≤ (a t).im by linarith)
        linarith
      · have := mul_le_mul_of_nonpos_right gap (show (a t).im ≤ 0 by linarith)
        linarith
    exact le_antisymm (le_of_not_gt (unique _ _ hr hp)) (le_of_not_gt (unique _ _ hp hr))
  · exact ⟨fun _ => 0,fun _ _ _ => by simp [poolCode,hit]⟩

def PoolReset (bath : ThermalBath) (a : Sample → ℂ) (ε : ℝ)
    (p : ProbDist (Tape n)) (Q : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (read : Tape n → Z),
    PoolRead a ε read ∧ DriveReset bath p read Q

theorem pool_reset_iff (bath : ThermalBath) (he : 0 ≤ ε) (p : ProbDist (Tape n)) (Q : ℝ) :
    PoolReset bath a ε p Q ↔
      bath.kT * (shannonEntropy p - shannonEntropy (pushDist (poolCode a ε) p)) ≤ Q := by
  constructor
  · rintro ⟨Z,inst,dec,read,h,ok⟩
    obtain ⟨g,rfl⟩ := pool_factor he h
    rw [drive_reset_iff] at ok
    apply le_trans _ ok
    apply mul_le_mul_of_nonneg_left _ bath.kT_pos.le
    apply sub_le_sub_left
    simpa only [pushDist_pushDist,Function.comp_def] using
      shannonEntropy_push_le g (pushDist (poolCode a ε) p)
  · intro ok
    exact ⟨_,inferInstance,inferInstance,_,pool_attained a ε n,(drive_reset_iff ..).mpr ok⟩

theorem pool_cost_floor {bath : ThermalBath} {Q : ℝ} (he : 0 ≤ ε)
    (ok : PoolReset bath a ε (ProbDist.uniform : ProbDist (Tape n)) Q) :
    bath.kT * (n * Real.log 2 - Real.log (n+1 : ℝ)) ≤ Q := by
  have cap := shannonEntropy_le_log_card
    (pushDist (poolCode a ε) (ProbDist.uniform : ProbDist (Tape n)))
  rw [pool_reset_iff bath he,shannonEntropy_uniform] at ok
  simp only [Tape,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow] at ok
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at cap
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cap _) bath.kT_pos.le) ok

theorem pool_positive {bath : ThermalBath} {Q : ℝ} (he : 0 ≤ ε) (hn : 2 ≤ n)
    (ok : PoolReset bath a ε (ProbDist.uniform : ProbDist (Tape n)) Q) : 0 < Q := by
  apply lt_of_lt_of_le _ (pool_cost_floor he ok)
  apply mul_pos bath.kT_pos
  apply sub_pos.mpr
  rw [← Real.log_pow]
  apply Real.log_lt_log (by positivity)
  have size : n + 1 < 2 ^ n := by
    clear ok
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  exact_mod_cast size

#print axioms population_onto
#print axioms pooled_eq
#print axioms pool_factor
#print axioms pool_attained
#print axioms pool_reset_iff
#print axioms pool_cost_floor
#print axioms pool_positive

/-- With the same phases and tolerance, changing only the readout
can decide whether zero heat is feasible in the entropy ledger. -/
theorem separate_vs_pool (bath : ThermalBath) (he : 0 ≤ ε) (hn : 2 ≤ n)
    (hit : ∃ t, ε < |(a t).im|) :
    ReliableReset bath (fun _ => a) ε (ProbDist.uniform : ProbDist (Tape n)) 0 ∧
    ¬ PoolReset bath a ε (ProbDist.uniform : ProbDist (Tape n)) 0 := by
  have full : resolved (fun _ : Fin n => a) ε = Finset.univ := by
    ext i
    rw [mem_resolved]
    exact iff_of_true hit (Finset.mem_univ _)
  constructor
  · rw [resolution_cost _ he,full]
    simp
  · intro ok
    exact (lt_irrefl (0 : ℝ)) (pool_positive he hn ok)

#print axioms separate_vs_pool

end Pool

section Scalar

variable {ρ : Fin n → Sample → ℂ} {ε : ℝ}

def scalar (ρ : Fin n → Sample → ℂ) (x : Tape n) (t : Sample) :=
  ∑ i, driveView ρ x i t

def ScalarRead (ρ : Fin n → Sample → ℂ) (ε : ℝ) {Z : Type} (read : Tape n → Z) :=
  ∃ decode : (Sample → ℝ) → Z, ∀ x r, (∀ t, |r t - scalar ρ x t| ≤ ε) → decode r = read x

def ScalarReset (bath : ThermalBath) (ρ : Fin n → Sample → ℂ) (ε : ℝ)
    (p : ProbDist (Tape n)) (Q : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (read : Tape n → Z),
    ScalarRead ρ ε read ∧ DriveReset bath p read Q

def overlap (ρ : Fin n → Sample → ℂ) (ε : ℝ) (x y : Tape n) :=
  ∀ t, |scalar ρ x t - scalar ρ y t| ≤ 2 * ε

theorem scalar_read_iff {Z : Type} (read : Tape n → Z) :
    ScalarRead ρ ε read ↔ ∀ x y, overlap ρ ε x y → read x = read y := by
  classical
  constructor
  · rintro ⟨decode,ok⟩ x y close
    let r := fun t => (scalar ρ x t + scalar ρ y t) / 2
    have mid (t) := abs_le.mp (close t)
    exact (ok x r (fun t => abs_le.mpr (by unfold r; constructor <;> linarith [mid t]))).symm.trans
      (ok y r (fun t => abs_le.mpr (by unfold r; constructor <;> linarith [mid t])))
  · intro h
    let fits := fun (r : Sample → ℝ) (x : Tape n) => ∀ t, |r t - scalar ρ x t| ≤ ε
    let pick := fun r => if k : ∃ x, fits r x then k.choose else fun _ => false
    refine ⟨fun r => read (pick r),?_⟩
    intro x r hx
    have k : ∃ y, fits r y := ⟨x,hx⟩
    have hp : fits r (pick r) := by simpa only [pick,dite_eq_left k] using k.choose_spec
    apply h
    intro t
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hp t),abs_le.mp (hx t)])

/-- Neighbouring error intervals may overlap in chains. The quotient
identifies the whole chain. Choose one tape per class as its finite label. -/
def scalarLabel (ρ : Fin n → Sample → ℂ) (ε : ℝ) (x : Tape n) : Tape n :=
  (Quot.mk (overlap ρ ε) x).out

theorem label_read (ρ : Fin n → Sample → ℂ) (ε : ℝ) :
    ScalarRead ρ ε (scalarLabel ρ ε) := by
  rw [scalar_read_iff]
  exact fun _ _ h => congrArg Quot.out (Quot.sound h)

theorem scalar_factor {Z : Type} {read : Tape n → Z} (h : ScalarRead ρ ε read) :
    read = read ∘ scalarLabel ρ ε := by
  let f := Quot.lift read ((scalar_read_iff _).mp h)
  funext x
  exact congrArg f (Quot.out_eq (Quot.mk (overlap ρ ε) x)).symm

theorem scalar_cost (bath : ThermalBath) (p : ProbDist (Tape n)) (Q : ℝ) :
    ScalarReset bath ρ ε p Q ↔
      bath.kT * (shannonEntropy p - shannonEntropy (pushDist (scalarLabel ρ ε) p)) ≤ Q := by
  constructor
  · rintro ⟨Z,inst,dec,read,h,ok⟩
    rw [drive_reset_iff,scalar_factor h] at ok
    apply le_trans _ ok
    apply mul_le_mul_of_nonneg_left _ bath.kT_pos.le
    apply sub_le_sub_left
    simpa only [pushDist_pushDist,Function.comp_def] using
      shannonEntropy_push_le read (pushDist (scalarLabel ρ ε) p)
  · intro ok
    exact ⟨_,inferInstance,inferInstance,_,label_read ρ ε,(drive_reset_iff ..).mpr ok⟩

theorem scalar_free_iff (bath : ThermalBath) :
    ScalarReset bath ρ ε ProbDist.uniform 0 ↔
      ∀ x y, x ≠ y → ∃ t, 2 * ε < |scalar ρ x t - scalar ρ y t| := by
  constructor
  · intro ok
    rw [scalar_cost,← le_div_iff₀' bath.kT_pos,zero_div,sub_nonpos] at ok
    have eq := le_antisymm (shannonEntropy_push_le _ _) ok
    have inj := (shannonEntropy_push_eq_iff_injOn _ _).mp eq
    have pos (x : Tape n) : 0 < ProbDist.uniform.prob x := by
      simp only [ProbDist.uniform]
      positivity
    intro x y ne
    by_contra! close
    exact ne (inj (pos x) (pos y) ((scalar_read_iff _).mp (label_read ρ ε) x y close))
  · intro sep
    have ok : ScalarRead ρ ε id := by
      rw [scalar_read_iff]
      intro x y h
      by_contra ne
      obtain ⟨t,gt⟩ := sep x y ne
      exact gt.not_ge (h t)
    refine ⟨Tape n,inferInstance,inferInstance,id,ok,?_⟩
    rw [drive_reset_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr Function.injective_id.injOn,
      sub_self,mul_zero]

/-- Every sample includes every mode, with one quarter turn relative
to the others. The other modes contribute a known real background. -/
def staggered (n : ℕ) (i t : Fin n) : ℂ := if i = t then Complex.I else 1

theorem staggered_unit (n : ℕ) (i t : Fin n) : ‖staggered n i t‖ = 1 := by
  unfold staggered
  split <;> simp

theorem staggered_gap (x y : Tape n) (i : Fin n) (h : x i ≠ y i) :
    |scalar (staggered n) x i - scalar (staggered n) y i| = 2 := by
  unfold scalar
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · cases ex : x i <;> cases ey : y i <;>
      first | exact False.elim (h (ex.trans ey.symm)) | norm_num [staggered,driveView,projections,wavePoint,signAmp,ex,ey]
  · intro j _ ne
    simp [staggered,driveView,projections,wavePoint,ne]
  · simp

theorem staggered_free (bath : ThermalBath) (n : ℕ) (small : ε < 1) :
    ScalarReset bath (staggered n) ε ProbDist.uniform 0 := by
  rw [scalar_free_iff]
  intro x y ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨i,by rw [staggered_gap x y i hi]; linarith⟩

theorem scalar_precision (bath : ThermalBath) (hn : 0 < n) (unit : ∀ i t, ‖ρ i t‖ = 1)
    (ok : ScalarReset bath ρ ε ProbDist.uniform 0) : ε < 1 := by
  let i : Fin n := ⟨0,hn⟩
  let x : Tape n := fun _ => false
  let y : Tape n := fun j => decide (j = i)
  have ne : x ≠ y := fun eq => by simpa [x,y] using congrFun eq i
  obtain ⟨t,gt⟩ := (scalar_free_iff bath).mp ok x y ne
  unfold scalar at gt
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i] at gt
  · have eq : driveView ρ x i t - driveView ρ y i t = 2 * (ρ i t).im := by
      simp [driveView,projections,wavePoint,signAmp,x,y]
      ring
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at gt
    linarith [(Complex.abs_im_le_norm (ρ i t)).trans_eq (unit i t)]
  · intro j _ hj
    simp [driveView,projections,x,y,hj]
  · simp

/-- With n samples the tolerance bound is attained as a strict threshold.
The comparison uses the same scalar detector and number of samples. -/
theorem scalar_timing (bath : ThermalBath) (he : 0 ≤ ε) (hn : 2 ≤ n) :
    (ScalarReset bath (staggered n) ε ProbDist.uniform 0 ↔ ε < 1) ∧
    ∀ a : Fin n → ℂ, ¬ ScalarReset bath (fun _ : Fin n => a) ε ProbDist.uniform 0 := by
  constructor
  · exact ⟨scalar_precision bath (by omega) (staggered_unit n),staggered_free bath n⟩
  · intro a ok
    have pooledOK : PoolReset bath a ε (ProbDist.uniform : ProbDist (Tape n)) 0 := ok
    exact (lt_irrefl (0 : ℝ)) (pool_positive he hn pooledOK)

#print axioms scalar_read_iff
#print axioms label_read
#print axioms scalar_factor
#print axioms scalar_cost
#print axioms scalar_free_iff
#print axioms staggered_unit
#print axioms staggered_gap
#print axioms staggered_free
#print axioms scalar_precision
#print axioms scalar_timing

section Circulation

open scoped Fin.CommRing
variable [NeZero n]

/-- A fixed reversible transport of the complex amplitudes. -/
def circulate (n : ℕ) [NeZero n] : Equiv.Perm (Fin n → ℂ) where
  toFun z i := z (i + 1)
  invFun z i := z (i - 1)
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp

theorem circulate_pow (z : Fin n → ℂ) (k : ℕ) (i : Fin n) :
    (circulate n ^ k) z i = z (i + (k : Fin n)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change (circulate n ^ k) z (i+1) = _
    rw [ih,Nat.cast_succ,add_assoc,add_comm (1 : Fin n)]

theorem circulate_return (z : Fin n → ℂ) : (circulate n ^ n) z = z := by
  funext i
  simp [circulate_pow]

def port (b : Fin n) (z : Fin n → ℂ) :=
  ∑ i, (z i * staggered n i b).re

def scanAxes (b : Fin n) (d : ℕ) (i : Fin n) (t : Fin d) :=
  staggered n i (b + (t.val : Fin n))

theorem fixed_port (b : Fin n) (x : Tape n) {d : ℕ} (t : Fin d) :
    port b ((circulate n ^ t.val) (fun i => wavePoint (true,x i))) =
      scalar (scanAxes b d) x t := by
  let f := fun i => driveView (scanAxes b d) x i t
  change _ = ∑ i, f i
  rw [← Equiv.sum_comp (Equiv.addRight (t.val : Fin n)) f]
  simp [port,circulate_pow,f,driveView,projections,scanAxes,staggered]

theorem scan_overlap (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1) (x y : Tape n) :
    overlap (scanAxes b d) ε x y ↔
      driveView (scanAxes b d) x = driveView (scanAxes b d) y := by
  constructor
  · intro h
    funext i t
    let j := b + (t.val : Fin n)
    by_cases eq : i = j
    · have bit : x j = y j := by
        by_contra ne
        have gap := staggered_gap x y j ne
        have le : |scalar (staggered n) x j - scalar (staggered n) y j| ≤ 2 * ε := h t
        linarith
      subst i
      simp [driveView,projections,bit]
    · simp [driveView,projections,wavePoint,scanAxes,staggered,show i ≠ b + (t.val : Fin n) from eq]
  · intro eq t
    simp [scalar,eq,he]

theorem scan_faithful (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1) (x y : Tape n) :
    scalarLabel (scanAxes b d) ε x = scalarLabel (scanAxes b d) ε y ↔
      driveView (scanAxes b d) x = driveView (scanAxes b d) y := by
  have ok : ScalarRead (scanAxes b d) ε (driveView (scanAxes b d)) :=
    (scalar_read_iff _).mpr fun u v => (scan_overlap b d he small u v).mp
  constructor
  · intro h
    rw [scalar_factor ok]
    exact congrArg (driveView (scanAxes b d)) h
  · intro h
    exact (scalar_read_iff _).mp (label_read _ _) x y ((scan_overlap b d he small x y).mpr h)

omit [NeZero n] in
theorem mem_exposed (ρ : Fin n → Sample → ℂ) (i : Fin n) :
    i ∈ exposed ρ ↔ ∃ t, (ρ i t).im ≠ 0 := by
  classical
  simp [exposed]

theorem scan_card (b : Fin n) (d : ℕ) :
    (exposed (scanAxes b d)).card = min n d := by
  classical
  let f := fun t : Fin d => b + (t.val : Fin n)
  have eq : exposed (scanAxes b d) = Finset.univ.image f := by
    ext i
    rw [Finset.mem_image,mem_exposed]
    constructor
    · intro hi
      obtain ⟨t,ht⟩ := hi
      refine ⟨t,Finset.mem_univ _,?_⟩
      by_contra ne
      simp [scanAxes,staggered,show i ≠ b + (t.val : Fin n) from Ne.symm ne] at ht
    · rintro ⟨t,_,rfl⟩
      exact ⟨t,by simp [scanAxes,staggered,f]⟩
  rw [eq]
  rcases le_total d n with le | le
  · have inj : Function.Injective f := by
      intro i j h
      have e : (i.val : Fin n) = (j.val : Fin n) := add_left_cancel h
      apply Fin.ext
      simpa [Fin.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le le),
        Nat.mod_eq_of_lt (j.isLt.trans_le le)] using congrArg Fin.val e
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,min_eq_right le]
  · have full : Finset.univ.image f = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      refine Finset.mem_image.mpr ⟨⟨(i-b).val,(i-b).isLt.trans_le le⟩,Finset.mem_univ _,?_⟩
      simp [f]
    rw [full,Finset.card_univ,Fintype.card_fin,min_eq_left le]

theorem scan_cost (bath : ThermalBath) (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1)
    (Q : ℝ) :
    ScalarReset bath (scanAxes b d) ε ProbDist.uniform Q ↔
      bath.kT * Real.log 2 * ((n - d : ℕ) : ℝ) ≤ Q := by
  rw [scalar_cost,view_entropy _ _ (scan_faithful b d he small),visible_uniform,
    shannonEntropy_uniform,shannonEntropy_uniform]
  have sub : n - d = n - min n d := by omega
  rw [sub,Nat.cast_sub (min_le_left _ _)]
  simp only [Tape,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,
    scan_card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  ring_nf

/-- If the retained label is also erased in isolation, its entropy
accounts for exactly the reduction in the output reset threshold. -/
theorem scan_label_entropy (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1) :
    shannonEntropy (pushDist (scalarLabel (scanAxes b d) ε) ProbDist.uniform) =
      (min n d : ℕ) * Real.log 2 := by
  rw [view_entropy _ _ (scan_faithful b d he small),visible_uniform,shannonEntropy_uniform]
  simp [scan_card,Real.log_pow]

def ClearLabel (bath : ThermalBath) (p : ProbDist Y) (blank : Y) (R : ℝ) :=
  ∃ d : ThermodynamicProcess (Ω := Y) bath,
    d.initial = p ∧ d.final = ProbDist.pointMass blank ∧ d.heat ≤ R

theorem clear_label_iff (bath : ThermalBath) (p : ProbDist Y) (blank : Y) (R : ℝ) :
    ClearLabel bath p blank R ↔ bath.kT * shannonEntropy p ≤ R := by
  have eq : shannonEntropy p = shannonEntropy p -
      shannonEntropy (ProbDist.pointMass blank) := by rw [shannonEntropy_pointMass,sub_zero]
  rw [eq]
  constructor
  · rintro ⟨proc,h,k,paid⟩
    rw [← h,← k]
    exact (heat_ge_of_second_law proc).trans paid
  · intro h
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ h⟩,rfl,rfl,le_rfl⟩

omit [NeZero n] in
theorem scalar_and_clear (bath : ThermalBath) (ρ : Fin n → Sample → ℂ) (ε : ℝ)
    (p : ProbDist (Tape n)) (blank : Tape n) (B : ℝ) :
    (∃ Q R, DriveReset bath p (scalarLabel ρ ε) Q ∧
      ClearLabel bath (pushDist (scalarLabel ρ ε) p) blank R ∧ Q + R ≤ B) ↔
      bath.kT * shannonEntropy p ≤ B := by
  simp only [drive_reset_iff,clear_label_iff]
  constructor
  · rintro ⟨Q,R,h,k,l⟩
    linarith
  · intro h
    exact ⟨_,_,le_rfl,le_rfl,by linarith⟩

#print axioms circulate_pow
#print axioms circulate_return
#print axioms fixed_port
#print axioms scan_overlap
#print axioms scan_faithful
#print axioms mem_exposed
#print axioms scan_card
#print axioms scan_cost
#print axioms scan_label_entropy
#print axioms clear_label_iff
#print axioms scalar_and_clear

section Revisit

/-- Two scans of the same tape. The second starting index includes
the displacement accumulated before the second observation window. -/
def bothAxes (b c : Fin n) (d e : ℕ) (i : Fin n) : Fin d ⊕ Fin e → ℂ :=
  Sum.elim (scanAxes b d i) (scanAxes c e i)

def scanPair (b c : Fin n) (d e : ℕ) (ε : ℝ) (x : Tape n) :=
  (scalarLabel (scanAxes b d) ε x,scalarLabel (scanAxes c e) ε x)

theorem both_exposed (b c : Fin n) (d e : ℕ) :
    exposed (bothAxes b c d e) = exposed (scanAxes b d) ∪ exposed (scanAxes c e) := by
  ext i
  rw [Finset.mem_union,mem_exposed,mem_exposed,mem_exposed]
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | inl t => exact Or.inl ⟨t,h⟩
    | inr t => exact Or.inr ⟨t,h⟩
  · rintro (⟨t,h⟩ | ⟨t,h⟩)
    · exact ⟨Sum.inl t,h⟩
    · exact ⟨Sum.inr t,h⟩

theorem pair_faithful (b c : Fin n) (d e : ℕ) (he : 0 ≤ ε) (small : ε < 1)
    (x y : Tape n) :
    scanPair b c d e ε x = scanPair b c d e ε y ↔
      driveView (bothAxes b c d e) x = driveView (bothAxes b c d e) y := by
  rw [scanPair,scanPair,Prod.mk.injEq,scan_faithful b d he small,scan_faithful c e he small]
  constructor
  · rintro ⟨h,k⟩
    funext i t
    cases t with
    | inl t => exact congrFun (congrFun h i) t
    | inr t => exact congrFun (congrFun k i) t
  · intro h
    exact ⟨funext fun i => funext fun t => congrFun (congrFun h i) (Sum.inl t),
      funext fun i => funext fun t => congrFun (congrFun h i) (Sum.inr t)⟩

open Unification.RegistrationCore.RecordRecovery

theorem revisit_cost (bath : ThermalBath) (b c : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) (Q : ℝ) :
    ClearGiven bath ProbDist.uniform (scalarLabel (scanAxes b d) ε)
      (scalarLabel (scanAxes c e) ε) blank Q ↔
      bath.kT * Real.log 2 * (exposed (scanAxes b d) \ exposed (scanAxes c e)).card ≤ Q := by
  rw [clear_given_iff]
  change bath.kT * (shannonEntropy (pushDist (scanPair b c d e ε) ProbDist.uniform) - _) ≤ Q ↔ _
  rw [view_entropy _ _ (pair_faithful b c d e he small),
    view_entropy _ _ (scan_faithful c e he small),both_exposed,
    visible_uniform,visible_uniform,shannonEntropy_uniform,shannonEntropy_uniform]
  let S := exposed (scanAxes b d)
  let T := exposed (scanAxes c e)
  have size : (S ∪ T).card = (S \ T).card + T.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,Finset.sdiff_union_self_eq_union]
  unfold S T at size
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,size,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_add,Real.log_pow]
  ring_nf

theorem revisit_free (bath : ThermalBath) (b c : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) :
    ClearGiven bath ProbDist.uniform (scalarLabel (scanAxes b d) ε)
      (scalarLabel (scanAxes c e) ε) blank 0 ↔
      exposed (scanAxes b d) ⊆ exposed (scanAxes c e) := by
  rw [revisit_cost bath b c d e he small,← le_div_iff₀'
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)),zero_div]
  simp [Finset.sdiff_eq_empty_iff_subset]

/-- A controlled swap acts on every input, including records that
could never arise from a common tape. -/
def controlledClear (f : Tape n → Tape n) (blank : Tape n) :
    Equiv.Perm (Tape n × Tape n) where
  toFun z := (Equiv.swap (f z.2) blank z.1,z.2)
  invFun z := (Equiv.swap (f z.2) blank z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem scan_label_eq (he : 0 ≤ ε) (small : ε < 1) (a : Fin n) (k : ℕ) (x y : Tape n) :
    scalarLabel (scanAxes a k) ε x = scalarLabel (scanAxes a k) ε y ↔
      ∀ i ∈ exposed (scanAxes a k), x i = y i := by
  rw [scan_faithful a k he small,driveView_eq]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

#print axioms scan_label_eq

theorem scan_uncompute (b c : Fin n) (d e : ℕ) (he : 0 ≤ ε) (small : ε < 1)
    (blank : Tape n) :
    (∃ U : Equiv.Perm (Tape n × Tape n), ∀ x,
      U (scanPair b c d e ε x) = (blank,scalarLabel (scanAxes c e) ε x)) ↔
      exposed (scanAxes b d) ⊆ exposed (scanAxes c e) := by
  let first := scalarLabel (scanAxes b d) ε
  let later := scalarLabel (scanAxes c e) ε
  have same := scan_label_eq (n := n) he small
  constructor
  · rintro ⟨U,ok⟩ i hi
    by_contra miss
    let x : Tape n := fun _ => false
    let y : Tape n := fun j => decide (j = i)
    have eq : later x = later y := (same c e x y).mpr fun j hj => by
      have ne : j ≠ i := fun h => miss (h ▸ hj)
      simp [x,y,ne]
    have h : scanPair b c d e ε x = scanPair b c d e ε y :=
      U.injective ((ok x).trans ((congrArg (fun z => (blank,z)) eq).trans (ok y).symm))
    have bad := (same b d x y).mp (congrArg Prod.fst h) i hi
    simp [x,y] at bad
  · intro sub
    have dep (x y) (eq : later x = later y) : first x = first y :=
      (same b d x y).mpr fun i hi => (same c e x y).mp eq i (sub hi)
    have ok : ScalarRead (scanAxes c e) ε first :=
      (scalar_read_iff _).mpr fun x y h =>
        dep x y ((scalar_read_iff _).mp (label_read _ _) x y h)
    refine ⟨controlledClear first blank,?_⟩
    intro x
    have eq : first (later x) = first x := (congrFun (scalar_factor ok) x).symm
    change (Equiv.swap (first (later x)) blank (first x),later x) = _
    rw [eq,Equiv.swap_apply_left]

theorem later_port (b : Fin n) (x : Tape n) (delay : ℕ) {e : ℕ} (t : Fin e) :
    port b ((circulate n ^ (delay + t.val)) (fun i => wavePoint (true,x i))) =
      scalar (scanAxes (b + (delay : Fin n)) e) x t := by
  let s : Fin (delay + e) := ⟨delay + t.val,Nat.add_lt_add_left t.isLt delay⟩
  have eq := fixed_port b x s
  simpa only [s,scalar,driveView,projections,scanAxes,Nat.cast_add,add_assoc] using eq

theorem revisit_reversible (bath : ThermalBath) (b c : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) :
    ClearGiven bath ProbDist.uniform (scalarLabel (scanAxes b d) ε)
      (scalarLabel (scanAxes c e) ε) blank 0 ↔
      ∃ U : Equiv.Perm (Tape n × Tape n), ∀ x,
        U (scanPair b c d e ε x) = (blank,scalarLabel (scanAxes c e) ε x) := by
  rw [revisit_free bath b c d e he small,scan_uncompute b c d e he small]

#print axioms both_exposed
#print axioms pair_faithful
#print axioms revisit_cost
#print axioms revisit_free
#print axioms scan_uncompute
#print axioms later_port
#print axioms revisit_reversible

section Replay

variable (p : ProbDist (Tape n)) (first later : Tape n → Tape n)

/-- The later reading is the only control supplied by the source.
Copy it into the second register, clear the first, then undo the copy. -/
def replayGate (blank : Tape n) (U : Equiv.Perm (Tape n × Tape n)) (y : Tape n) :
    Equiv.Perm (Tape n × Tape n) :=
  let copy := Equiv.prodCongr (Equiv.refl (Tape n)) (Equiv.swap blank y)
  (copy.trans U).trans copy.symm

omit [NeZero n] in
theorem replay_gate_iff (blank : Tape n) :
    (∃ U : Equiv.Perm (Tape n × Tape n), ∀ x, 0 < p.prob x →
      replayGate blank U (later x) (first x,blank) = (blank,blank)) ↔
      Predicts p first later := by
  classical
  constructor
  · rintro ⟨U,ok⟩ x y hx hy eq
    have h := ok x hx
    rw [eq] at h
    exact congrArg Prod.fst ((replayGate blank U (later y)).injective
      (h.trans (ok y hy).symm))
  · intro dep
    let pick := fun z => if h : ∃ x, 0 < p.prob x ∧ later x = z then h.choose else blank
    refine ⟨controlledClear (first ∘ pick) blank,?_⟩
    intro x hx
    have h : ∃ y, 0 < p.prob y ∧ later y = later x := ⟨x,hx,rfl⟩
    have eq : first (pick (later x)) = first x := by
      simp only [pick,dite_eq_left h]
      exact dep _ _ h.choose_spec.1 hx h.choose_spec.2
    simp [replayGate,controlledClear,eq]

/-- The source is unchanged on every input, including inconsistent
registers. Only its later reading selects the controlled permutation. -/
def closedReplay (blank : Tape n) (U : Equiv.Perm (Tape n × Tape n)) :
    Equiv.Perm (Tape n × (Tape n × Tape n)) where
  toFun z := (z.1,replayGate blank U (later z.1) z.2)
  invFun z := (z.1,(replayGate blank U (later z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

omit [NeZero n] in
theorem replay_zero (bath : ThermalBath) (blank : Tape n) :
    ClearGiven bath p first later blank 0 ↔
      ∃ U : Equiv.Perm (Tape n × Tape n), ∀ x, 0 < p.prob x →
        closedReplay later blank U (x,first x,blank) = (x,blank,blank) := by
  rw [predict_iff,← replay_gate_iff p first later blank]
  simp only [closedReplay,Equiv.coe_fn_mk,Prod.mk.injEq,true_and]

theorem replay_scan (bath : ThermalBath) (b c : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) :
    ClearGiven bath p (scalarLabel (scanAxes b d) ε) (scalarLabel (scanAxes c e) ε) blank 0 ↔
      ∀ x y, 0 < p.prob x → 0 < p.prob y →
        (∀ i ∈ exposed (scanAxes c e), x i = y i) →
        ∀ i ∈ exposed (scanAxes b d), x i = y i := by
  simp only [predict_iff,Predicts,scan_label_eq he small]

/-- A common random sign repeated around the ring can be recovered
at any port from one sample, however long the initial scan. -/
theorem repeated_sign (bath : ThermalBath) (b c : Fin n) (d : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) (q : ProbDist Bool) :
    ClearGiven bath (pushDist (fun bit _ => bit) q) (scalarLabel (scanAxes b d) ε)
      (scalarLabel (scanAxes c 1) ε) blank 0 := by
  rw [replay_scan _ bath b c d 1 he small]
  have constant (x : Tape n) (hx : 0 < (pushDist (fun bit _ => bit) q).prob x) :
      ∀ i, x i = x c := by
    rw [pushDist_prob] at hx
    obtain ⟨bit,h,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
    have eq : (fun _ : Fin n => bit) = x := (Finset.mem_filter.mp h).2
    rw [← eq]
    exact fun _ => rfl
  intro x y hx hy eq i _
  have mem : c ∈ exposed (scanAxes c 1) :=
    (mem_exposed _ _).mpr ⟨0,by simp [scanAxes,staggered]⟩
  exact (constant x hx i).trans ((eq c mem).trans (constant y hy i).symm)

/-- With every tape possible, even very small probabilities of
disagreement restore the full coordinate coverage requirement. -/
theorem full_support_scan (bath : ThermalBath) (b c : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (blank : Tape n) (full : ∀ x, 0 < p.prob x) :
    ClearGiven bath p (scalarLabel (scanAxes b d) ε) (scalarLabel (scanAxes c e) ε) blank 0 ↔
      exposed (scanAxes b d) ⊆ exposed (scanAxes c e) := by
  rw [← revisit_free bath b c d e he small blank,predict_iff,predict_iff]
  have pos (x : Tape n) : 0 < ProbDist.uniform.prob x := by
    simp only [ProbDist.uniform]
    positivity
  simp only [Predicts,full,pos,true_implies]

#print axioms replay_gate_iff
#print axioms replay_zero
#print axioms replay_scan
#print axioms repeated_sign
#print axioms full_support_scan

end Replay

section Deadline

theorem scan_member (b i : Fin n) (d : ℕ) :
    i ∈ exposed (scanAxes b d) ↔ ∃ k < d, i = b + (k : Fin n) := by
  rw [mem_exposed]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t.val,t.isLt,?_⟩
    by_contra ne
    simp [scanAxes,staggered,ne] at h
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,hk⟩,by simp [scanAxes,staggered]⟩

theorem scan_join (b : Fin n) (d e : ℕ) :
    exposed (scanAxes b d) ∪ exposed (scanAxes (b + (d : Fin n)) e) =
      exposed (scanAxes b (d+e)) := by
  ext i
  rw [Finset.mem_union,scan_member,scan_member,scan_member]
  constructor
  · rintro (⟨k,hk,h⟩ | ⟨k,hk,h⟩)
    · exact ⟨k,by omega,h⟩
    · exact ⟨d+k,by omega,by rw [Nat.cast_add,← add_assoc,h]⟩
  · rintro ⟨k,hk,rfl⟩
    by_cases h : k < d
    · exact Or.inl ⟨k,h,rfl⟩
    · refine Or.inr ⟨k-d,by omega,?_⟩
      rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le (le_of_not_gt h)]

/-- A scan of d samples ends and the detector immediately gets e more
samples before it must clear the first label. -/
def DeadlineReset (bath : ThermalBath) (b : Fin n) (d e : ℕ) (ε Q : ℝ) :=
  ClearGiven bath ProbDist.uniform (scalarLabel (scanAxes b d) ε)
    (scalarLabel (scanAxes (b + (d : Fin n)) e) ε) (fun _ => false) Q

theorem deadline_price (bath : ThermalBath) (b : Fin n) (d e : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) (Q : ℝ) :
    DeadlineReset bath b d e ε Q ↔
      bath.kT * Real.log 2 * (min d (n-e) : ℕ) ≤ Q := by
  rw [DeadlineReset,revisit_cost _ _ _ _ _ he small]
  have size := Finset.card_union_of_disjoint
    (Finset.sdiff_disjoint (t := exposed (scanAxes b d))
      (s := exposed (scanAxes (b + (d : Fin n)) e)))
  rw [Finset.sdiff_union_self_eq_union,scan_join,scan_card,scan_card] at size
  have eq : (exposed (scanAxes b d) \ exposed (scanAxes (b + (d : Fin n)) e)).card =
      min d (n-e) := by omega
  rw [eq]

/-- Count only distinctions lost at resets. The index labels successive
trials, each with a uniform source and only its own return scan available. -/
def losses (n : ℕ) (d e : ℕ → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, min (d j) (n - e j)

def lossClock (n : ℕ) (d e : ℕ → ℕ) : TickCount ℕ where
  count k := losses n d e k
  mono := by
    intro i j h
    exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono h))

def Funded (bath : ThermalBath) (b : Fin n) (d e : ℕ → ℕ) (ε : ℝ) (E : ℕ → ℝ) :=
  (∀ k, 0 ≤ E k) ∧ ∀ k, DeadlineReset bath b (d k) (e k) ε (E k - E (k+1))


variable {bath : ThermalBath} {b : Fin n} {d e : ℕ → ℕ} {E : ℕ → ℝ}

theorem loss_budget (he : 0 ≤ ε) (small : ε < 1) (h : Funded bath b d e ε E) (k : ℕ) :
    bath.kT * Real.log 2 * ((lossClock n d e).count k - (lossClock n d e).count 0) ≤
      E 0 - E k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := (deadline_price bath b (d k) (e k) he small _).mp (h.2 k)
    have inc : (lossClock n d e).count (k+1) =
        (lossClock n d e).count k + (min (d k) (n - e k) : ℕ) := by
      simp [lossClock,losses,Finset.sum_range_succ]
    rw [inc]
    linarith

theorem scan_clocks (he : 0 ≤ ε) (small : ε < 1) (h : Funded bath b d e ε E)
    {A : TickCount ℕ} (inside : A.Unending) :
    (lossClock n d e).Ends ∧ ¬ A.SharedClock (lossClock n d e) ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ k, 0 ≤ k ∧ K ≤ A.elapsed 0 k ∧
        (lossClock n d e).elapsed 0 k ≤ M :=
  two_clocks inside (mul_pos bath.kT_pos (Real.log_pos one_lt_two)) h.1 0 (loss_budget he small h)

theorem reserve_iff (bath : ThermalBath) (b : Fin n) (d e : ℕ → ℕ)
    (he : 0 ≤ ε) (small : ε < 1) :
    (∃ E, Funded bath b d e ε E) ↔ ∃ K, ∀ k ≥ K, d k = 0 ∨ n ≤ e k := by
  let price := bath.kT * Real.log 2
  have pos : 0 < price := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  constructor
  · rintro ⟨E,h⟩
    obtain ⟨N,hn⟩ := exists_nat_gt (E 0 / price)
    have bd : BddAbove (Set.range (losses n d e)) := by
      refine ⟨N,?_⟩
      rintro _ ⟨k,rfl⟩
      have pay := loss_budget he small h k
      have bound : price * (losses n d e k : ℝ) ≤ E 0 := by
        simp only [lossClock,losses,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,sub_zero] at pay
        exact pay.trans (sub_le_self _ (h.1 k))
      exact_mod_cast ((le_div_iff₀' pos).mpr bound).trans hn.le
    obtain ⟨K,hK⟩ := Nat.sSup_mem (Set.range_nonempty _) bd
    refine ⟨K,?_⟩
    intro k hk
    have le : losses n d e (k+1) ≤ losses n d e K := by
      rw [hK]
      exact le_csSup bd ⟨_,rfl⟩
    have mono : losses n d e K ≤ losses n d e k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    unfold losses at le mono
    rw [Finset.sum_range_succ] at le
    omega
  · rintro ⟨K,hK⟩
    let cost := fun j => price * (min (d j) (n - e j) : ℕ)
    let E := fun k => ∑ j ∈ Finset.Ico k K, cost j
    refine ⟨E,fun k => Finset.sum_nonneg fun j _ => mul_nonneg pos.le (Nat.cast_nonneg _),?_⟩
    intro k
    rw [deadline_price _ _ _ _ he small]
    by_cases hk : k < K
    · have eq : E k = cost k + E (k+1) := Finset.sum_eq_sum_Ico_succ_bot hk cost
      rw [eq,add_sub_cancel_right]
    · have zero : min (d k) (n-e k) = 0 := by have := hK k (by omega); omega
      simp [E,zero,Finset.Ico_eq_empty_of_le (le_of_not_gt hk),
        Finset.Ico_eq_empty_of_le (show K ≤ k+1 by omega)]

/-- With replenishment and a remaining reserve, a missed return on
every active trial forces cumulative input to grow at least linearly. -/
theorem deadline_supply (he : 0 ≤ ε) (small : ε < 1) (input : ℕ → ℝ)
    (safe : ∀ k, 0 ≤ E k) (active : ∀ k, 0 < d k) (early : ∀ k, e k < n)
    (pay : ∀ k, DeadlineReset bath b (d k) (e k) ε (E k + input k - E (k+1))) (k : ℕ) :
    bath.kT * Real.log 2 * k ≤ E 0 + ∑ j ∈ Finset.range k, input j := by
  have bound (j : ℕ) : bath.kT * Real.log 2 ≤ E j + input j - E (j+1) := by
    have le : (1 : ℝ) ≤ (min (d j) (n - e j) : ℕ) := by
      exact_mod_cast (show 1 ≤ min (d j) (n - e j) by
        have := active j
        have := early j
        omega)
    exact (le_mul_of_one_le_right (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le le).trans
      ((deadline_price _ _ _ _ he small _).mp (pay j))
  suffices h : bath.kT * Real.log 2 * k + E k ≤ E 0 + ∑ j ∈ Finset.range k, input j by
    exact (le_add_of_nonneg_right (safe k)).trans h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,Finset.sum_range_succ]
    linarith [bound k]

#print axioms scan_member
#print axioms scan_join
#print axioms deadline_price
#print axioms loss_budget
#print axioms scan_clocks
#print axioms reserve_iff
#print axioms deadline_supply

section ThermalWindow

variable {Place : Type} (C : RegistrationClock Place) (N : Place → ℝ)
  (hN : ∀ x, 0 < N x)

/-- Sampling premise: a separate local clock permits one return sample
per completed tick, starting on a tick boundary. Q prices only clearing
the first record. The reference clock's own operation is excluded. -/
def TimedReset (x : Place) (b : Fin n) (d : ℕ) (ε t Q : ℝ) :=
  ∃ e : ℕ, (e : ℝ) ≤ (C.placeCount N hN x).elapsed 0 t ∧
    DeadlineReset (C.bath x) b d e ε Q

theorem timed_price (x : Place) (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1)
    {t : ℝ} (ht : 0 ≤ t) (Q : ℝ) :
    TimedReset C N hN x b d ε t Q ↔
      (C.bath x).kT * Real.log 2 *
        (min d (n - ⌊(C.placeCount N hN x).elapsed 0 t⌋₊) : ℕ) ≤ Q := by
  constructor
  · rintro ⟨e,le,ok⟩
    have cap := Nat.le_floor le
    apply le_trans _ ((deadline_price _ _ _ _ he small _).mp ok)
    apply mul_le_mul_of_nonneg_left _ (mul_pos (C.bath x).kT_pos (Real.log_pos one_lt_two)).le
    exact Nat.cast_le.mpr (min_le_min_left _ (Nat.sub_le_sub_left cap n))
  · intro ok
    exact ⟨_,Nat.floor_le ((C.placeCount N hN x).elapsed_nonneg ht),
      (deadline_price _ _ _ _ he small _).mpr ok⟩

theorem timed_free (x : Place) (b : Fin n) {d : ℕ} (hd : 0 < d)
    (he : 0 ≤ ε) (small : ε < 1) (t : ℝ) :
    TimedReset C N hN x b d ε t 0 ↔
      (n : ℝ) ≤ C.kB * (C.T x * N x) / C.ħ * t := by
  rw [← sub_zero t,← RegistrationClock.placeCount_elapsed C N hN x 0 t,sub_zero]
  have zero (e : ℕ) : DeadlineReset (C.bath x) b d e ε 0 ↔ n ≤ e := by
    rw [deadline_price _ _ _ _ he small,← le_div_iff₀'
      (mul_pos (C.bath x).kT_pos (Real.log_pos one_lt_two)),zero_div]
    rw [← Nat.cast_zero (R := ℝ),Nat.cast_le]
    omega
  constructor
  · rintro ⟨e,le,ok⟩
    exact (Nat.cast_le.mpr ((zero e).mp ok)).trans le
  · intro le
    exact ⟨n,le,(zero n).mpr le_rfl⟩

/-- Only binary feasibility observations are compared, at one fixed
ring length and one nonempty initial scan. -/
theorem deadline_tolman (b : Fin n) {d : ℕ} (hd : 0 < d) (he : 0 ≤ ε) (small : ε < 1) :
    (∀ x y t, 0 ≤ t → (TimedReset C N hN x b d ε t 0 ↔ TimedReset C N hN y b d ε t 0)) ↔
      ∃ T₀ : ℝ, ∀ x, C.T x * N x = T₀ := by
  let rate := fun x => C.kB * (C.T x * N x) / C.ħ
  have pos (x) : 0 < rate x :=
    div_pos (mul_pos C.kB_pos (mul_pos (C.T_pos x) (hN x))) C.ħ_pos
  constructor
  · intro same
    have le (x y : Place) : rate x ≤ rate y := by
      let t := (n : ℝ) / rate x
      have ht : 0 < t := div_pos (Nat.cast_pos.mpr (NeZero.pos n)) (pos x)
      have eq : rate x * t = n := mul_div_cancel₀ _ (pos x).ne'
      have test := same x y t ht.le
      rw [timed_free _ _ _ _ _ hd he small,timed_free _ _ _ _ _ hd he small] at test
      exact (mul_le_mul_iff_left₀ ht).mp (eq.le.trans (test.mp eq.ge))
    rw [← RegistrationClock.uniform_iff_tolman]
    intro x y t
    have eq := le_antisymm (le x y) (le y x)
    unfold rate at eq
    simp only [RegistrationClock.ticks_eq,RegistrationClock.tickRate,ThermalTime.properTime]
    convert congrArg (fun r : ℝ => r * t) eq using 1 <;> ring
  · rintro ⟨T₀,eq⟩ x y t _
    rw [timed_free _ _ _ _ _ hd he small,timed_free _ _ _ _ _ hd he small,eq,eq]

theorem static_budget (S : StaticRegistrationClock Place) (x : Place) (b : Fin n) (d : ℕ)
    (he : 0 ≤ ε) (small : ε < 1) {t : ℝ} (ht : 0 ≤ t) (Q : ℝ) :
    TimedReset S.toRegistrationClock S.N S.N_pos x b d ε t Q ↔
      S.kB * S.Tinf * Real.log 2 * (min d (n - ⌊S.killingTicks t⌋₊) : ℕ) ≤ S.N x * Q := by
  rw [timed_price _ _ _ _ _ _ he small ht,RegistrationClock.placeCount_elapsed,
    S.tolman,sub_zero,div_mul_eq_mul_div,← StaticRegistrationClock.killingTicks,
    ← mul_le_mul_iff_right₀ (S.N_pos x)]
  change S.N x * (S.kB * S.T x * Real.log 2 * _) ≤ _ ↔ _
  rw [← S.tolman x]
  ring_nf

/-- If the reference clock is itself run solely for the return samples,
its paid cycles must be included. Taking no further samples attains the
minimum over all allowed stopping choices in the reset ledger. -/
theorem dedicated_clock (x : Place) (b : Fin n) (d : ℕ) (he : 0 ≤ ε) (small : ε < 1)
    {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    (∃ (e : ℕ) (Q : ℝ), (e : ℝ) ≤ (C.placeCount N hN x).elapsed 0 t ∧
      DeadlineReset (C.bath x) b d e ε Q ∧ C.heat x e + Q ≤ B) ↔
      C.kB * C.T x * Real.log 2 * (min d n : ℕ) ≤ B := by
  let price := C.kB * C.T x * Real.log 2
  have pos : 0 < price := mul_pos (C.kT_pos x) (Real.log_pos one_lt_two)
  constructor
  · rintro ⟨e,Q,_,reset,paid⟩
    have low : price * (min d (n-e) : ℕ) ≤ Q :=
      (deadline_price _ _ _ _ he small _).mp reset
    have ticks : price * e ≤ C.heat x e := by rw [mul_comm]; exact C.heat_ge x e
    have cnt : (min d n : ℕ) ≤ e + min d (n-e) := by omega
    apply le_trans _ paid
    have le := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr cnt) pos.le
    rw [Nat.cast_add,mul_add] at le
    exact le.trans (add_le_add ticks low)
  · intro le
    refine ⟨0,B,by simpa using (C.placeCount N hN x).elapsed_nonneg ht,?_,?_⟩
    · rw [deadline_price _ _ _ _ he small,Nat.sub_zero]
      exact le
    · simp [RegistrationClock.heat]

#print axioms timed_price
#print axioms timed_free
#print axioms deadline_tolman
#print axioms static_budget
#print axioms dedicated_clock

end ThermalWindow

end Deadline

end Revisit

end Circulation

end Scalar

end Exposure

end Driven

end PhaseRecord

end Anchor

end Restoration

end Series

end PhysicalMerge

end Timing

end Overflow

end Trigger

end Preparation

end DepthEnergy

end Auxiliary

end Deposit

end Matched

end RadialData

end Radial

end CountProbes

end Spectrum

end Reservoir

end Route

end SpineCutBudget.SharedHorizon.Density.Single
end
