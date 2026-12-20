import Unification.RegistrationHeat.PhaseOrbit
import Unification.RegistrationHeat.InfiniteLadder

/-!
# Finite sector records of an untruncated thermal oscillator

The readout keeps the lowest k base-B digits of the level number.
The energy basis, this readout and the wedge state are supplied.
-/

namespace Unification.RegistrationCore.ThermalDigits

open Filter Topology Landauer MeasurementAsErasure Unification.Unruh InfiniteLadder
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum
open Shared Shared.Ladder

noncomputable section

variable {B : ℕ} [NeZero B] {q : ℝ}

def weight (q : ℝ) (t : ℕ) (a : Fin B) := q ^ (a.val * B ^ t)

def partition (B : ℕ) (q : ℝ) (t : ℕ) := ∑ a : Fin B, weight q t a

theorem positive (hq : 0 < q) (t : ℕ) : 0 < partition B q t :=
  Finset.sum_pos (fun _ _ => by unfold weight; positivity) Finset.univ_nonempty

def sectorLaw (hq : 0 < q) (t : ℕ) : ProbDist (Fin B) where
  prob a := weight q t a / partition B q t
  nonneg a := div_nonneg (by unfold weight; positivity) (positive hq t).le
  sum_eq_one := by rw [← Finset.sum_div]; exact div_self (positive hq t).ne'

def record (B : ℕ) [NeZero B] (hq : 0 < q) (k : ℕ) : ProbDist (Fin k → Fin B) where
  prob x := ∏ t, (sectorLaw hq t.val).prob (x t)
  nonneg x := Finset.prod_nonneg fun _ _ => ProbDist.nonneg _ _
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun (t : Fin k) (a : Fin B) => (sectorLaw hq t.val).prob a)]
    simp [ProbDist.sum_eq_one]

def index {k : ℕ} (x : Fin k → Fin B) := tone (fun t => B ^ t) x

omit [NeZero B] in
theorem index_eq {k : ℕ} (x : Fin k → Fin B) :
    index x = (finFunctionFinEquiv x).val := (finFunctionFinEquiv_apply x).symm

omit [NeZero B] in
theorem partition_product (q : ℝ) (k : ℕ) :
    (∏ t : Fin k, partition B q t.val) = ∑ n ∈ Finset.range (B ^ k), q ^ n := by
  unfold partition
  rw [Fintype.prod_sum (fun (t : Fin k) (a : Fin B) => weight q t.val a),
    ← Fin.sum_univ_eq_sum_range,← finFunctionFinEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weight,Finset.prod_pow_eq_pow_sum,finFunctionFinEquiv_apply]

theorem record_prob (hq : 0 < q) {k : ℕ} (x : Fin k → Fin B) :
    (record B hq k).prob x = q ^ index x / ∑ n ∈ Finset.range (B ^ k), q ^ n := by
  simp only [record,sectorLaw,Finset.prod_div_distrib,partition_product,weight,
    Finset.prod_pow_eq_pow_sum,index,tone]

/-- Summing the entire residue class, including the tail above the
finite register, gives exactly the independent digit law. -/
theorem geometric_record (hq : 0 < q) (lt : q < 1) {k : ℕ} (x : Fin k → Fin B) :
    HasSum (fun j : ℕ => (geom q hq.le lt).p (index x + B ^ k * j))
      ((record B hq k).prob x) := by
  have pos : 0 < B ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne B)) _
  have r : q ^ (B ^ k) < 1 := pow_lt_one₀ hq.le lt pos.ne'
  have e := (hasSum_geometric_of_lt_one (pow_nonneg hq.le (B ^ k)) r).mul_left
    ((1 - q) * q ^ index x)
  rw [record_prob,geom_sum_eq lt.ne]
  have z : q ^ B ^ k - 1 ≠ 0 := sub_ne_zero.mpr r.ne
  have y : 1 - q ^ B ^ k ≠ 0 := sub_ne_zero.mpr r.ne'
  have a : q - 1 ≠ 0 := sub_ne_zero.mpr lt.ne
  convert e using 1
  · funext j
    simp only [geom,schmidtCoeffSq,pow_add,pow_mul,mul_assoc]
  · field_simp
    ring

theorem wedge_record {ħ ω κ : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ)
    {k : ℕ} (x : Fin k → Fin B) :
    HasSum (fun j : ℕ => (wedgeState hħ hω hκ).p (index x + B ^ k * j))
      ((record B (rindlerBase_mem_Ioo ω κ hω hκ).1 k).prob x) := by
  simp only [wedgeState_p]
  exact geometric_record _ (rindlerBase_mem_Ioo ω κ hω hκ).2 x

theorem entropy (hq : 0 < q) (k : ℕ) :
    shannonEntropy (record B hq k) = truncEntropy q (B ^ k - 1) := by
  have pos : 0 < B ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne B)) _
  unfold shannonEntropy truncEntropy truncZ
  rw [Nat.sub_add_cancel pos,← Fin.sum_univ_eq_sum_range,← finFunctionFinEquiv.sum_comp]
  simp only [record_prob,index_eq]

theorem entropy_limit (h : 1 < B) (hq : 0 < q) (lt : q < 1) :
    Tendsto (fun k => shannonEntropy (record B hq k)) atTop
      (𝓝 (boseEntropy (meanOccupation q))) := by
  simp only [entropy]
  exact (tendsto_truncEntropy lt hq).comp
    ((tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt h))

theorem sector_ratio (hq : 0 < q) (t : ℕ) (a b : Fin B) (e : b.val = a.val + 1) :
    (sectorLaw hq t).prob b = q ^ (B ^ t) * (sectorLaw hq t).prob a := by
  simp only [sectorLaw,weight,e,add_mul,one_mul,pow_add]
  ring

theorem full (hq : 0 < q) (k : ℕ) (x : Fin k → Fin B) :
    0 < (record B hq k).prob x := by
  simp only [record,sectorLaw]
  exact Finset.prod_pos fun i _ => div_pos (by unfold weight; positivity) (positive hq _)

theorem passive (hq : 0 < q) (lt : q < 1) (k : ℕ) :
    Passive (fun t => B ^ t) (record B hq k) := by
  apply (ordered _).mpr
  intro i j le
  by_cases hj : j < B ^ k
  · have e (a : ℕ) (ha : a < B ^ k) :
        pop (fun t => B ^ t) (record B hq k) a =
          q ^ a / ∑ n ∈ Finset.range (B ^ k), q ^ n := by
      let x : Fin k → Fin B := finFunctionFinEquiv.symm (⟨a,ha⟩ : Fin (B ^ k))
      have hx : index x = a := by rw [index_eq]; simp [x]
      rw [← hx,← record_prob]
      exact at_word _ _
    rw [e i (le.trans_lt hj),e j hj]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq.le lt.le le)
      (Finset.sum_nonneg fun _ _ => by positivity)
  · have empty : pop (fun t => B ^ t) (record B hq k) j = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      apply ite_eq_right
      change index x ≠ j
      rw [index_eq]
      exact fun e => hj (e ▸ (finFunctionFinEquiv x).isLt)
    rw [empty]
    exact Finset.sum_nonneg fun x _ => by split; exact ProbDist.nonneg _ _; exact le_rfl

theorem schedule {T : ℝ} [Fact (0 < T)] {m : ℕ} {L : Law T} (h : 1 < B)
    (hm : 0 < m) (law : Represents m L) (hq : 0 < q) (lt : q < 1) (w : ℕ → ℕ) :
    (∀ k, separates L B w k ∧ Passive w (record B hq k)) ↔ w = fun t => B ^ t := by
  constructor
  · intro test
    exact selected h hm law _ (full hq) (fun k => (test k).1) (fun k => (test k).2)
  · rintro rfl k
    exact ⟨powers hm law _ _,passive hq lt k⟩

theorem entropy_step (hq : 0 < q) (k : ℕ) :
    shannonEntropy (record B hq (k+1)) =
      shannonEntropy (sectorLaw (B := B) hq k) + shannonEntropy (record B hq k) := by
  rw [← shannonEntropy_prod]
  unfold shannonEntropy
  rw [← (Fin.snocEquiv (n := k) (fun _ => Fin B)).sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨a,x⟩ _
  simp [record,Fin.prod_univ_castSucc,Fin.snocEquiv_apply,ProbDist.prod,mul_comm]

theorem entropy_digits (hq : 0 < q) (k : ℕ) :
    (∑ t ∈ Finset.range k, shannonEntropy (sectorLaw (B := B) hq t)) =
      shannonEntropy (record B hq k) := by
  induction k with
  | zero => simp [entropy,truncEntropy,truncZ]
  | succ k ih => rw [Finset.sum_range_succ,ih,entropy_step,add_comm]

theorem bounded (h : 1 < B) (hq : 0 < q) (lt : q < 1) (k : ℕ) :
    shannonEntropy (record B hq k) ≤ boseEntropy (meanOccupation q) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (entropy_limit h hq lt)
  filter_upwards [eventually_ge_atTop k] with n hn
  change shannonEntropy (record B hq k) ≤ shannonEntropy (record B hq n)
  rw [← entropy_digits,← entropy_digits]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun _ _ _ => shannonEntropy_nonneg _)

open HorizonPencil Jacobson

/-- The arriving label at step t is an injective relabelling of digit t.
No condition on its correlation with prior memory is imposed. -/
def Reads (hq : 0 < q) (P : PencilRecord) : Prop :=
  ∃ (b : ℕ) (_ : NeZero b), 1 < b ∧
    ∀ t < P.q - P.p, ∃ f : Fin b ↪ P.β,
      P.hist.toCorrRecordHistory.label (P.p + t) = pushDist f (sectorLaw hq t)

theorem ceiling (hq : 0 < q) (lt : q < 1) (P : PencilRecord) (reads : Reads hq P) :
    P.hist.condInfo P.p P.q ≤ boseEntropy (meanOccupation q) := by
  obtain ⟨b,inst,h,r⟩ := reads
  apply (P.hist.toCorrRecordHistory.condInfo_le_labelInfo P.p P.q).trans
  apply le_trans _ (bounded h hq lt (P.q - P.p))
  rw [CorrRecordHistory.labelInfo,Finset.sum_Ico_eq_sum_range,← entropy_digits]
  apply le_of_eq
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨f,e⟩ := r t (Finset.mem_range.mp ht)
  rw [e,(shannonEntropy_push_eq_iff_injOn _ _).mpr f.injective.injOn]

variable {d : ℕ} {G : HorizonGeometry d} {A : Type*} {R : LostRegistrars G A}
  {C : CrossSection G} (c : HorizonCut R C) {v : Fin d → ℝ}

theorem area_ceiling (hq : 0 < q) (lt : q < 1) (hv : IsNull v)
    (reads : Reads hq (c.pencil v)) (start : c.SaturatedStart v)
    (stop : c.SaturatedStop v) (free : c.MergeFree v) :
    0 ≤ Real.log 2 * (C.σ * G.deltaA v) ∧
      Real.log 2 * (C.σ * G.deltaA v) ≤ boseEntropy (meanOccupation q) := by
  rw [← c.growth_eq hv, (c.pencil v).hist.growth_eq_info_of_saturated_mergeFree
    (c.pencil v).hpq start stop free]
  exact ⟨Finset.sum_nonneg fun _ _ => condEntropy_nonneg _,ceiling hq lt _ reads⟩

/-- Even allowing the radix and number of digits to vary, a fixed
geometric parameter cannot support a nonzero area response at all
positive rescalings of a null generator under these record conditions. -/
theorem fixed_mode (hq : 0 < q) (lt : q < 1) (hv : IsNull v)
    (all : ∀ t : ℝ, 0 < t → Reads hq (c.pencil (t • v)) ∧ c.SaturatedStart (t • v) ∧
      c.SaturatedStop (t • v) ∧ c.MergeFree (t • v)) : G.deltaA v = 0 := by
  let a := Real.log 2 * (C.σ * G.deltaA v)
  let s := boseEntropy (meanOccupation q)
  have bound (t : ℝ) (ht : 0 < t) : 0 ≤ t ^ 2 * a ∧ t ^ 2 * a ≤ s := by
    obtain ⟨r,h₁,h₂,f⟩ := all t ht
    obtain ⟨null,e⟩ := deltaA_smul G hv ht.ne'
    have h := area_ceiling c hq lt null r h₁ h₂ f
    rw [e,show Real.log 2 * (C.σ * (t ^ 2 * G.deltaA v)) = t ^ 2 * a by unfold a; ring] at h
    exact h
  have b := bound 1 one_pos
  simp only [one_pow,one_mul] at b
  have z : a = 0 := by
    by_contra ne
    have pos := b.1.lt_of_ne (Ne.symm ne)
    let t := s / a + 1
    have ht : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (b.1.trans b.2) pos.le)
    have big : s < t * a := by unfold t; rw [add_mul,div_mul_cancel₀ _ ne]; linarith
    have sq : t ≤ t ^ 2 := by nlinarith
    exact big.not_ge ((mul_le_mul_of_nonneg_right sq pos.le).trans (bound t (by linarith)).2)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (Real.log_pos one_lt_two).ne')).resolve_left C.σ_pos.ne'

/-- A variable thermal state must supply enough mean occupation
for the area response on each pencil. -/
theorem occupation (hq : 0 < q) (lt : q < 1) (hv : IsNull v)
    (reads : Reads hq (c.pencil v)) (start : c.SaturatedStart v)
    (stop : c.SaturatedStop v) (free : c.MergeFree v) :
    Real.exp (Real.log 2 * (C.σ * G.deltaA v) - 1) ≤ 2 + meanOccupation q := by
  have b := entropy_le_log (geom q hq.le lt) (geom_finiteEntropy hq.le lt hq)
    (geom_finiteEnergy hq.le lt)
  rw [geom_energy,geom_entropy hq.le lt hq] at b
  have pos : 0 < 2 + meanOccupation q := by
    have e := energy_quanta_nonneg (geom q hq.le lt)
    rw [geom_energy] at e
    linarith
  rw [← Real.le_log_iff_exp_le pos]
  exact sub_le_iff_le_add.mpr ((area_ceiling c hq lt hv reads start stop free).2.trans b)

/-- Neither endpoint saturation nor absence of mergers is required
to bound the quantum entropy gain by the oscillator entropy. -/
theorem quantum_bound (Q : QuantumHorizonStretch c) (hq : 0 < q) (lt : q < 1)
    (hv : IsNull v) (reads : Reads hq (c.pencil v)) :
    PhaseOrbit.produced Q v ≤ Real.log 2 * R.bits v ∧
      Real.log 2 * R.bits v ≤ min (PhaseOrbit.accounted c v) (boseEntropy (meanOccupation q)) := by
  obtain ⟨lower,upper⟩ := PhaseOrbit.squeeze Q hv
  refine ⟨lower,le_min upper ?_⟩
  rw [← c.labels_are_lost v hv]
  exact ceiling hq lt _ reads

#print axioms occupation
#print axioms quantum_bound
#print axioms bounded
#print axioms ceiling
#print axioms area_ceiling
#print axioms fixed_mode
#print axioms sector_ratio
#print axioms full
#print axioms passive
#print axioms schedule
#print axioms entropy_step
#print axioms entropy_digits
#print axioms geometric_record
#print axioms wedge_record
#print axioms entropy
#print axioms entropy_limit
#print axioms positive
#print axioms index_eq
#print axioms partition_product
#print axioms record_prob

end
end Unification.RegistrationCore.ThermalDigits
