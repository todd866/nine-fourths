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

namespace Bank

/-- Each independent oscillator contributes the parity of its level. -/
def bit (hq : 0 < q) : ProbDist (Fin 2) := sectorLaw hq 0

theorem bit_entropy (hq : 0 < q) :
    shannonEntropy (bit hq) = Real.binEntropy (q / (1 + q)) := by
  have e : 1 - q / (1 + q) = 1 / (1 + q) := by field_simp; ring
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,e]
  simp [bit,shannonEntropy,sectorLaw,partition,weight,Fin.sum_univ_two,Real.negMulLog]

theorem bit_lt (hq : 0 < q) (lt : q < 1) : shannonEntropy (bit hq) < Real.log 2 := by
  rw [bit_entropy,Real.binEntropy_lt_log_two]
  intro e
  field_simp at e
  linarith

theorem parallel (p : ProbDist (Fin 2)) (n : ℕ) :
    shannonEntropy (iid p n) = n * shannonEntropy p := by
  induction n with
  | zero => simp [shannonEntropy,iid]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _ : ℝ),← ih,← shannonEntropy_prod]
    unfold shannonEntropy
    rw [← (Fin.snocEquiv (n := n) (fun _ => Fin 2)).sum_comp]
    apply Finset.sum_congr rfl
    rintro ⟨a,x⟩ _
    simp [iid,Fin.prod_univ_castSucc,Fin.snocEquiv_apply,ProbDist.prod,mul_comm]

/-- Even correlated parity labels cannot fill a binary register if
one marginal is the parity of a positive-frequency thermal mode. -/
theorem strict {n : ℕ} (p : ProbDist (Fin (n+1) → Fin 2)) (hq : 0 < q) (lt : q < 1)
    (last : pushDist (fun x => x (Fin.last n)) p = bit hq) :
    shannonEntropy p < (↑(n+1 : ℕ) : ℝ) * Real.log 2 := by
  let e := (Fin.snocEquiv (n := n) (fun _ => Fin 2)).symm
  let J := pushDist e p
  have a : fstDist J = bit hq := by
    unfold J fstDist
    rw [pushDist_pushDist]
    exact last
  have b : shannonEntropy J = shannonEntropy p :=
    (shannonEntropy_push_eq_iff_injOn _ _).mpr e.injective.injOn
  have s : condEntropy J ≤ (n : ℝ) * Real.log 2 := by
    apply (condEntropy_le _).trans
    simpa [Fintype.card_fun,Real.log_pow] using shannonEntropy_le_log_card (sndDist J)
  rw [← b,shannonEntropy_eq_add_condEntropy,a,Nat.cast_succ,add_mul,one_mul]
  linarith [bit_lt hq lt]

/-- At finite positive frequency no parity bit has entropy ln 2.
An integral bit target therefore needs one additional oscillator. -/
def count (b : ℝ) : ℕ := if b = 0 then 0 else ⌊b⌋₊ + 1

theorem least {b : ℝ} (hb : 0 ≤ b) (hq : 0 < q) (lt : q < 1) (n : ℕ)
    (enough : Real.log 2 * b ≤ shannonEntropy (iid (bit hq) n)) : count b ≤ n := by
  unfold count
  split
  · omega
  next ne =>
    have pos := hb.lt_of_ne (Ne.symm ne)
    rw [parallel] at enough
    have hn : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at enough
      exact (mul_pos (Real.log_pos one_lt_two) pos).not_ge enough
    have e := enough.trans_lt (mul_lt_mul_of_pos_left (bit_lt hq lt)
      (by exact_mod_cast hn : 0 < (n : ℝ)))
    rw [mul_comm] at e
    exact Nat.floor_lt hb |>.mpr (lt_of_mul_lt_mul_right e (Real.log_pos one_lt_two).le)

theorem minimum {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (p : ProbDist (Fin (n+1) → Fin 2))
    (hq : 0 < q) (lt : q < 1) (last : pushDist (fun x => x (Fin.last n)) p = bit hq)
    (enough : Real.log 2 * b ≤ shannonEntropy p) : count b ≤ n + 1 := by
  have e := enough.trans_lt (strict p hq lt last)
  rw [mul_comm] at e
  have small := (Nat.floor_lt hb).mpr (lt_of_mul_lt_mul_right e (Real.log_pos one_lt_two).le)
  unfold count
  split <;> omega

theorem fit {b : ℝ} (hb : 0 ≤ b) :
    ∃ (q : ℝ) (hq : 0 < q), q < 1 ∧
      shannonEntropy (iid (bit hq) (count b)) = Real.log 2 * b := by
  by_cases z : b = 0
  · exact ⟨1/2,by norm_num,by norm_num,by rw [parallel,z]; simp [count]⟩
  let n := count b
  have e : b < (n : ℝ) := by simpa [n,count,z] using Nat.lt_floor_add_one b
  have hn := hb.trans_lt e
  let a := Real.log 2 * b / n
  have ha : 0 < a := div_pos (mul_pos (Real.log_pos one_lt_two) (hb.lt_of_ne (Ne.symm z))) hn
  have low : Real.binEntropy 0 < a := by simpa
  have high : a < Real.binEntropy (2:ℝ)⁻¹ := by
    rw [Real.binEntropy_two_inv]
    exact (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left e (Real.log_pos one_lt_two))
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    Real.binEntropy_continuous.continuousOn ⟨low.le,high.le⟩
  have pos : 0 < p := hp.1.lt_of_ne fun h => low.ne (h ▸ eq)
  have half : p < 2⁻¹ := hp.2.lt_of_ne fun h => high.ne (by rw [← h,eq])
  have u : 0 < 1 - p := by linarith
  refine ⟨p / (1-p),div_pos pos u,(div_lt_iff₀ u).mpr (by linarith),?_⟩
  have r : p / (1-p) / (1 + p / (1-p)) = p := by field_simp; ring
  rw [parallel,bit_entropy,r,eq]
  exact mul_div_cancel₀ _ hn.ne'

theorem tune {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ (ω : ℝ) (hω : 0 < ω),
      shannonEntropy (iid (bit (rindlerBase_mem_Ioo ω κ hω hκ).1) (count b)) =
        Real.log 2 * b := by
  obtain ⟨r,hr,lt,e⟩ := fit hb
  let ω := -Real.log r * κ / (2 * Real.pi)
  have hω : 0 < ω := div_pos (mul_pos (neg_pos.mpr (Real.log_neg hr lt)) hκ)
    (by positivity)
  have eq : rindlerBase ω κ = r := by
    unfold rindlerBase
    rw [show -2 * Real.pi * ω / κ = Real.log r by
      unfold ω; field_simp,Real.exp_log hr]
  refine ⟨ω,hω,?_⟩
  simpa only [parallel,bit_entropy,eq] using e

theorem parity {ħ ω κ : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (hκ : 0 < κ) (a : Fin 2) :
    HasSum (fun j : ℕ => (wedgeState hħ hω hκ).p (a.val + 2 * j))
      ((bit (rindlerBase_mem_Ioo ω κ hω hκ).1).prob a) := by
  simpa [index,tone,bit,record] using wedge_record hħ hω hκ (fun _ : Fin 1 => a)

variable (W : WitnessData) [NeZero d]

theorem nonneg (k : Fin d → ℝ) : 0 ≤ (W.lost d).bits k := by
  rw [W.lost_bits]
  exact mul_nonneg W.σ_pos.le (W.horizon_deltaA_nonneg k)

def frequency (k : Fin d → ℝ) := (tune (nonneg W k) W.κ_pos).choose

theorem frequency_pos (k : Fin d → ℝ) : 0 < frequency W k :=
  (tune (nonneg W k) W.κ_pos).choose_spec.choose

abbrev Word (k : Fin d → ℝ) := Fin (count ((W.lost d).bits k)) → Fin 2

def labels (k : Fin d → ℝ) : ProbDist (Word W k) :=
  iid (bit (rindlerBase_mem_Ioo _ _ (frequency_pos W k) W.κ_pos).1) _

/-- The append distribution is a product of the actual parity
marginals of the untruncated wedge modes. -/
theorem source (k : Fin d → ℝ) (x : Word W k) :
    (labels W k).prob x = ∏ i, ∑' j : ℕ,
      (wedgeState W.ħ_pos (frequency_pos W k) W.κ_pos).p ((x i).val + 2 * j) := by
  simp only [labels,iid]
  exact Finset.prod_congr rfl fun i _ =>
    (parity W.ħ_pos (frequency_pos W k) W.κ_pos (x i)).tsum_eq.symm

theorem calibrated (k : Fin d → ℝ) :
    shannonEntropy (labels W k) = Real.log 2 * (W.lost d).bits k :=
  (tune (nonneg W k) W.κ_pos).choose_spec.choose_spec

theorem total (k : Fin d → ℝ) :
    shannonEntropy W.μ₀ + shannonEntropy (labels W k) = W.cap₁ k := by
  rw [W.μ₀_entropy,calibrated,W.lost_bits,WitnessData.cap₀,WitnessData.cap₁]
  ring

def pencil (k : Fin d → ℝ) : PencilRecord where
  R := Fin (entN W.h₀_nonneg + 1) × Word W k
  β := Word W k
  bath := W.bath
  hist := appendRecord W.bath W.μ₀ (labels W k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
    (total W k).le
  p := 0
  q := 1
  hpq := zero_le_one

def cut : HorizonCut (W.lost d) (W.crossSection d) where
  pencil k := pencil W k
  capacity_start k hk := W.cut.capacity_start k hk
  capacity_stop k hk := W.cut.capacity_stop k hk
  labels_are_lost k _ :=
    (appendRecord_condInfo W.bath W.μ₀ (labels W k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (total W k).le).trans (calibrated W k)

def quantum : QuantumHorizonStretch (cut (d := d) W) where
  V k := Word W k
  quantum k := appendQuantum W.bath W.μ₀ (labels W k) 0
  realises k _ := (appendQuantum_toHistory W.bath W.μ₀ (labels W k) 0).symm

theorem scaling {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    let b := t ^ 2 * (W.lost d).bits k
    let n : ℝ := count ((W.lost d).bits (t • k))
    b < n ∧ n ≤ b + 1 := by
  rw [W.lost_bits_smul hk ht]
  have pos := mul_pos (sq_pos_of_ne_zero ht) (W.lost_bits_pos hk)
  simp only [count,ite_eq_right pos.ne',Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le pos.le) _⟩

theorem saturated : (cut (d := d) W).HorizonSaturated := fun k _ =>
  ⟨appendRecord_saturated_zero W.bath W.μ₀ (labels W k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (total W k).le W.μ₀_entropy,
    appendRecord_saturated_one W.bath W.μ₀ (labels W k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (total W k).le (total W k)⟩

theorem merge_free : (cut (d := d) W).HorizonMergeFree := fun k _ =>
  appendRecord_mergeFree W.bath W.μ₀ (labels W k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
    (total W k).le

/-- This is an inverse construction for the given dust geometry.
The zero heat refers only to the append process. -/
theorem exact_append (k : Fin d → ℝ) :
    (cut W).heat k = 0 ∧ PhaseOrbit.accounted (cut W) k = PhaseOrbit.produced (quantum W) k ∧
    PhaseOrbit.produced (quantum W) k = Real.log 2 * (W.σ * (W.horizon d).deltaA k) := by
  let J := appendHistory W.bath W.μ₀ (labels W k) 0
  have zero : (cut W).heat k = 0 := by
    change J.heat 0 1 = 0
    simp only [CorrRecordHistory.heat,Nat.Ico_zero_eq_range,Finset.range_one,
      Finset.sum_singleton,J,appendHistory,tightProcess,appendJoint,fstDist_prod,
      shannonEntropy_prod,shannonEntropy_pointMass,add_zero,sub_self,mul_zero]
  have eq : PhaseOrbit.produced (quantum W) k = shannonEntropy (labels W k) := by
    simp only [PhaseOrbit.produced,PhaseOrbit.density_eq]
    exact appendQHist_entropy (labels W k) 0
  rw [eq]
  refine ⟨zero,?_,by rw [calibrated,W.lost_bits]⟩
  simp only [PhaseOrbit.accounted,zero,zero_div,zero_add]
  change shannonEntropy (J.record (0+1)) - shannonEntropy (J.record 0) = _
  unfold J
  rw [appendHistory_record_succ,appendHistory_record_zero,shannonEntropy_prod,
    shannonEntropy_prod,shannonEntropy_pointMass]
  ring

theorem shared_gain {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 0 < m)
    (L : Law T) (law : Represents m L) (k : Fin d → ℝ) :
    let H := ((quantum W).quantum k).hist
    vonNeumannEntropy (Shared.state hm L law H 1) -
      vonNeumannEntropy (Shared.state hm L law H 0) =
        Real.log 2 * (W.σ * (W.horizon d).deltaA k) := by
  have e := (exact_append W k).2.2
  simp only [PhaseOrbit.produced,PhaseOrbit.density_eq] at e
  simp only [Shared.state_eq]
  exact e

#print axioms bit_entropy
#print axioms bit_lt
#print axioms parallel
#print axioms strict
#print axioms least
#print axioms minimum
#print axioms fit
#print axioms tune
#print axioms parity
#print axioms nonneg
#print axioms frequency_pos
#print axioms source
#print axioms calibrated
#print axioms total
#print axioms scaling
#print axioms saturated
#print axioms merge_free
#print axioms exact_append
#print axioms shared_gain

end Bank

namespace Response

open Matrix
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState classical_entropy)

def rotate (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x]

theorem unitary (x : ℝ) : (rotate x)ᴴ * rotate x = 1 := by
  have a : (Real.sin x : ℂ)^2 + (Real.cos x : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotate,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      -Complex.ofReal_cos,-Complex.ofReal_sin] <;> first | ring1 | linear_combination a

def trial (hq : 0 < q) (x : ℝ) : QuantumHistory (Fin 2) (Fin 2) where
  ρ₀ := classicalState (Bank.bit hq)
  U _ := rotate x
  unitary _ := unitary x
  blk _ := id

def excited (q : ℝ) := q / (1 + q)

def after (q x : ℝ) := excited q + (1 - 2 * excited q) * Real.sin x ^ 2

def outcome (hq : 0 < q) (x : ℝ) := diagDist ((trial hq x).state 1)

theorem born (hq : 0 < q) (x : ℝ) : (outcome hq x).prob 1 = after q x := by
  rw [outcome,QuantumHistory.state_succ]
  simp only [diagDist,pinchDensity_mat,pinch_apply,ite_true]
  change (unitaryConj (rotate x) (classicalState (Bank.bit hq)).mat 1 1).re = _
  have a : (Bank.bit hq).prob 0 = 1 / (1 + q) := by
    simp [Bank.bit,sectorLaw,weight,partition,Fin.sum_univ_two]
  have b : (Bank.bit hq).prob 1 = q / (1 + q) := by
    simp [Bank.bit,sectorLaw,weight,partition,Fin.sum_univ_two]
  simp [unitaryConj,rotate,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
    vecMul,dotProduct,classicalState,a,b,after,excited,
    -Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div,-one_div]
  field_simp
  linear_combination q * (Real.sin_sq_add_cos_sq x)

theorem binary (p : ProbDist (Fin 2)) :
    shannonEntropy p = Real.binEntropy (p.prob 1) := by
  have e : 1 - p.prob 1 = p.prob 0 := by
    have a := p.sum_eq_one
    rw [Fin.sum_univ_two] at a
    linarith
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,e]
  simp [shannonEntropy,Fin.sum_univ_two,Real.negMulLog]

def gain (hq : 0 < q) (x : ℝ) :=
  vonNeumannEntropy ((trial hq x).state 1) - vonNeumannEntropy ((trial hq x).state 0)

theorem gain_eq (hq : 0 < q) (x : ℝ) :
    gain hq x = Real.binEntropy (after q x) - Real.binEntropy (excited q) := by
  have e : pinchDensity (fun i => i) ((trial hq x).state 1) = (trial hq x).state 1 := by
    apply DensityMatrix.ext
    rw [QuantumHistory.state_succ]
    ext i j
    by_cases h : i = j <;> simp [pinchDensity_mat,pinch_apply,trial,h]
  have b := vonNeumann_pinch_id ((trial hq x).state 1)
  rw [e] at b
  rw [gain,b]
  change shannonEntropy (outcome hq x) - vonNeumannEntropy (classicalState (Bank.bit hq)) = _
  rw [binary,born,classical_entropy,Bank.bit_entropy]
  rfl

def contrast (q : ℝ) := 1 - 2 * excited q

theorem response (q : ℝ) (a : ℝ) :
    Tendsto (fun t : ℝ => (after q (t*a) - excited q) / t^2) (𝓝[≠] 0)
      (𝓝 (contrast q * a^2)) := by
  have s : ContinuousAt (dslope Real.sin 0) 0 :=
    continuousAt_dslope_same.mpr Real.differentiableAt_sin
  have f : Tendsto (fun t : ℝ => t*a) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_id.continuousWithinAt (x := (0:ℝ))
      (s := ({0} : Set ℝ)ᶜ)).tendsto.mul_const a
  have e := ((s.tendsto.comp f).pow 2).const_mul (contrast q * a^2)
  rw [dslope_same,Real.deriv_sin,Real.cos_zero,one_pow,mul_one] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  have h := sub_smul_dslope Real.sin 0 (t*a)
  simp only [sub_zero,smul_eq_mul,Real.sin_zero] at h
  simp only [Function.comp_apply,after,contrast,← h]
  field_simp
  ring

theorem weak_gain (hq : 0 < q) (a : ℝ) :
    Tendsto (fun t : ℝ => gain hq (t*a) / t^2) (𝓝[≠] 0)
      (𝓝 (contrast q * a^2 * (-Real.log q))) := by
  have pos : 0 < excited q := by unfold excited; positivity
  have low : excited q < 1 := (div_lt_one (by positivity : 0 < 1+q)).mpr (by linarith)
  have f : ContinuousAt (dslope Real.binEntropy (excited q)) (excited q) :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_binEntropy pos.ne' low.ne)
  have g : Tendsto (fun t : ℝ => after q (t*a)) (𝓝[≠] 0) (𝓝 (excited q)) := by
    have hc : Continuous (fun t : ℝ => after q (t*a)) := by unfold after; fun_prop
    simpa [after] using (hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  have b := (response q a).mul (f.tendsto.comp g)
  have log : dslope Real.binEntropy (excited q) (excited q) = -Real.log q := by
    rw [dslope_same,Real.deriv_binEntropy,← Real.log_div (sub_ne_zero.mpr low.ne') pos.ne',
      show (1 - excited q) / excited q = q⁻¹ by unfold excited; field_simp; ring,Real.log_inv]
  rw [log] at b
  apply b.congr'
  filter_upwards with t
  have e := sub_smul_dslope Real.binEntropy (excited q) (after q (t*a))
  rw [smul_eq_mul] at e
  simp only [Function.comp_apply,gain_eq]
  rw [div_mul_eq_mul_div,e]

#print axioms unitary
#print axioms born
#print axioms binary
#print axioms gain_eq
#print axioms response
#print axioms weak_gain

/-- Each row specifies one linear coupling. Frequencies and directions
are fixed before a probe k is chosen. -/
structure ArrayData (d n : ℕ) where
  ħ : ℝ
  κ : ℝ
  hp : 0 < ħ
  kp : 0 < κ
  ω : Fin n → ℝ
  wp : ∀ i, 0 < ω i
  row : Fin n → Fin d → ℝ

namespace ArrayData

variable {n : ℕ} (D : ArrayData d n)

def base (i : Fin n) := rindlerBase (D.ω i) D.κ

theorem valid (i : Fin n) : 0 < D.base i ∧ D.base i < 1 :=
  rindlerBase_mem_Ioo _ _ (D.wp i) D.kp

def temperature := D.ħ * D.κ / (2 * Real.pi)

def entropyWeight (i : Fin n) := contrast (D.base i) * (-Real.log (D.base i))

def energyWeight (i : Fin n) := D.ħ * D.ω i * contrast (D.base i)

theorem thermal (i : Fin n) : D.energyWeight i = D.temperature * D.entropyWeight i := by
  unfold energyWeight temperature entropyWeight base rindlerBase
  rw [Real.log_exp]
  have := D.kp
  field_simp

def form (w : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • vecMulVec (D.row i) (D.row i)

theorem symmetric (w : Fin n → ℝ) : (D.form w).IsSymm := by
  unfold IsSymm
  ext i j
  simp [form,Matrix.sum_apply,vecMulVec,mul_comm]

theorem quadratic (w : Fin n → ℝ) (k : Fin d → ℝ) :
    k ⬝ᵥ (D.form w *ᵥ k) = ∑ i, w i * (D.row i ⬝ᵥ k)^2 := by
  rw [form,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,vecMulVec_mulVec]
  have e : MulOpposite.op (D.row i ⬝ᵥ k) • D.row i = (D.row i ⬝ᵥ k) • D.row i := by
    funext j
    simp [mul_comm]
  rw [e,dotProduct_smul,smul_eq_mul,dotProduct_comm k,pow_two]

def entropySignal (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, gain (D.valid i).1 (t * (D.row i ⬝ᵥ k)) / t^2

/-- Change in the mean excitation energy with level gap ħω,
per squared probe strength. The rotation is externally driven. -/
def energySignal (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    ((after (D.base i) (t * (D.row i ⬝ᵥ k)) - excited (D.base i)) / t^2)

theorem entropy_limit (k : Fin d → ℝ) :
    Tendsto (D.entropySignal k) (𝓝[≠] 0) (𝓝 (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k))) := by
  rw [quadratic]
  unfold entropySignal
  apply tendsto_finsetSum
  intro i _
  rw [entropyWeight,mul_right_comm]
  exact weak_gain (D.valid i).1 _

theorem energy_limit (k : Fin d → ℝ) :
    Tendsto (D.energySignal k) (𝓝[≠] 0) (𝓝 (k ⬝ᵥ (D.form D.energyWeight *ᵥ k))) := by
  rw [quadratic]
  unfold energySignal
  apply tendsto_finsetSum
  intro i _
  rw [energyWeight,mul_assoc (D.ħ * D.ω i)]
  exact (response _ _).const_mul _

theorem first_law (k : Fin d → ℝ) :
    k ⬝ᵥ (D.form D.energyWeight *ᵥ k) =
      D.temperature * (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k)) := by
  rw [quadratic,quadratic,Finset.mul_sum]
  simp only [thermal,mul_assoc]

theorem positive_weight (i : Fin n) : 0 < D.entropyWeight i := by
  obtain ⟨p,h⟩ := D.valid i
  apply mul_pos _ (neg_pos.mpr (Real.log_neg p h))
  unfold contrast excited
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

theorem visible (k : Fin d → ℝ) (i : Fin n) (hit : D.row i ⬝ᵥ k ≠ 0) :
    0 < k ⬝ᵥ (D.form D.entropyWeight *ᵥ k) := by
  rw [quadratic]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (D.positive_weight j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (D.positive_weight i) (sq_pos_of_ne_zero hit)⟩

/-- A local response model. The two forms are interpreted as flux
and entropy per unit squared drive. The conversions to stress and
curvature use the supplied pencil weight and entropy density.
No metric or spacetime evolution is constructed here. -/
def localModel {η c : ℝ} (he : 0 < η) (hc : 0 < c) : HorizonThermo d where
  T := (D.κ * c)⁻¹ • D.form D.energyWeight
  R := (η * c)⁻¹ • D.form D.entropyWeight
  T_symm := (D.symmetric _).smul _
  R_symm := (D.symmetric _).smul _
  η := η
  η_pos := he
  ħ := D.ħ
  ħ_pos := D.hp
  κ := D.κ
  κ_pos := D.kp
  c := c
  c_pos := hc
  deltaQ k := k ⬝ᵥ (D.form D.energyWeight *ᵥ k)
  deltaA k := (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k)) / η
  TU := D.temperature
  unruh_temp := rfl
  heat_flux k _ := by
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀
      (mul_pos D.kp hc).ne']
  raychaudhuri_area k _ := by
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    field_simp
  clausius k _ := by
    rw [first_law]
    field_simp

theorem shared_limit {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 0 < m)
    (L : Law T) (law : Represents m L) (k : Fin d → ℝ) :
    Tendsto (fun t : ℝ => ∑ i,
      let H := trial (D.valid i).1 (t * (D.row i ⬝ᵥ k))
      (vonNeumannEntropy (Shared.state hm L law H 1) -
        vonNeumannEntropy (Shared.state hm L law H 0)) / t^2)
      (𝓝[≠] 0) (𝓝 (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k))) := by
  simp only [Shared.state_eq]
  exact D.entropy_limit k

theorem pointwise {η c : ℝ} (he : 0 < η) (hc : 0 < c) (hd : 3 ≤ d) :
    let H := D.localModel he hc
    ∃! f : ℝ, couplingConstant D.ħ η • H.T = H.R + f • minkowskiMatrix d :=
  jacobson_pointwise hd (D.localModel he hc)

/-- Negative flux cannot be represented by this choice of thermal
inputs and linear drives, even if the coupling directions are free. -/
theorem flux_nonneg (k : Fin d → ℝ) {y : ℝ}
    (lim : Tendsto (D.energySignal k) (𝓝[≠] 0) (𝓝 y)) : 0 ≤ y := by
  rw [tendsto_nhds_unique lim (D.energy_limit k),first_law,quadratic]
  exact mul_nonneg (div_pos (mul_pos D.hp D.kp) (by positivity)).le
    (Finset.sum_nonneg fun i _ => mul_nonneg (D.positive_weight i).le (sq_nonneg _))

/-- On a separately supplied spacetime field, identify only temperature
and the limiting excitation energy with the horizon temperature and flux.
The remaining entropy-to-area test is equivalent to the field equation. -/
theorem field_test {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n)
    (temp : ∀ x, (modes x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto ((modes x).energySignal k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto ((modes x).entropySignal k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  rw [← clausius_iff_einstein hd F]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => ?_
  have e := tendsto_nhds_unique (flux x k hk) ((modes x).energy_limit k)
  rw [e,first_law,← temp,mul_assoc]
  have pos : 0 < (modes x).temperature :=
    div_pos (mul_pos (modes x).hp (modes x).kp) (by positivity)
  rw [mul_right_inj' pos.ne']
  exact ⟨fun h => tendsto_nhds_unique ((modes x).entropy_limit k) h,
    fun h => h ▸ (modes x).entropy_limit k⟩

#print axioms valid
#print axioms thermal
#print axioms symmetric
#print axioms quadratic
#print axioms entropy_limit
#print axioms energy_limit
#print axioms first_law
#print axioms positive_weight
#print axioms visible
#print axioms shared_limit
#print axioms pointwise
#print axioms flux_nonneg
#print axioms field_test

end ArrayData

end Response

namespace Conformal

open Geometry Geometry.ConformalTime Response Matrix

variable {n : ℕ} (D : ArrayData 4 n)

/-- In this chart the fixed linear drives sense only the time component. -/
def Temporal : Prop := ∀ i (k : Vec 4), D.row i ⬝ᵥ k = D.row i 0 * k 0

def strength := ∑ i, D.entropyWeight i * (D.row i 0)^2

theorem nonnegative : 0 ≤ strength D :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.positive_weight i).le (sq_nonneg _)

theorem positive (i : Fin n) (h : D.row i 0 ≠ 0) : 0 < strength D :=
  Finset.sum_pos' (fun j _ => mul_nonneg (D.positive_weight j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (D.positive_weight i) (sq_pos_of_ne_zero h)⟩

def probe (f : Profile) (x k : Vec 4) := Real.exp (-f.1 (x 0)) • k

def signal (f : Profile) (x : Vec 4) := Real.exp (-2 * f.1 (x 0)) * strength D

theorem response (h : Temporal D) (f : Profile) (x k : Vec 4) :
    probe f x k ⬝ᵥ (D.form D.entropyWeight *ᵥ probe f x k) = signal D f x * k 0 ^ 2 := by
  rw [D.quadratic,signal,strength,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  simp only [probe,Pi.smul_apply,smul_eq_mul]
  rw [show -2 * f.1 (x 0) = -f.1 (x 0) + -f.1 (x 0) by ring,Real.exp_add]
  ring

def area (c : ℝ) (f : Profile) (x k : Vec 4) :=
  congruenceDeltaA (ConformallyFlat.congruences (lift f) x) c k

theorem focus (c : ℝ) (f : Profile) (x k : Vec 4) (hk : IsNull k) :
    area c f x k = c * (2 * Real.exp (-2 * f.1 (x 0)) *
      (f.d1.1 (x 0)^2 - f.d1.d1.1 (x 0)) * k 0 ^ 2) := by
  rw [area,ConformallyFlat.deltaA_from_congruence _ _ _ _ hk]
  change c * (k ⬝ᵥ (Rhat f x *ᵥ k)) = _
  rw [null_Rhat f x hk]
  norm_num

variable {η c : ℝ}

def Matches (η c : ℝ) (f : Profile) : Prop :=
  ∀ x k : Vec 4, IsNull k →
    Tendsto (D.entropySignal (probe f x k)) (𝓝[≠] 0) (𝓝 (η * area c f x k))

def rate (η c : ℝ) := Real.sqrt (strength D / (2 * η * c))

theorem square (he : 0 < η) (hc : 0 < c) : 2 * η * c * rate D η c ^ 2 = strength D := by
  rw [rate,Real.sq_sqrt (div_nonneg (nonnegative D) (by positivity))]
  field_simp

theorem sufficient (h : Temporal D) (he : 0 < η) (hc : 0 < c) (f : Profile)
    (ode : ∀ t, f.d1.1 t ^ 2 - f.d1.d1.1 t = rate D η c ^ 2) :
    Matches D η c f := by
  intro x k hk
  have a := D.entropy_limit (probe f x k)
  rw [response D h,signal,← square D he hc] at a
  rw [focus c f x k hk,ode]
  convert a using 2
  ring

theorem necessary (h : Temporal D) (he : 0 < η) (hc : 0 < c) (f : Profile)
    (test : Matches D η c f) {k : Vec 4} (hk : IsNull k) (t : ℝ) :
    f.d1.1 t ^ 2 - f.d1.d1.1 t = rate D η c ^ 2 := by
  let x : Vec 4 := fun _ => t
  have e := tendsto_nhds_unique (test x k hk) (D.entropy_limit (probe f x k))
  rw [response D h,signal,← square D he hc,focus c f x k hk] at e
  have ne := null_time_ne_zero hk
  apply mul_left_cancel₀ (show 2 * η * c * Real.exp (-2 * f.1 t) * k 0 ^ 2 ≠ 0 by positivity)
  dsimp only [x] at e
  linear_combination e

def linear (a : ℝ) : Profile := ⟨fun t => a * t,by fun_prop⟩

theorem first (a t : ℝ) : (linear a).d1.1 t = a := by
  exact ((hasDerivAt_id' t).const_mul a).deriv.trans (mul_one _)

theorem second (a t : ℝ) : (linear a).d1.d1.1 t = 0 := by
  change deriv (linear a).d1.1 t = _
  rw [show (linear a).d1.1 = fun _ => a from funext (first a),deriv_const']

theorem branches (h : Temporal D) (he : 0 < η) (hc : 0 < c) :
    Matches D η c (linear (rate D η c)) ∧ Matches D η c (linear (-rate D η c)) := by
  constructor <;> apply sufficient D h he hc <;> intro t <;> simp [first,second]

/-- For nonnegative slope, the bounded ratio (f'−a)/(f'+a)
cannot grow exponentially on the entire future half-line. -/
theorem rigidity (f : Profile) {a : ℝ} (ha : 0 < a)
    (ode : ∀ t, f.d1.1 t ^ 2 - f.d1.d1.1 t = a ^ 2)
    (expands : ∀ t, 0 ≤ f.d1.1 t) (t : ℝ) : f.d1.1 t = a := by
  let r (s : ℝ) := (f.d1.1 s - a) / (f.d1.1 s + a)
  let y (s : ℝ) := r s / Real.exp (2*a*s)
  have pos (s : ℝ) := add_pos_of_nonneg_of_pos (expands s) ha
  have bound (s : ℝ) : |r s| ≤ 1 := by
    rw [abs_le]
    unfold r
    constructor
    · rw [le_div_iff₀ (pos s)]; linarith [expands s]
    · rw [div_le_iff₀ (pos s)]; linarith
  have dy (s : ℝ) : HasDerivAt y 0 s := by
    have d : HasDerivAt f.d1.1 (f.d1.1 s ^ 2 - a ^ 2) s := by
      rw [show f.d1.1 s ^ 2 - a ^ 2 = f.d1.d1.1 s by linarith [ode s]]
      exact (f.d1.differentiable s).hasDerivAt
    have b := ((d.sub_const a).div (d.add_const a) (pos s).ne').div
      ((hasDerivAt_id' s).const_mul (2*a)).exp (Real.exp_pos _).ne'
    convert b using 1
    simp only [Pi.div_apply]
    have ne := (pos s).ne'
    field_simp
    ring
  have same := is_const_of_deriv_eq_zero (fun s => (dy s).differentiableAt)
    (fun s => (dy s).deriv)
  have z : y t = 0 := by
    by_contra hn
    let s := Real.log (2 / |y t|) / (2*a)
    have e : Real.exp (2*a*s) = 2 / |y t| := by
      rw [show 2*a*s = Real.log (2 / |y t|) by unfold s; field_simp, Real.exp_log (by positivity)]
    have b := same t s
    have u : y t * (2 / |y t|) = r s := by
      rw [← e, b]
      exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
    have v := bound s
    rw [← u,abs_mul,abs_of_pos (by positivity : 0 < 2 / |y t|),
      mul_div_cancel₀ _ (abs_ne_zero.mpr hn)] at v
    norm_num at v
  have b := (div_eq_zero_iff.mp z).resolve_right (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right (pos t).ne')

theorem unique_expanding (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    (active : 0 < strength D) {k : Vec 4} (hk : IsNull k) (f : Profile)
    (test : Matches D η c f) (init : f.1 0 = 0) (expands : ∀ t, 0 ≤ f.d1.1 t) :
    f = linear (rate D η c) := by
  let a := rate D η c
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have p := rigidity f ha (necessary D h he hc f test hk) expands
  have z (s : ℝ) : HasDerivAt (fun t => f.1 t - a*t) 0 s := by
    have e : HasDerivAt f.1 a s := (p s) ▸ (f.differentiable s).hasDerivAt
    simpa using! e.sub ((hasDerivAt_id' s).const_mul a)
  apply Subtype.ext
  funext t
  have e := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) t 0
  exact sub_eq_zero.mp (by simpa [init] using! e)

/-- The measured null component fixes density plus pressure. The
isotropic pressure term is invisible on null vectors. -/
def enthalpy (c a t : ℝ) :=
  D.temperature * (Real.exp (-2 * (a * t)) * strength D) / (D.κ * c)

def stress (c a : ℝ) (p : ℝ → ℝ) (x : Vec 4) :=
  p (x 0) • minkowskiMatrix 4 + enthalpy D c a (x 0) • e00 4

theorem flux (h : Temporal D) (hc : 0 < c) (a : ℝ) (p : ℝ → ℝ) (x k : Vec 4)
    (hk : IsNull k) :
    Tendsto (D.energySignal (probe (linear a) x k)) (𝓝[≠] 0)
      (𝓝 ((D.κ * c) * (k ⬝ᵥ (stress D c a p x *ᵥ k)))) := by
  have b := D.energy_limit (probe (linear a) x k)
  rw [D.first_law,response D h,signal] at b
  rw [stress,quad_comb,hk.1,mul_zero,zero_add,enthalpy]
  convert b using 2
  simp only [linear]
  have := D.kp
  field_simp

theorem derivative (c a t : ℝ) :
    HasDerivAt (enthalpy D c a) (-2 * a * enthalpy D c a t) t := by
  have e := ((((hasDerivAt_id' t).const_mul a).const_mul (-2)).exp.mul_const
    (strength D)).const_mul D.temperature
  unfold enthalpy
  convert e.div_const (D.κ * c) using 1
  ring

/-- Homogeneous fluid continuity in conformal time,
ρ' = -3 a (ρ + p), with ρ = enthalpy - p. -/
def Conserved (c a : ℝ) (p : ℝ → ℝ) :=
  ∀ t, HasDerivAt (fun s => enthalpy D c a s - p s)
    (-3 * a * enthalpy D c a t) t

theorem pressure (c a : ℝ) (p : ℝ → ℝ) :
    Conserved D c a p ↔ ∃ z : ℝ, ∀ t, p t = z - enthalpy D c a t / 2 := by
  constructor
  · intro cons
    let u (t : ℝ) := enthalpy D c a t * (3/2) - (enthalpy D c a t - p t)
    have z (t : ℝ) : HasDerivAt u 0 t := by
      convert ((derivative D c a t).mul_const (3/2)).sub (cons t) using 1
      ring
    refine ⟨u 0,fun t => ?_⟩
    rw [← is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
      (fun s => (z s).deriv) t 0]
    unfold u
    ring
  · rintro ⟨z,e⟩ t
    have d := derivative D c a t
    simp only [e]
    convert d.sub ((d.div_const 2).const_sub z) using 1
    ring

theorem field_at (he : 0 < η) (hc : 0 < c) {a : ℝ} (slope : a^2 = rate D η c ^ 2)
    (p : ℝ → ℝ) (z : ℝ) (e : ∀ t, p t = z - enthalpy D c a t / 2) (x : Vec 4) :
    einsteinL (linear a) (couplingConstant D.ħ η * z) x =
      couplingConstant D.ħ η • stress D c a p x := by
  have link : couplingConstant D.ħ η * enthalpy D c a (x 0) =
      2 * Real.exp (-2 * (a * x 0)) * a ^ 2 := by
    rw [enthalpy,couplingConstant,ArrayData.temperature,← square D he hc,← slope]
    have := D.hp
    have := D.kp
    field_simp
  rw [einsteinL,einstein_eq,first,second,stress,e,smul_add,smul_smul,smul_smul]
  simp only [linear]
  norm_num at link
  congr 2
  · norm_num
    linear_combination link / 2
  · norm_num
    linear_combination -link

theorem field (he : 0 < η) (hc : 0 < c) {a : ℝ} (slope : a^2 = rate D η c ^ 2)
    (p : ℝ → ℝ) (cons : Conserved D c a p) :
    ∃ Λ : ℝ, ∀ x : Vec 4, einsteinL (linear a) Λ x =
      couplingConstant D.ħ η • stress D c a p x := by
  obtain ⟨z,e⟩ := (pressure D c a p).mp cons
  exact ⟨_,field_at D he hc slope p z e⟩

theorem negative_pressure (hc : 0 < c) (active : 0 < strength D) (a t : ℝ) :
    0 - enthalpy D c a t / 2 < 0 := by
  have hp := D.hp
  have kp := D.kp
  unfold enthalpy ArrayData.temperature
  exact sub_neg.mpr (by positivity)

/-- Both time orientations give the same response rule. This uses
the zero integration constant in the homogeneous continuity equation. -/
theorem realization (h : Temporal D) (he : 0 < η) (hc : 0 < c)
    {a : ℝ} (slope : a^2 = rate D η c ^ 2) :
    let p : ℝ → ℝ := fun t => 0 - enthalpy D c a t / 2
    Matches D η c (linear a) ∧ Conserved D c a p ∧
    (∀ x k : Vec 4, IsNull k →
      Tendsto (D.energySignal (probe (linear a) x k)) (𝓝[≠] 0)
        (𝓝 ((D.κ * c) * (k ⬝ᵥ (stress D c a p x *ᵥ k))))) ∧
    ∀ x : Vec 4, einsteinL (linear a) 0 x =
      couplingConstant D.ħ η • stress D c a p x := by
  intro p
  have cons := (pressure D c a p).mpr ⟨0,fun _ => rfl⟩
  refine ⟨sufficient D h he hc _ (by intro t; rw [first,second,sub_zero,slope]),
    cons,flux D h hc a p,?_⟩
  simpa only [mul_zero] using field_at D he hc slope p 0 (fun _ => rfl)

/-- Concrete one-mode input. Its frequency and temperature parameters
can be chosen independently of any metric profile. -/
def single {ħ κ ω : ℝ} (hp : 0 < ħ) (kp : 0 < κ) (wp : 0 < ω) : ArrayData 4 1 where
  ħ := ħ
  κ := κ
  hp := hp
  kp := kp
  ω _ := ω
  wp _ := wp
  row _ i := if i = 0 then 1 else 0

theorem single_active {ħ κ ω : ℝ} (hp : 0 < ħ) (kp : 0 < κ) (wp : 0 < ω) :
    Temporal (single hp kp wp) ∧ 0 < strength (single hp kp wp) := by
  constructor
  · intro i k
    simp [single,dotProduct]
  · exact positive _ 0 (by simp [single])

theorem curved {ħ κ ω : ℝ} (hp : 0 < ħ) (kp : 0 < κ) (wp : 0 < ω)
    (he : 0 < η) (hc : 0 < c) (x k : Vec 4) (hk : IsNull k) :
    0 < area c (linear (rate (single hp kp wp) η c)) x k := by
  have act := (single_active hp kp wp).2
  have t := null_time_ne_zero hk
  rw [focus _ _ _ _ hk,first,second,sub_zero,rate,Real.sq_sqrt (by positivity)]
  positivity

#print axioms nonnegative
#print axioms positive
#print axioms response
#print axioms focus
#print axioms square
#print axioms sufficient
#print axioms necessary
#print axioms first
#print axioms second
#print axioms branches
#print axioms rigidity
#print axioms unique_expanding
#print axioms flux
#print axioms derivative
#print axioms pressure
#print axioms field_at
#print axioms field
#print axioms negative_pressure
#print axioms realization
#print axioms single_active
#print axioms curved

end Conformal

end
end Unification.RegistrationCore.ThermalDigits
