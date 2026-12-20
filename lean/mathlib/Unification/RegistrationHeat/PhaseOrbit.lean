import Unification.RegistrationHeat.QuantumStretch

/-!
# A finite phase orbit behind a quantum cut

One tick multiplies each mode by a unit complex phase. A readout
uniformly averaging a full common period keeps exactly the pairs with
equal phases. More generally, an additive readout invariant under one
tick and faithful on stationary matrices gives this same cut without
requiring a period. Individual ticks remain unitary. Frequencies are
model inputs. The record process and the geometric identification are
inherited from QuantumStretch.
-/

namespace Unification.RegistrationCore.PhaseOrbit

open HorizonPencil MeasurementAsErasure Matrix Landauer
open scoped ComplexConjugate

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

def turn (w : ι → ℂ) (t : ℕ) := diagonal fun i => w i ^ t

theorem reversible (w : ι → ℂ) (unit : ∀ i, ‖w i‖ = 1) (t : ℕ) :
    (turn w t)ᴴ * turn w t = 1 := by
  ext i j
  rw [turn,mul_diagonal,conjTranspose_apply]
  by_cases h : i = j
  · subst j
    simp [← mul_pow,Complex.conj_mul',unit]
  · simp [h,Ne.symm h]

/-- The observer has no preferred origin if advancing all modes by
one tick before observation has no effect on the reading. -/
def OriginBlind {Y : Type*} (w : ι → ℂ) (read : Matrix ι ι ℂ → Y) :=
  ∀ ρ, read (unitaryConj (turn w 1) ρ) = read ρ

/-- Faithfulness on the stationary part is independent of origin
blindness. For instance, a constant reading is origin blind. -/
def FaithfulOnFixed (w : ι → ℂ) (read : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
  ∀ ρ, unitaryConj (turn w 1) ρ = ρ → read ρ = ρ

theorem tick_entry (w : ι → ℂ) (ρ : Matrix ι ι ℂ) (i j : ι) :
    unitaryConj (turn w 1) ρ i j = (w i * conj (w j)) * ρ i j := by
  rw [unitaryConj,turn,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  simp [mul_assoc,mul_comm,mul_left_comm]

variable (w : ι → ℂ) (unit : ∀ i, ‖w i‖ = 1)
  (blk : ι → β) (classes : ∀ i j, w i = w j ↔ blk i = blk j)

omit [Fintype ι] [DecidableEq ι] in
include unit in
theorem resonance (i j : ι) : w i * conj (w j) = 1 ↔ w i = w j := by
  have one : w j * conj (w j) = 1 := by simp [Complex.mul_conj',unit]
  exact ⟨fun h => mul_right_cancel₀ (right_ne_zero_of_mul_eq_one one) (h.trans one.symm),
    fun h => by rw [h,one]⟩

include unit classes in
theorem pinch_fixed (ρ : Matrix ι ι ℂ) :
    unitaryConj (turn w 1) (pinch blk ρ) = pinch blk ρ ∧
    pinch blk (unitaryConj (turn w 1) ρ) = pinch blk ρ := by
  constructor <;> ext i j <;> simp only [tick_entry,pinch_apply]
  all_goals
    split
    · next eq => rw [(resonance w unit i j).mpr ((classes i j).mpr eq),one_mul]
    · simp

/- Each discarded component is a difference of two successive
snapshots. The auxiliary matrix is unrestricted, so additivity is
required on the full matrix space. -/
include unit classes in
theorem tick_difference (ρ : Matrix ι ι ℂ) :
    ∃ A, ρ - pinch blk ρ = unitaryConj (turn w 1) A - A := by
  refine ⟨Matrix.of fun i j => ρ i j / (w i * conj (w j) - 1),?_⟩
  ext i j
  rw [Matrix.sub_apply,Matrix.sub_apply,tick_entry,of_apply,pinch_apply,← sub_one_mul]
  split
  · next eq =>
      rw [(resonance w unit i j).mpr ((classes i j).mpr eq),sub_self,sub_self,zero_mul]
  · next ne =>
      have nz := sub_ne_zero.mpr (mt ((resonance w unit i j).trans (classes i j)).mp ne)
      rw [sub_zero,mul_div_cancel₀ _ nz]

include unit classes in
theorem blind_iff {Y : Type*} [AddCommGroup Y] (read : Matrix ι ι ℂ →+ Y) :
    OriginBlind w read ↔ ∀ ρ, read ρ = read (pinch blk ρ) := by
  constructor
  · intro blind ρ
    obtain ⟨A,h⟩ := tick_difference w unit blk classes ρ
    have eq := congrArg read h
    rw [map_sub,map_sub,blind A,sub_self] at eq
    exact sub_eq_zero.mp eq
  · intro factors ρ
    rw [factors (unitaryConj _ _),(pinch_fixed w unit blk classes ρ).2,← factors]

include unit classes in
theorem unique_readout (read : Matrix ι ι ℂ →+ Matrix ι ι ℂ) :
    OriginBlind w read ∧ FaithfulOnFixed w read ↔ ∀ ρ, read ρ = pinch blk ρ := by
  constructor
  · rintro ⟨blind,fixed⟩ ρ
    exact ((blind_iff w unit blk classes read).mp blind ρ).trans
      (fixed _ (pinch_fixed w unit blk classes ρ).1)
  · intro h
    constructor
    · intro ρ
      rw [h,h,(pinch_fixed w unit blk classes ρ).2]
    · intro ρ fixed
      rw [h]
      ext i j
      rw [pinch_apply]
      split
      · rfl
      · next ne =>
          have eq := congrArg (fun A => A i j) fixed
          change unitaryConj _ _ i j = ρ i j at eq
          rw [tick_entry] at eq
          have nz := sub_ne_zero.mpr (mt ((resonance w unit i j).trans (classes i j)).mp ne)
          exact ((mul_eq_zero.mp (show (w i * conj (w j) - 1) * ρ i j = 0 by
            rw [sub_one_mul,eq,sub_self])).resolve_left nz).symm

#print axioms tick_entry
#print axioms resonance
#print axioms pinch_fixed
#print axioms tick_difference
#print axioms blind_iff
#print axioms unique_readout

/-- Choose a name for each equal-phase sector from its member modes.
The representative is arbitrary. Equality of sectors is intrinsic. -/
def sector (w : ι → ℂ) (i : ι) : ι :=
  Classical.choose (show ∃ j, w j = w i from ⟨i,rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem sector_eq (i j : ι) : w i = w j ↔ sector w i = sector w j := by
  have rep (i : ι) : w (sector w i) = w i :=
    Classical.choose_spec (show ∃ j, w j = w i from ⟨i,rfl⟩)
  constructor
  · intro eq
    unfold sector
    congr 1
    funext a
    rw [eq]
  · intro eq
    exact (rep i).symm.trans ((congrArg w eq).trans (rep j))

/- If the readout is described as a quantum cut, its partition is
forced up to renaming by the dynamics. -/
include unit in
theorem partition_iff (read : Matrix ι ι ℂ →+ Matrix ι ι ℂ)
    (blind : OriginBlind w read) (fixed : FaithfulOnFixed w read) :
    (∀ ρ, read ρ = pinch blk ρ) ↔ ∀ i j, w i = w j ↔ blk i = blk j := by
  constructor
  · intro agrees i j
    have forced := (unique_readout w unit _ (sector_eq w) read).mp ⟨blind,fixed⟩
    let A : Matrix ι ι ℂ := Matrix.of fun _ _ => 1
    have eq := congrArg (fun B : Matrix ι ι ℂ => B i j)
      ((forced A).symm.trans (agrees A))
    simp only [pinch_apply,A,of_apply] at eq
    rw [sector_eq w i j]
    split at eq <;> split at eq <;> simp_all
  · intro cls
    exact (unique_readout w unit blk cls read).mp ⟨blind,fixed⟩

#print axioms sector_eq
#print axioms partition_iff

/-- A coherent probe with nonzero entries against one reference mode
identifies the relative phases. A global unit factor is invisible. -/
theorem probe_iff (v : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (ρ : Matrix ι ι ℂ) (r : ι) (active : ∀ i, ρ i r ≠ 0) :
    (∀ i, unitaryConj (turn w 1) ρ i r = unitaryConj (turn v 1) ρ i r) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, v i = c * w i := by
  constructor
  · intro eq
    refine ⟨v r * conj (w r),by simp [hw,hv],?_⟩
    intro i
    have same := eq i
    rw [tick_entry,tick_entry] at same
    have ratio := mul_right_cancel₀ (active i) same
    calc
      v i = v i * (conj (v r) * v r) := by simp [Complex.conj_mul',hv]
      _ = (w i * conj (w r)) * v r := by rw [← mul_assoc,ratio]
      _ = _ := by ring
  · rintro ⟨c,hc,eq⟩ i
    rw [tick_entry,tick_entry,eq i,eq r,map_mul]
    have one : c * conj c = 1 := by simp [Complex.mul_conj',hc]
    calc
      _ = c * conj c * (w i * conj (w r) * ρ i r) := by rw [one,one_mul]
      _ = _ := by ring

/-- Two rotations have identical cuts for every matrix but a different
coherent response. Their relative phases are a half and quarter turn. -/
theorem cut_ambiguity :
    ∃ w v : Bool → ℂ, (∀ i, ‖w i‖ = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ ρ, pinch (sector w) ρ = pinch (sector v) ρ) ∧
      ∃ ρ, unitaryConj (turn w 1) ρ ≠ unitaryConj (turn v 1) ρ := by
  let a := fun b : Bool => if b then (-1 : ℂ) else 1
  let b := fun t : Bool => if t then Complex.I else 1
  have ne : Complex.I ≠ 1 := by intro h; simpa using congrArg Complex.im h
  have cls (i j) : a i = a j ↔ b i = b j := by
    cases i <;> cases j <;> norm_num [a,b,ne,Ne.symm ne]
  refine ⟨a,b,by intro i; cases i <;> simp [a],by intro i; cases i <;> simp [b],?_,?_⟩
  · intro ρ
    ext i j
    simp only [pinch_apply,← sector_eq,cls]
  · refine ⟨Matrix.of fun _ _ => (1 : ℂ) / 2,?_⟩
    intro eq
    have entry := congrArg (fun A : Matrix Bool Bool ℂ => A true false) eq
    simp only [tick_entry,of_apply,a,b] at entry
    norm_num at entry
    exact absurd (congrArg Complex.im entry) (by norm_num)

#print axioms probe_iff
#print axioms cut_ambiguity

def average (w : ι → ℂ) (d : ℕ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (d : ℂ)⁻¹ • ∑ t ∈ Finset.range d, unitaryConj (turn w t) ρ

theorem average_entry (w : ι → ℂ) (d : ℕ) (ρ : Matrix ι ι ℂ) (i j : ι) :
    average w d ρ i j =
      (d : ℂ)⁻¹ * ((∑ t ∈ Finset.range d, (w i * conj (w j)) ^ t) * ρ i j) := by
  rw [average,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [unitaryConj,turn,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  simp [mul_pow,mul_assoc,mul_comm]

theorem average_eq (w : ι → ℂ) {d : ℕ} (hd : d ≠ 0)
    (unit : ∀ i, ‖w i‖ = 1) (period : ∀ i, w i ^ d = 1)
    (blk : ι → β) (classes : ∀ i j, w i = w j ↔ blk i = blk j) (ρ : Matrix ι ι ℂ) :
    average w d ρ = pinch blk ρ := by
  ext i j
  simp only [average_entry,pinch_apply,← classes]
  have one : w j * conj (w j) = 1 := by simp [Complex.mul_conj',unit]
  split
  · next eq =>
      rw [eq,one]
      have nz : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      simp [nz]
  · next ne =>
      let a := w i * conj (w j)
      have neq : a ≠ 1 := by
        intro h
        have nz : conj (w j) ≠ 0 := right_ne_zero_of_mul_eq_one one
        exact ne (mul_right_cancel₀ nz (h.trans one.symm))
      have pow : a ^ d = 1 := by simp [a,mul_pow,← map_pow,period]
      have zero := geom_sum_mul a d
      rw [pow,sub_self] at zero
      rw [(mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr neq),zero_mul,mul_zero]

#print axioms reversible
#print axioms average_entry
#print axioms average_eq

/-- Assign distinct phase increments to the finite alternatives.
An extra unused frequency keeps the period positive for every type. -/
def frequency (b : β) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((Fintype.card β + 1 : ℕ) : ℂ)) ^
    (Fintype.equivFin β b).val

omit [DecidableEq β] in
theorem frequency_unit (b : β) : ‖frequency b‖ = 1 := by
  rw [frequency,norm_pow,(Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)).norm'_eq_one
    (Nat.succ_ne_zero _),one_pow]

omit [DecidableEq β] in
theorem frequency_period (b : β) : frequency b ^ (Fintype.card β + 1) = 1 := by
  rw [frequency,← pow_mul,Nat.mul_comm,pow_mul,
    (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)).pow_eq_one,one_pow]

omit [DecidableEq β] in
theorem frequency_injective : Function.Injective (frequency (β := β)) := by
  intro b c eq
  apply (Fintype.equivFin β).injective
  apply Fin.ext
  exact (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero (Fintype.card β))).pow_inj
    (Nat.lt_succ_of_lt (Fin.isLt _)) (Nat.lt_succ_of_lt (Fin.isLt _)) eq

/-- Raw matrix evolution specified entirely by coherent mixing and
finite phase averages. -/
def evolve (ρ : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (w : ℕ → ι → ℂ) (d : ℕ) :
    ℕ → Matrix ι ι ℂ
  | 0 => ρ
  | k+1 => average (w k) d (unitaryConj (U k) (evolve ρ U w d k))

theorem evolve_eq (H : QuantumHistory ι β) (w : ℕ → ι → ℂ) {d : ℕ} (hd : d ≠ 0)
    (unit : ∀ k i, ‖w k i‖ = 1) (period : ∀ k i, w k i ^ d = 1)
    (classes : ∀ k i j, w k i = w k j ↔ H.blk k i = H.blk k j) (n : ℕ) :
    evolve H.ρ₀.mat H.U w d n = (H.state n).mat := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve,ih,average_eq _ hd (unit k) (period k) _ (classes k)]
    rfl

/-- Arbitrary time-dependent mode phases determine their own cut.
The choice of basis and the unitary mixing are still given. -/
def history (ρ : DensityMatrix ι) (U : ℕ → Matrix ι ι ℂ)
    (mix : ∀ k, (U k)ᴴ * U k = 1) (phases : ℕ → ι → ℂ) : QuantumHistory ι ι where
  ρ₀ := ρ
  U := U
  unitary := mix
  blk k := sector (phases k)

def observe (ρ : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (read : ℕ → Matrix ι ι ℂ →+ Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => ρ
  | k+1 => read k (unitaryConj (U k) (observe ρ U read k))

theorem observe_eq (ρ : DensityMatrix ι) (U : ℕ → Matrix ι ι ℂ)
    (mix : ∀ k, (U k)ᴴ * U k = 1) (phases : ℕ → ι → ℂ)
    (norm : ∀ k i, ‖phases k i‖ = 1)
    (read : ℕ → Matrix ι ι ℂ →+ Matrix ι ι ℂ)
    (blind : ∀ k, OriginBlind (phases k) (read k))
    (fixed : ∀ k, FaithfulOnFixed (phases k) (read k)) (n : ℕ) :
    observe ρ.mat U read n = ((history ρ U mix phases).state n).mat := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [observe,ih,(unique_readout _ (norm k) _ (sector_eq _) _).mp ⟨blind k,fixed k⟩]
    rfl

#print axioms observe_eq

def orbit (H : QuantumHistory ι β) (n : ℕ) :=
  evolve H.ρ₀.mat H.U (fun k i => frequency (H.blk k i)) (Fintype.card β + 1) n

theorem orbit_eq (H : QuantumHistory ι β) (n : ℕ) :
    orbit H n = (H.state n).mat :=
  evolve_eq H _ (Nat.succ_ne_zero _) (fun _ _ => frequency_unit _)
    (fun _ _ => frequency_period _) (fun _ _ _ => frequency_injective.eq_iff) n

#print axioms frequency_unit
#print axioms frequency_period
#print axioms frequency_injective
#print axioms evolve_eq
#print axioms orbit_eq

def density (H : QuantumHistory ι β) (n : ℕ) : DensityMatrix ι where
  mat := orbit H n
  posSemidef := by rw [orbit_eq]; exact (H.state n).posSemidef
  trace_eq_one := by rw [orbit_eq]; exact (H.state n).trace_eq_one

theorem density_eq (H : QuantumHistory ι β) (n : ℕ) : density H n = H.state n := by
  unfold density
  simp only [orbit_eq]

#print axioms density_eq

open Jacobson

variable {d : ℕ} {G : HorizonGeometry d} {A : Type*} {L : LostRegistrars G A}
  {C : CrossSection G} {cut : HorizonCut L C} (Q : QuantumHorizonStretch cut)

def produced (k : Fin d → ℝ) :=
  vonNeumannEntropy (density (Q.quantum k).hist (cut.pencil k).q) -
    vonNeumannEntropy (density (Q.quantum k).hist (cut.pencil k).p)

def accounted (c : HorizonCut L C) (k : Fin d → ℝ) :=
  let P := c.pencil k
  c.heat k / P.bath.kT +
    (shannonEntropy (P.hist.record P.q) - shannonEntropy (P.hist.record P.p))

/-- The gap between heat accounting and orbit entropy bounds the
uncertainty in the number of registered bits, in natural units. -/
theorem squeeze {k : Fin d → ℝ} (hk : IsNull k) :
    produced Q k ≤ Real.log 2 * L.bits k ∧ Real.log 2 * L.bits k ≤ accounted cut k := by
  constructor
  · simp only [produced,density_eq]
    exact Q.entropy_le_bits hk
  · let P := cut.pencil k
    have h := P.hist.toCorrRecordHistory.heat_ge P.hpq
    rw [cut.labels_are_lost k hk] at h
    exact sub_le_iff_le_add.mp ((le_div_iff₀' P.bath.kT_pos).mpr h)

theorem tight_bits {k : Fin d → ℝ} (hk : IsNull k)
    (tight : accounted cut k = produced Q k) :
    produced Q k = Real.log 2 * L.bits k :=
  le_antisymm (squeeze Q hk).1 ((squeeze Q hk).2.trans_eq tight)

/-- If quantum Clausius is tight on every null pencil, the area test
uses only the orbit entropy. The field geometry, quantum realisation
and reversible emitters are still hypotheses. -/
theorem einstein_iff_orbit {X : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField X d)
    (loss : ∀ x, LostRegistrars (F.horizon x) A) (cross : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (pos : 0 < σ) (common : ∀ x, (cross x).σ = σ)
    (rev : ∀ x, (loss x).Reversible) (c : ∀ x, HorizonCut (loss x) (cross x))
    (q : ∀ x, QuantumHorizonStretch (c x))
    (tight : ∀ x k, IsNull k → accounted (c x) k = produced (q x) k) :
    (∃ Λ : ℝ, ∀ x : X,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → produced (q x) k = σ * Real.log 2 * (F.horizon x).deltaA k := by
  rw [← balance_iff_einstein hd F loss cross pos common rev]
  refine forall_congr' fun x => ?_
  rw [balance_iff_area_law,common]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [tight_bits (q x) hk (tight x k hk)]

#print axioms squeeze
#print axioms tight_bits
#print axioms einstein_iff_orbit

/-- In the existing append example the growing memory holds the
entire positive entropy increase. Exported heat is zero. -/
theorem witness [NeZero d] (W : WitnessData) {k : Fin d → ℝ} (hk : IsNull k) :
    W.cut.heat k = 0 ∧ accounted W.cut k = produced W.quantumStretch k ∧
    produced W.quantumStretch k = Real.log 2 * (W.σ * (W.horizon d).deltaA k) ∧
    0 < produced W.quantumStretch k := by
  let b := (0 : Fin (entN (W.h₁_nonneg (d := d) k) + 1))
  let G := appendHistory W.bath W.μ₀ (W.ν k) b
  have zero : W.cut.heat k = 0 := by
    change G.heat 0 1 = 0
    simp only [CorrRecordHistory.heat,Nat.Ico_zero_eq_range,Finset.range_one,
      Finset.sum_singleton,G,appendHistory,tightProcess,appendJoint,fstDist_prod,
      shannonEntropy_prod,shannonEntropy_pointMass,add_zero,sub_self,mul_zero]
  have eq : produced W.quantumStretch k = W.quantumStretch.entropyProduced k := by
    simp only [produced,density_eq,QuantumHorizonStretch.entropyProduced]
  rw [eq]
  refine ⟨zero,?_,(W.quantumStretch_entropy hk).2⟩
  rw [(W.quantumStretch_entropy hk).2.1,← W.ν_entropy k]
  simp only [accounted,zero,zero_div,zero_add]
  change shannonEntropy (G.record (0+1)) - shannonEntropy (G.record 0) = _
  rw [show G = appendHistory W.bath W.μ₀ (W.ν k) b from rfl,appendHistory_record_succ,
    appendHistory_record_zero,shannonEntropy_prod,shannonEntropy_prod,shannonEntropy_pointMass]
  ring

#print axioms witness

end
end Unification.RegistrationCore.PhaseOrbit
