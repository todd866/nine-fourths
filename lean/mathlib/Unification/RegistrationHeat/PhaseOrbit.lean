import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Unification.RegistrationHeat.CutStationarity
import Unification.RegistrationHeat.QuantumStretch
import Unification.Geometry.ConformalTime
import Unification.RegistrationHeat.HorizonForced
import Mathlib.Analysis.Real.Cardinality
import Unification.StationaryWholeClock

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

namespace MissedTick

open Filter Topology

/-- A fresh binary control advances all modes together with probability p.
Only the ensemble mean is retained. -/
def step (p : ℝ) (w : ι → ℂ) (M : Matrix ι ι ℂ) :=
  (1 - (p : ℂ)) • M + (p : ℂ) • unitaryConj (turn w 1) M

def factor (p : ℝ) (z : ℂ) := 1 - (p : ℂ) + (p : ℂ) * z

theorem entry (p : ℝ) (w : ι → ℂ) (M : Matrix ι ι ℂ) (i j : ι) (n : ℕ) :
    (step p w)^[n] M i j = factor p (w i * conj (w j)) ^ n * M i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,tick_entry,ih,pow_succ]
    unfold factor
    ring

def weight (p : ℝ) (b : Bool) := if b then p else 1 - p

def tape (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : ProbDist (Fin n → Bool) where
  prob x := ∏ t, weight p (x t)
  nonneg x := Finset.prod_nonneg fun t _ => by
    unfold weight
    split
    · exact hp
    · exact sub_nonneg.mpr hq
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => weight p b)]
    simp [weight]

def ticks {n : ℕ} (x : Fin n → Bool) := ∑ t, (x t).toNat

/-- Each complete tape selects one reversible turn. Forgetting the tape
gives exactly the iterated channel, even at finite depth. -/
theorem paths {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (w : ι → ℂ) (M : Matrix ι ι ℂ) (n : ℕ) :
    (step p w)^[n] M = ∑ x : Fin n → Bool,
      ((tape n hp hq).prob x : ℂ) • unitaryConj (turn w (ticks x)) M := by
  ext i j
  let z := w i * conj (w j)
  have f : factor p z ^ n = ∑ x : Fin n → Bool,
      ((tape n hp hq).prob x : ℂ) * z ^ ticks x := by
    have e := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      (weight p b : ℂ) * z ^ b.toNat)
    simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at e
    simpa [tape,ticks,Fintype.sum_bool,weight,factor,add_comm] using e
  rw [entry,Matrix.sum_apply,show w i * conj (w j) = z from rfl,f,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,unitaryConj,turn,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul]
  simp [z,mul_pow,mul_assoc,mul_comm,mul_left_comm]

#print axioms paths

theorem gap (p : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖factor p z‖ ^ 2 = 1 - p * (1 - p) * ‖z - 1‖ ^ 2 := by
  have a : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  simp [factor,Complex.sq_norm,Complex.normSq_apply]
  linear_combination p * a

theorem decay {p : ℝ} (hp : 0 < p) (hq : p < 1) (z : ℂ) (hz : ‖z‖ = 1)
    (ne : z ≠ 1) : ‖factor p z‖ < 1 := by
  have h := mul_pos (mul_pos hp (sub_pos.mpr hq)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr ne)))
  nlinarith [gap p z hz]

omit [Fintype ι] in
theorem multiplier {p : ℝ} (hp : 0 < p) (hq : p < 1) (w : ι → ℂ)
    (unit : ∀ i, ‖w i‖ = 1) (i j : ι) :
    Tendsto (fun n : ℕ => factor p (w i * conj (w j)) ^ n) atTop
      (𝓝 (if sector w i = sector w j then (1 : ℂ) else 0)) := by
  have e := (resonance w unit i j).trans (sector_eq w i j)
  split
  · next h => simp [e.mpr h,factor]
  · next h =>
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (decay hp hq _ (by simp [unit]) (mt e.mp h))

def run (ρ : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (w : ℕ → ι → ℂ)
    (p : ℕ → ℝ) (n : ℕ) : ℕ → Matrix ι ι ℂ
  | 0 => ρ
  | k+1 => (step (p k) (w k))^[n] (unitaryConj (U k) (run ρ U w p n k))

/-- Each observation has its own bias and spectrum. The limit is taken
at fixed history depth with n independent trials per observation. -/
theorem history_limit (ρ : DensityMatrix ι) (U : ℕ → Matrix ι ι ℂ)
    (mix : ∀ k, (U k)ᴴ * U k = 1) (w : ℕ → ι → ℂ) (unit : ∀ k i, ‖w k i‖ = 1)
    (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (hq : ∀ k, p k < 1) (k : ℕ) (i j : ι) :
    Tendsto (fun n => run ρ.mat U w p n k i j) atTop
      (𝓝 (((history ρ U mix w).state k).mat i j)) := by
  induction k generalizing i j with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have h : Tendsto (fun n => unitaryConj (U k) (run ρ.mat U w p n k) i j) atTop
        (𝓝 (unitaryConj (U k) ((history ρ U mix w).state k).mat i j)) := by
      simp only [unitaryConj,Matrix.mul_apply]
      apply tendsto_finsetSum
      intro a _
      apply Tendsto.mul_const
      apply tendsto_finsetSum
      intro b _
      exact (ih b a).const_mul _
    simp only [run,entry]
    change Tendsto _ _ (𝓝 (pinch (sector (w k))
      (unitaryConj (U k) ((history ρ U mix w).state k).mat) i j))
    simpa only [pinch_apply,ite_mul,one_mul,zero_mul] using
      (multiplier (hp k) (hq k) (w k) (unit k) i j).mul h

/-- Applies to a supplied quantum stretch whenever its sector labels
agree with the equality classes of the actual phase increments. -/
theorem compatible (H : QuantumHistory ι β) (w : ℕ → ι → ℂ)
    (unit : ∀ k i, ‖w k i‖ = 1)
    (classes : ∀ k i j, w k i = w k j ↔ H.blk k i = H.blk k j)
    (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (hq : ∀ k, p k < 1) (k : ℕ) (i j : ι) :
    Tendsto (fun n => run H.ρ₀.mat H.U w p n k i j) atTop
      (𝓝 ((H.state k).mat i j)) := by
  have eq (a : ℕ) : ((history H.ρ₀ H.U H.unitary w).state a).mat = (H.state a).mat := by
    induction a with
    | zero => rfl
    | succ a ih =>
      change pinch (sector (w a)) (unitaryConj (H.U a)
        ((history H.ρ₀ H.U H.unitary w).state a).mat) =
        pinch (H.blk a) (unitaryConj (H.U a) (H.state a).mat)
      rw [ih]
      ext b c
      simp only [pinch_apply,← sector_eq,classes]
  rw [← eq]
  exact history_limit H.ρ₀ H.U H.unitary w unit p hp hq k i j

/-- Reusing one fair control for all trials can retain a coherence
that fresh fair controls remove. The phase difference is half a turn. -/
theorem reused (n : ℕ) :
    let w : Bool → ℂ := fun b => if b then -1 else 1
    let M : Matrix Bool Bool ℂ := Matrix.of fun _ _ => 1 / 2
    (step (1/2) w)^[2*n+2] M true false = 0 ∧
    step (1/2) (fun b => w b ^ (2*n+2)) M true false = 1/2 := by
  intro w M
  constructor
  · rw [entry]
    norm_num [factor,w,pow_add]
  · rw [step,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      tick_entry]
    norm_num [w,M,pow_add,pow_mul]

#print axioms compatible
#print axioms reused
#print axioms entry
#print axioms gap
#print axioms decay
#print axioms multiplier
#print axioms history_limit

end MissedTick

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

section Generator

open StationaryWholeClock Filter
open scoped Topology

variable {K : Matrix ι ι ℂ} (hK : K.IsHermitian)

/-- In units with ħ = 1. The parameter is the shift of the reversible
group, independent of how often the observer makes a record. -/
def mode (t : ℝ) (i : ι) := Complex.exp (-Complex.I * (t : ℂ) * (hK.eigenvalues i : ℂ))

theorem mode_unit (t : ℝ) (i : ι) : ‖mode hK t i‖ = 1 := by
  simp [mode,Complex.norm_exp]

/- Every sufficiently short positive shift separates all distinct
energies simultaneously. This uses finite dimension. -/
omit [DecidableEq ι] in
theorem separate_rates (rate : ι → ℝ) :
    ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), ∀ i j, Complex.exp (-Complex.I * (t : ℂ) * rate i) =
      Complex.exp (-Complex.I * (t : ℂ) * rate j) ↔
      rate i = rate j := by
  let z := fun (t : ℝ) (i : ι) => -Complex.I * (t : ℂ) * (rate i : ℂ)
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, (z t i).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [eventually_all]
    intro i
    have c : Continuous (fun t => (z t i).im) := by unfold z; fun_prop
    exact (c.continuousWithinAt (s := Set.Ioi (0 : ℝ))).eventually
      (isOpen_Ioo.eventually_mem (by simp [z,Real.pi_pos]))
  filter_upwards [near,self_mem_nhdsWithin] with t small pos
  intro i j
  constructor
  · intro eq
    have e : z t i = z t j := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (small i).1 (small i).2.le (small j).1 (small j).2.le eq
    have ht : t ≠ 0 := (show 0 < t from pos).ne'
    have nz : -Complex.I * (t : ℂ) ≠ 0 := by simp [ht]
    exact Complex.ofReal_injective (mul_left_cancel₀ nz e)
  · intro eq
    rw [eq]

#print axioms separate_rates

theorem short_separates :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, mode hK t i = mode hK t j ↔
      hK.eigenvalues i = hK.eigenvalues j :=
  separate_rates hK.eigenvalues

abbrev basisChange := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hK.eigenvectorUnitary

theorem basis_surj : Function.Surjective (fun B => basisChange hK B) :=
  fun A => ⟨_,StarAlgEquiv.apply_symm_apply _ A⟩

theorem basis_inj : Function.Injective (fun B => basisChange hK B) :=
  fun _ _ h => (basisChange hK).injective h

#print axioms basis_surj
#print axioms basis_inj

theorem spectral_tick (t : ℝ) (A : Matrix ι ι ℂ) :
    unitaryConj (unitaryExp hK t) (basisChange hK A) =
      basisChange hK (unitaryConj (turn (mode hK t) 1) A) := by
  have E : unitaryExp hK t = basisChange hK (turn (mode hK t) 1) := by
    simp only [turn,pow_one]
    rfl
  rw [E,unitaryConj,unitaryConj,← star_eq_conjTranspose,← star_eq_conjTranspose,
    map_mul,map_mul,map_star]

def energyBlock (i : ι) := sector (fun j => (hK.eigenvalues j : ℂ)) i

theorem energyBlock_eq (i j : ι) :
    hK.eigenvalues i = hK.eigenvalues j ↔ energyBlock hK i = energyBlock hK j := by
  simp [energyBlock,← sector_eq]

def energyCut (A : Matrix ι ι ℂ) :=
  basisChange hK (pinch (energyBlock hK) ((basisChange hK).symm A))

#print axioms mode_unit
#print axioms short_separates
#print axioms spectral_tick
#print axioms energyBlock_eq

theorem cut_stationary (t : ℝ) (A : Matrix ι ι ℂ) :
    unitaryConj (unitaryExp hK t) (energyCut hK A) = energyCut hK A ∧
    energyCut hK (unitaryConj (unitaryExp hK t) A) = energyCut hK A := by
  obtain ⟨B,rfl⟩ := basis_surj hK A
  simp only [energyCut,spectral_tick,StarAlgEquiv.symm_apply_apply]
  have keep (i j) (e : energyBlock hK i = energyBlock hK j) :
      mode hK t i * conj (mode hK t j) = 1 :=
    (resonance _ (mode_unit hK t) i j).mpr (by simp [mode,(energyBlock_eq hK i j).mpr e])
  constructor <;> apply congrArg (basisChange hK) <;> ext i j <;>
    simp only [tick_entry,pinch_apply]
  all_goals
    split
    · next eq => rw [keep _ _ eq,one_mul]
    · simp

theorem cut_commutes (A : Matrix ι ι ℂ) :
    energyCut hK A = A ↔ K * A = A * K := by
  obtain ⟨B,rfl⟩ := basis_surj hK A
  have spec : K = basisChange hK (diagonal fun i => (hK.eigenvalues i : ℂ)) :=
    hK.spectral_theorem
  have comm : K * basisChange hK B = basisChange hK B * K ↔
      (diagonal fun i => (hK.eigenvalues i : ℂ)) * B =
        B * (diagonal fun i => (hK.eigenvalues i : ℂ)) := by
    conv_lhs =>
      lhs; lhs; rw [spec]
    conv_lhs =>
      rhs; rhs; rw [spec]
    rw [← map_mul,← map_mul,(basis_inj hK).eq_iff]
  rw [comm,energyCut,StarAlgEquiv.symm_apply_apply,(basis_inj hK).eq_iff]
  constructor
  · intro h
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases e : hK.eigenvalues i = hK.eigenvalues j
    · rw [e,mul_comm]
    · have eq := congrArg (fun M : Matrix ι ι ℂ => M i j) h
      simp only [pinch_apply,← energyBlock_eq,e,ite_false] at eq
      rw [← eq,zero_mul,mul_zero]
  · intro h
    ext i j
    rw [pinch_apply]
    split
    · rfl
    · next e =>
        have nz : (hK.eigenvalues i : ℂ) - hK.eigenvalues j ≠ 0 := by
          exact sub_ne_zero.mpr (fun z => e ((energyBlock_eq hK i j).mp (Complex.ofReal_injective z)))
        have eq := congrArg (fun M : Matrix ι ι ℂ => M i j) h
        simp only [diagonal_mul,mul_diagonal] at eq
        exact ((mul_eq_zero.mp (show ((hK.eigenvalues i : ℂ) - hK.eigenvalues j) * B i j = 0 by
          rw [sub_mul,eq,mul_comm,sub_self])).resolve_left nz).symm

theorem generator_difference :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ A, ∃ B, A - energyCut hK A =
      unitaryConj (unitaryExp hK t) B - B := by
  filter_upwards [short_separates hK] with t ht
  intro A
  obtain ⟨X,rfl⟩ := basis_surj hK A
  obtain ⟨B,eq⟩ := tick_difference _ (mode_unit hK t) (energyBlock hK)
    (fun i j => (ht i j).trans (energyBlock_eq hK i j)) X
  refine ⟨basisChange hK B,?_⟩
  rw [energyCut,StarAlgEquiv.symm_apply_apply,spectral_tick,← map_sub,← map_sub,eq]

theorem cut_twice (A : Matrix ι ι ℂ) :
    energyCut hK (energyCut hK A) = energyCut hK A := by
  simp only [energyCut,StarAlgEquiv.symm_apply_apply]
  apply congrArg (basisChange hK)
  ext i j
  simp only [pinch_apply]
  split <;> rfl

theorem generator_readout (read : Matrix ι ι ℂ →+ Matrix ι ι ℂ) :
    ((∀ t A, read (unitaryConj (unitaryExp hK t) A) = read A) ∧
      (∀ A, K * A = A * K → read A = A)) ↔ ∀ A, read A = energyCut hK A := by
  constructor
  · rintro ⟨blind,fixed⟩ A
    obtain ⟨t,ht⟩ := (generator_difference hK).exists
    obtain ⟨B,h⟩ := ht A
    have eq := congrArg read h
    rw [map_sub,map_sub,blind,sub_self] at eq
    have comm := (cut_commutes hK (energyCut hK A)).mp (cut_twice hK A)
    exact (sub_eq_zero.mp eq).trans (fixed _ comm)
  · intro eq
    exact ⟨fun t A => by rw [eq,eq,(cut_stationary hK t A).2],
      fun A comm => (eq A).trans ((cut_commutes hK A).mpr comm)⟩

#print axioms cut_stationary
#print axioms cut_commutes
#print axioms generator_difference
#print axioms generator_readout

/-- Reusing the same generator for both mixing and observation gives
no further state change after the first cut, for arbitrary intervals. -/
theorem repeated_cut (A : Matrix ι ι ℂ) (t : ℕ → ℝ)
    (state : ℕ → Matrix ι ι ℂ) (start : state 0 = A)
    (step : ∀ n, state (n+1) =
      energyCut hK (unitaryConj (unitaryExp hK (t n)) (state n))) (n : ℕ) :
    state (n+1) = energyCut hK A := by
  induction n with
  | zero => rw [step,start,(cut_stationary hK _ _).2]
  | succ n ih => rw [step,ih,(cut_stationary hK _ _).1,cut_twice]

#print axioms cut_twice
#print axioms repeated_cut

end Generator

section Coupling

open StationaryWholeClock Filter
open scoped Topology

variable {K : Matrix ι ι ℂ} (hK : K.IsHermitian)

/-- In a specified mode basis the observer reads the diagonal energies.
The entire matrix, including the couplings, drives the evolution. -/
def localHistory (j : ι) (t : ℝ) : QuantumHistory ι ι where
  ρ₀ := basisState j
  U _ := unitaryExp hK t
  unitary _ := (unitaryExp_isUnitary hK t).2
  blk _ := sector (fun i => K i i)

def Tangent (f : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) :=
  ∀ i j, HasDerivAt (fun t => f t i j) (D i j) (0 : ℝ)

omit [DecidableEq ι] in
theorem product_tangent {f g : ℝ → Matrix ι ι ℂ} {D E : Matrix ι ι ℂ}
    (hf : Tangent f D) (hg : Tangent g E) :
    Tangent (fun t => f t * g t) (D * g 0 + f 0 * E) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (hf i k).mul (hg k j))

theorem flow_tangent {f : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (hf : Tangent f D) :
    Tangent (fun t => unitaryConj (unitaryExp hK t) (f t))
      (((-Complex.I) • K) * f 0 + D + f 0 * (-((-Complex.I) • K))) := by
  have pos : Tangent (unitaryExp hK) ((-Complex.I) • K) := by
    intro i j
    simpa only [unitaryExp_zero,Matrix.mul_one] using unitaryExp_hasDerivAt_entry hK 0 i j
  have neg : Tangent (fun t => (unitaryExp hK t)ᴴ) (-((-Complex.I) • K)) := by
    intro i j
    have d := (unitaryExp_hasDerivAt_entry hK (-(0 : ℝ)) i j).scomp (0 : ℝ)
      (hasDerivAt_id' (0 : ℝ)).neg
    simpa only [Function.comp_def,unitaryExp_conjTranspose,neg_zero,unitaryExp_zero,
      Matrix.mul_one,neg_one_smul,Matrix.neg_apply] using d
  simpa only [unitaryExp_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,unitaryConj]
    using product_tangent (product_tangent pos hf) neg

theorem local_zero (j : ι) (n : ℕ) :
    ((localHistory hK j 0).state n).mat = basisStateMat j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [QuantumHistory.state_succ,pinchDensity_mat]
    have pre : ((localHistory hK j 0).pre n).mat = basisStateMat j := by
      change unitaryConj (unitaryExp hK 0) ((localHistory hK j 0).state n).mat = _
      rw [ih,unitaryExp_zero,unitaryConj,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rw [pre]
    ext a b
    rw [pinch_apply]
    split
    · rfl
    · next ne =>
        have ab : a ≠ b := fun e => ne (by rw [e])
        simp [basisStateMat,Matrix.single_apply]
        exact fun e f => ab (e.symm.trans f)

#print axioms product_tangent
#print axioms flow_tangent
#print axioms local_zero

theorem local_tangent (j : ι) (n : ℕ) :
    ∃ D, Tangent (fun t => ((localHistory hK j t).state n).mat) D ∧
      ∀ i, K i i ≠ K j j → D i j = 0 := by
  induction n with
  | zero =>
    refine ⟨0,fun i l => ?_,fun _ _ => rfl⟩
    exact hasDerivAt_const (0 : ℝ) (basisStateMat j i l)
  | succ n ih =>
    obtain ⟨D,dD,_⟩ := ih
    let B := ((-Complex.I) • K) * basisStateMat j + D +
      basisStateMat j * (-((-Complex.I) • K))
    have step := flow_tangent hK dD
    rw [local_zero] at step
    let g := sector fun i => K i i
    refine ⟨pinch g B,?_,?_⟩
    · intro a b
      have pre (t : ℝ) : ((localHistory hK j t).state (n+1)).mat a b =
          if g a = g b then ((localHistory hK j t).pre n).mat a b else 0 :=
        pinch_apply g _ _ _
      simp only [pre,pinch_apply]
      split
      · exact step a b
      · exact hasDerivAt_const _ _
    · intro i ne
      rw [pinch_apply,ite_eq_right (mt (sector_eq (fun a => K a a) i j).mpr ne)]

theorem local_response (i j : ι) (sep : K i i ≠ K j j) (n : ℕ) :
    HasDerivAt (fun t => ((localHistory hK j t).pre n).mat i j)
      (-Complex.I * K i j) (0 : ℝ) := by
  obtain ⟨D,dD,zero⟩ := local_tangent hK j n
  have step := flow_tangent hK dD
  rw [local_zero] at step
  have ne : i ≠ j := fun e => sep (by rw [e])
  have entry := step i j
  rw [Matrix.add_apply,Matrix.add_apply,zero i sep,add_zero,basisStateMat,
    Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne _ _ _ _ _ ne,
    add_zero,mul_one,Matrix.smul_apply,smul_eq_mul] at entry
  exact entry

#print axioms local_tangent
#print axioms local_response

/-- The interval can depend on the requested depth. One interval is
used for every step of that run. No positive lower bound on the size
of the entropy increments is claimed. -/
theorem local_ticks (i j : ι) (sep : K i i ≠ K j j) (coupled : K i j ≠ 0) (depth : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n < depth,
      vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1)) := by
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : Fin depth,
      vonNeumannEntropy ((localHistory hK j t).state n.val) <
        vonNeumannEntropy ((localHistory hK j t).state (n.val+1)) from
    h.mono fun _ ht n hn => ht ⟨n,hn⟩
  rw [eventually_all]
  intro n
  have nz : -Complex.I * K i j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) coupled
  have response := (local_response hK i j sep n.val).eventually_ne (c := 0) nz
  filter_upwards [response.filter_mono (nhdsGT_le_nhdsNE 0)] with t ht
  let G := localHistory hK j t
  have cross : G.blk n.val i ≠ G.blk n.val j :=
    mt (sector_eq (fun a => K a a) i j).mpr sep
  rw [QuantumHistory.state_succ,← QuantumHistory.entropy_pre]
  exact (vonNeumann_pinch_gt_iff _ _).mpr ⟨i,j,cross,ht⟩

theorem local_heat {M : Type*} [Fintype M] [DecidableEq M] (bath : ThermalBath)
    (i j : ι) (sep : K i i ≠ K j j) (coupled : K i j ≠ 0) (depth : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ Q : QuantumCutRecord bath ι ι M,
      Q.hist = localHistory hK j t → ∀ n < depth,
        shannonEntropy (Q.toHistory.record n) = Real.log (Fintype.card M : ℝ) →
        0 < Q.toHistory.heat n (n+1) := by
  filter_upwards [local_ticks hK i j sep coupled depth] with t ht
  intro Q same n hn full
  have lower := Q.quantum_clausius_stretch_of_full (Nat.le_succ n) full
  rw [same] at lower
  exact lt_of_lt_of_le (mul_pos bath.kT_pos (sub_pos.mpr (ht n hn))) lower

#print axioms local_ticks
#print axioms local_heat

def localPhase (K : Matrix ι ι ℂ) (t : ℝ) (i : ι) :=
  Complex.exp (-Complex.I * (t : ℂ) * (K i i).re)

theorem local_readout (j : ι) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ read : Matrix ι ι ℂ →+ Matrix ι ι ℂ,
      OriginBlind (localPhase K t) read → FaithfulOnFixed (localPhase K t) read →
      ∀ n A, read A = pinch ((localHistory hK j t).blk n) A := by
  filter_upwards [separate_rates (fun i => (K i i).re)] with t ht
  intro read blind fixed n
  have norm (i) : ‖localPhase K t i‖ = 1 := by simp [localPhase,Complex.norm_exp]
  apply (unique_readout _ norm _ _ read).mp ⟨blind,fixed⟩
  intro a b
  rw [show localPhase K t a = localPhase K t b ↔ _ from ht a b]
  refine Iff.trans ?_ (sector_eq (fun x => K x x) a b)
  have real (i : ι) : ((K i i).re : ℂ) = K i i := by
    have same := hK.apply i i
    have im := congrArg Complex.im same
    simp only [Complex.star_def,Complex.conj_im] at im
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      linarith
  exact ⟨fun h => (real a).symm.trans ((congrArg Complex.ofReal h).trans (real b)),
    fun h => congrArg Complex.re h⟩

/-- A one-state memory discards the outcome after every step. -/
def discard (bath : ThermalBath) (j : ι) (t : ℝ) : QuantumCutRecord bath ι ι Unit where
  hist := localHistory hK j t
  init := ProbDist.pointMass ()
  u _ _ _ := ()
  slot := j
  proc k := tightProcess bath
    ((localHistory hK j t).recJoint (ProbDist.pointMass ()) (fun _ _ _ => ()) k)
    (((localHistory hK j t).recLaw (ProbDist.pointMass ()) (fun _ _ _ => ()) (k+1)).prod
      (ProbDist.pointMass j))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem discard_heat (bath : ThermalBath) (i j : ι) (sep : K i i ≠ K j j)
    (coupled : K i j ≠ 0) (depth : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n < depth, 0 < (discard hK bath j t).toHistory.heat n (n+1) := by
  filter_upwards [local_heat (M := Unit) hK bath i j sep coupled depth] with t ht
  intro n hn
  apply ht _ rfl n hn
  have eq (p : ProbDist Unit) : p = ProbDist.pointMass () := by
    ext x
    simpa [ProbDist.pointMass] using p.sum_eq_one
  rw [eq ((discard hK bath j t).toHistory.record n),shannonEntropy_pointMass,Fintype.card_unit,Nat.cast_one,Real.log_one]

#print axioms local_readout
#print axioms discard_heat

/-- Analytic dependence on the common sample interval. -/
def Regular (f : ℝ → Matrix ι ι ℂ) :=
  ∀ i j t, AnalyticAt ℝ (fun s => f s i j) t

omit [DecidableEq ι] in
theorem regular_product {f g : ℝ → Matrix ι ι ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun t => f t * g t) := by
  intro i j t
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _ => (hf i k t).mul (hg k j t))

theorem regular_exp : Regular (unitaryExp hK) := by
  unfold unitaryExp spectralMapC
  apply regular_product
  · apply regular_product
    · exact fun _ _ _ => analyticAt_const
    · intro i j t
      simp only [diagonal_apply]
      split
      · apply (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
        exact (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)).mul analyticAt_const
      · exact analyticAt_const
  · exact fun _ _ _ => analyticAt_const

theorem regular_pre (j : ι) (n : ℕ) :
    Regular (fun t => ((localHistory hK j t).pre n).mat) := by
  have mix {f : ℝ → Matrix ι ι ℂ} (hf : Regular f) :
      Regular (fun t => unitaryConj (unitaryExp hK t) (f t)) := by
    unfold unitaryConj
    apply regular_product (regular_product (regular_exp hK) hf)
    intro a b t
    simp only [unitaryExp_conjTranspose]
    exact (regular_exp hK a b (-t)).comp (analyticAt_id.neg)
  induction n with
  | zero => exact mix (f := fun _ => basisStateMat j) (fun _ _ _ => analyticAt_const)
  | succ n ih =>
    apply mix (f := fun t => ((localHistory hK j t).state (n+1)).mat)
    intro a b t
    let g := sector fun i => K i i
    have read (s : ℝ) : ((localHistory hK j s).state (n+1)).mat a b =
        if g a = g b then ((localHistory hK j s).pre n).mat a b else 0 :=
      pinch_apply g _ _ _
    simp only [read]
    split
    · exact ih a b t
    · exact analyticAt_const

theorem exceptional (i j : ι) (sep : K i i ≠ K j j) (coupled : K i j ≠ 0) (n : ℕ) :
    Set.Countable {t | ((localHistory hK j t).pre n).mat i j = 0} := by
  let f := fun t => ((localHistory hK j t).pre n).mat i j
  have analytic : AnalyticOnNhd ℝ f Set.univ := fun t _ => regular_pre hK j n i j t
  have nz : -Complex.I * K i j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) coupled
  rcases analytic.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · obtain ⟨t,ht⟩ := ((local_response hK i j sep n).eventually_ne (c := 0) nz).exists
    exact (ht (h (Set.mem_univ t))).elim
  · apply IsLindelof.countable_of_isDiscrete (IsLindelof.of_coe)
    simpa only [Set.inter_univ] using
      (isDiscrete_of_codiscreteWithin (s := {t | f t = 0}) (U := Set.univ) h)

#print axioms regular_product
#print axioms regular_exp
#print axioms regular_pre
#print axioms exceptional


/-- The union of exceptional intervals over all steps remains countable.
Every other interval works unchanged for all steps. -/
theorem fixed_ticks (i j : ι) (sep : K i i ≠ K j j) (coupled : K i j ≠ 0) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ t ∉ bad, ∀ n : ℕ,
      vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1)) := by
  refine ⟨_,Set.countable_iUnion (exceptional hK i j sep coupled),?_⟩
  intro t good n
  let G := localHistory hK j t
  have cross : G.blk n i ≠ G.blk n j := mt (sector_eq (fun a => K a a) i j).mpr sep
  rw [QuantumHistory.state_succ,← QuantumHistory.entropy_pre]
  exact (vonNeumann_pinch_gt_iff _ _).mpr ⟨i,j,cross,fun eq => good (Set.mem_iUnion.mpr ⟨n,eq⟩)⟩

theorem shrinking (j : ι) (t : ℝ) :
    let S := fun n => vonNeumannEntropy ((localHistory hK j t).state n)
    Tendsto (fun n => S (n+1) - S n) atTop (𝓝 0) := by
  intro S
  have : Nonempty ι := ⟨j⟩
  have mono : Monotone S := monotone_nat_of_le_succ (localHistory hK j t).entropy_succ_ge
  have bound : BddAbove (Set.range S) := by
    refine ⟨Real.log (Fintype.card ι : ℝ),?_⟩
    rintro _ ⟨n,rfl⟩
    exact HorizonForced.entropy_le_forced _
  have conv := tendsto_atTop_ciSup mono bound
  simpa using (conv.comp (tendsto_add_atTop_nat 1)).sub conv

theorem fixed_run (bath : ThermalBath) (i j : ι) (sep : K i i ≠ K j j)
    (coupled : K i j ≠ 0) {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ n : ℕ,
      vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1)) ∧
      0 < (discard hK bath j t).toHistory.heat n (n+1) := by
  obtain ⟨bad,count,all⟩ := fixed_ticks hK i j sep coupled
  have miss : ¬ Set.Ioo a b ⊆ bad := fun h =>
    ab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨t,mem,good⟩ := Set.not_subset.mp miss
  refine ⟨t,mem,fun n => ⟨all t good n,?_⟩⟩
  let Q := discard hK bath j t
  have full : shannonEntropy (Q.toHistory.record n) = Real.log (Fintype.card Unit : ℝ) := by
    have eq : Q.toHistory.record n = ProbDist.pointMass () := by
      ext x
      simpa [ProbDist.pointMass] using (Q.toHistory.record n).sum_eq_one
    rw [eq,shannonEntropy_pointMass,Fintype.card_unit,Nat.cast_one,Real.log_one]
  exact lt_of_lt_of_le (mul_pos bath.kT_pos (sub_pos.mpr (all t good n)))
    (Q.quantum_clausius_stretch_of_full (Nat.le_succ n) full)

#print axioms fixed_ticks
#print axioms shrinking
#print axioms fixed_run

/-- With distinct diagonal energies, resetting a one-state recorder
pays for the whole outcome distribution at each step. -/
theorem discard_cost (bath : ThermalBath) (j : ι) (t : ℝ)
    (distinct : Function.Injective (fun i => K i i)) (n : ℕ) :
    (discard hK bath j t).toHistory.heat n (n+1) =
      bath.kT * vonNeumannEntropy ((localHistory hK j t).state (n+1)) := by
  let Q := discard hK bath j t
  let G := localHistory hK j t
  have inj : Function.Injective (G.blk n) :=
    fun a b eq => distinct ((sector_eq (fun i => K i i) a b).mpr eq)
  have cut : pinchDensity (G.blk n) (G.pre n) = pinchDensity (fun i => i) (G.pre n) := by
    apply DensityMatrix.ext
    ext a b
    simp only [pinchDensity_mat,pinch_apply,inj.eq_iff]
  have point (p : ProbDist Unit) : p = ProbDist.pointMass () := by
    ext x
    simpa [ProbDist.pointMass] using p.sum_eq_one
  have out := G.sndDist_recJoint Q.init Q.u n
  have same : shannonEntropy (G.recJoint Q.init Q.u n) =
      shannonEntropy (diagDist (G.pre n)) := by
    have eq : shannonEntropy (sndDist (G.recJoint Q.init Q.u n)) =
        shannonEntropy (G.recJoint Q.init Q.u n) :=
      (shannonEntropy_push_eq_iff_injOn Prod.snd _).mpr
        (fun _ _ _ _ h => Prod.ext (Subsingleton.elim _ _) h)
    rw [← eq,out,blockDist_eq_pushDist]
    exact (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn
  have cost : Q.toHistory.heat n (n+1) = (Q.proc n).heat := by simp [CorrRecordHistory.heat,QuantumCutRecord.toHistory]
  rw [cost]
  change bath.kT * (shannonEntropy (G.recJoint Q.init Q.u n) -
    shannonEntropy ((G.recLaw Q.init Q.u (n+1)).prod (ProbDist.pointMass j))) =
    bath.kT * vonNeumannEntropy (G.state (n+1))
  rw [point (G.recLaw _ _ _),shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_pointMass,add_zero,sub_zero,same,G.state_succ,cut,vonNeumann_pinch_id]

theorem sustained (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (coupled : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (n : ℝ) * c ≤ (discard hK bath j t).toHistory.heat 0 n := by
  obtain ⟨t,mem,run⟩ := fixed_run hK bath i j (fun eq => different (distinct eq)) coupled ab
  let Q := discard hK bath j t
  refine ⟨t,mem,Q.toHistory.heat 0 1,(run 0).2,?_⟩
  have mono := monotone_nat_of_le_succ (localHistory hK j t).entropy_succ_ge
  intro n
  have lower (k : ℕ) : Q.toHistory.heat 0 1 ≤ (Q.toHistory.proc k).heat := by
    have step : Q.toHistory.heat k (k+1) = (Q.toHistory.proc k).heat := by
      simp [CorrRecordHistory.heat]
    rw [← step,discard_cost hK bath j t distinct 0,discard_cost hK bath j t distinct k]
    exact mul_le_mul_of_nonneg_left (mono (Nat.succ_le_succ (Nat.zero_le k))) bath.kT_pos.le
  simpa [CorrRecordHistory.heat] using
    (Finset.sum_le_sum (s := Finset.range n) (fun k _ => lower k))

#print axioms discard_cost
#print axioms sustained

end Coupling

section Focusing

open StationaryWholeClock Geometry.ConformalTime
open scoped ContDiff

variable {K : Matrix ι ι ℂ} (hK : K.IsHermitian)

/-- Modes outside the observer's initial sector. -/
def outside (K : Matrix ι ι ℂ) (j : ι) := Finset.univ.filter fun i => K i i ≠ K j j

def escape (j : ι) (t : ℝ) :=
  ∑ i ∈ outside K j, ‖unitaryExp hK t i j‖ ^ 2

def strength (K : Matrix ι ι ℂ) (j : ι) :=
  ∑ i ∈ outside K j, ‖K i j‖ ^ 2

theorem smooth_entry (i j : ι) :
    ContDiff ℝ ∞ (fun t => unitaryExp hK t i j) :=
  contDiff_iff_contDiffAt.mpr fun t => (regular_exp hK i j t).contDiffAt

theorem smooth_escape (j : ι) : ContDiff ℝ ∞ (escape hK j) := by
  exact ContDiff.sum (fun i _ => (smooth_entry hK i j).norm_sq ℝ)

theorem entry_zero {i j : ι} (hi : i ∈ outside K j) : unitaryExp hK 0 i j = 0 := by
  have ne : i ≠ j := fun e => (Finset.mem_filter.mp hi).2 (by rw [e])
  rw [unitaryExp_zero,Matrix.one_apply_ne ne]

theorem escape_zero (j : ι) : escape hK j 0 = 0 := by
  exact Finset.sum_eq_zero fun i hi => by simp [entry_zero hK hi]

theorem escape_rate (j : ι) :
    deriv (escape hK j) = fun t => ∑ i ∈ outside K j,
      2 * inner ℝ (unitaryExp hK t i j) (deriv (fun s => unitaryExp hK s i j) t) := by
  funext t
  exact (HasDerivAt.fun_sum (u := outside K j) (fun i _ =>
    (((smooth_entry hK i j).differentiable (by simp)) t).hasDerivAt.norm_sq)).deriv

theorem escape_rest (j : ι) : deriv (escape hK j) 0 = 0 := by
  rw [escape_rate]
  exact Finset.sum_eq_zero fun i hi => by simp [entry_zero hK hi]

theorem escape_second (j : ι) :
    deriv (deriv (escape hK j)) 0 = 2 * strength K j := by
  rw [escape_rate,strength,Finset.mul_sum]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i hi
  let f := fun t => unitaryExp hK t i j
  have smooth : ContDiff ℝ ∞ f := smooth_entry hK i j
  have diff : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.mp smooth).2.differentiable (by simp)
  have first : HasDerivAt f (-Complex.I * K i j) 0 := by
    simpa [f,unitaryExp_zero] using unitaryExp_hasDerivAt_entry hK 0 i j
  have calcD := (first.inner ℝ (diff 0).hasDerivAt).const_mul 2
  rw [first.deriv,show f 0 = 0 from entry_zero hK hi,inner_zero_left,zero_add,
    real_inner_self_eq_norm_sq,norm_mul,norm_neg,Complex.norm_I,one_mul] at calcD
  exact calcD

#print axioms smooth_entry
#print axioms smooth_escape
#print axioms entry_zero
#print axioms escape_zero
#print axioms escape_rate
#print axioms escape_rest
#print axioms escape_second


omit [DecidableEq ι] in
theorem strength_pos {i j : ι} (sep : K i i ≠ K j j) (mix : K i j ≠ 0) :
    0 < strength K j :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep⟩,sq_pos_of_pos (norm_pos_iff.mpr mix)⟩

/-- Constitutive choice. The log conformal factor responds linearly to escape. -/
def profile (j : ι) (a : ℝ) : Profile :=
  ⟨fun t => (-a/2) * escape hK j t, contDiff_const.mul (smooth_escape hK j)⟩

theorem profile_rate (j : ι) (a : ℝ) :
    (profile hK j a).d1.1 = fun t => (-a/2) * deriv (escape hK j) t := by
  funext t
  exact (((smooth_escape hK j).differentiable (by simp) t).hasDerivAt.const_mul (-a/2)).deriv

theorem profile_second (j : ι) (a : ℝ) :
    (profile hK j a).d1.d1.1 0 = -a * strength K j := by
  change deriv (profile hK j a).d1.1 0 = _
  rw [profile_rate,(((contDiff_infty_iff_deriv.mp (smooth_escape hK j)).2.differentiable
    (by simp) 0).hasDerivAt.const_mul (-a/2)).deriv,escape_second]
  ring

variable {d : ℕ} [NeZero d]

theorem focusing (j : ι) (a : ℝ) {k : Geometry.Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat (profile hK j a) 0 *ᵥ k) = ((d : ℝ)-2) * a * strength K j * k 0 ^ 2 := by
  rw [null_Rhat _ _ hk,Pi.zero_apply,profile_second,profile_rate]
  simp only [profile,escape_rest,escape_zero,mul_zero,Real.exp_zero]
  ring

#print axioms strength_pos
#print axioms profile_rate
#print axioms profile_second
#print axioms focusing


theorem calibration (j : ι) (hd : 2 < d) {k : Geometry.Vec d} (hk : IsNull k)
    (time : k 0 ≠ 0) (pos : 0 < strength K j) :
    Function.Injective (fun a => k ⬝ᵥ (Rhat (profile hK j a) 0 *ᵥ k)) := by
  intro a b eq
  simp only [focusing hK j _ hk] at eq
  have dim : (2 : ℝ) < d := by exact_mod_cast hd
  exact mul_left_cancel₀ (sub_pos.mpr dim).ne'
    (mul_right_cancel₀ pos.ne' (mul_right_cancel₀ (pow_ne_zero 2 time) eq))

/-- The all-time extension cannot source everywhere nonnegative density and
first principal pressure under Einstein's equation with positive coupling. -/
theorem local_limit (j : ι) (hd : 4 ≤ d) {a : ℝ} (ha : a ≠ 0)
    (pos : 0 < strength K j) (Λ α : ℝ) (hα : 0 < α)
    (T : Geometry.Vec d → Matrix (Fin d) (Fin d) ℝ)
    (field : ∀ x, einsteinL (profile hK j a) Λ x = α • T x)
    (density : ∀ x, 0 ≤ T x 0 0)
    (pressure : ∀ x, 0 ≤ T x ⟨1, by omega⟩ ⟨1, by omega⟩) : False := by
  have flat := (no_global_nonneg_matter hd _ Λ α hα T field density pressure).2.1
  have zero : (profile hK j a).d1.1 = fun _ => 0 := funext flat
  have eq := profile_second hK j a
  change deriv (profile hK j a).d1.1 0 = _ at eq
  rw [zero,deriv_const'] at eq
  exact mul_ne_zero (neg_ne_zero.mpr ha) pos.ne' eq.symm

#print axioms calibration
#print axioms local_limit


theorem first_prob (j i : ι) (t : ℝ) :
    (diagDist ((localHistory hK j t).pre 0)).prob i = ‖unitaryExp hK t i j‖ ^ 2 := by
  let U := unitaryExp hK t
  change (unitaryConj U (basisStateMat j) i i).re = ‖U i j‖ ^ 2
  have col (x : ι) : (U * basisStateMat j) i x = if j = x then U i j else 0 := by
    by_cases h : j = x <;> simp [Matrix.mul_apply,basisStateMat,Matrix.single_apply,h]
  rw [unitaryConj,Matrix.mul_apply]
  simp only [col,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem escape_readout (j : ι) (t : ℝ) :
    let G := localHistory hK j t
    escape hK j t = 1 - (blockDist (G.blk 0) (G.pre 0)).prob (G.blk 0 j) := by
  intro G
  let p := diagDist (G.pre 0)
  rw [blockDist_eq_pushDist,pushDist_prob,eq_sub_iff_add_eq,add_comm]
  have complement : outside K j = Finset.univ.filter (fun i => ¬ G.blk 0 i = G.blk 0 j) := by
    ext i
    simp only [outside,Finset.mem_filter,ne_eq]
    rw [sector_eq (fun i => K i i) i j]
    rfl
  have mass : escape hK j t = ∑ i ∈ outside K j, p.prob i :=
    Finset.sum_congr rfl fun i _ => (first_prob hK j i t).symm
  rw [mass,complement,Finset.sum_filter_add_sum_filter_not]
  exact p.sum_eq_one

#print axioms first_prob
#print axioms escape_readout


/-- Only the slope at zero matters for initial focusing, even for nonlinear
smooth responses to the observed escape probability. -/
theorem response_focusing (j : ι) (r f : Profile) (base : r.1 0 = 0)
    (law : ∀ t, f.1 t = r.1 (escape hK j t)) {k : Geometry.Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat f 0 *ᵥ k) = ((d : ℝ)-2) * (-2 * r.d1.1 0) * strength K j * k 0 ^ 2 := by
  let p : Profile := ⟨escape hK j,smooth_escape hK j⟩
  have zero : p.1 0 = 0 := escape_zero hK j
  have rest : p.d1.1 0 = 0 := escape_rest hK j
  have second : deriv p.d1.1 0 = 2 * strength K j := escape_second hK j
  have rate : f.d1.1 = fun t => r.d1.1 (p.1 t) * p.d1.1 t := by
    change deriv f.1 = _
    rw [funext law]
    exact funext fun t => ((r.differentiable _).hasDerivAt.comp t
      (p.differentiable t).hasDerivAt).deriv
  have acc : f.d1.d1.1 0 = r.d1.1 0 * (2 * strength K j) := by
    change deriv f.d1.1 0 = _
    rw [rate]
    have h := (((r.d1.differentiable _).hasDerivAt.comp (0 : ℝ)
      (p.differentiable 0).hasDerivAt).mul (p.d1.differentiable 0).hasDerivAt).deriv
    simp only [Function.comp_def,rest,mul_zero,zero_add,second,zero] at h
    exact h
  rw [null_Rhat _ _ hk,Pi.zero_apply,acc,rate,law,escape_zero,base]
  simp only [rest,mul_zero,Real.exp_zero]
  ring

#print axioms response_focusing


/-- A rise followed by a smaller secant slope forces negative second
derivative between the endpoints. -/
theorem bend (u : ℝ → ℝ) (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) {t b : ℝ} (ht : 0 < t) (hb : t < b)
    (drop : (u b - u t) / (b - t) < (u t - u 0) / t) :
    ∃ s ∈ Set.Ioo 0 b, deriv (deriv u) s < 0 := by
  obtain ⟨x,hx,dx⟩ := exists_deriv_eq_slope u ht hu.continuous.continuousOn hu.differentiableOn
  obtain ⟨y,hy,dy⟩ := exists_deriv_eq_slope u hb hu.continuous.continuousOn hu.differentiableOn
  have xy := hx.2.trans hy.1
  obtain ⟨s,hs,ds⟩ := exists_deriv_eq_slope (deriv u) xy
    hu'.continuous.continuousOn hu'.differentiableOn
  refine ⟨s,⟨hx.1.trans hs.1,hs.2.trans hy.2⟩,?_⟩
  rw [ds,dy,dx,sub_zero]
  exact div_neg_of_neg_of_pos (sub_neg.mpr drop) (sub_pos.mpr xy)

/-- The inverse scale factor controls the sign of null Ricci curvature. -/
def inverseScale (f : Profile) : Profile :=
  ⟨fun t => Real.exp (-f.1 t),f.2.neg.exp⟩

theorem inverse_acc (f : Profile) (s : ℝ) :
    (inverseScale f).d1.d1.1 s = Real.exp (-f.1 s) * (f.d1.1 s ^ 2 - f.d1.d1.1 s) := by
  have rate : (inverseScale f).d1.1 = fun t => Real.exp (-f.1 t) * (-f.d1.1 t) :=
    funext fun t => (f.differentiable t).hasDerivAt.neg.exp.deriv
  change deriv (inverseScale f).d1.1 s = _
  rw [rate]
  have h := ((f.differentiable s).hasDerivAt.neg.exp.mul
    (f.d1.differentiable s).hasDerivAt.neg).deriv
  change deriv ((fun t => Real.exp ((-f.1) t)) * -f.d1.1) s = _
  rw [h]
  simp only [Profile.d1,Pi.neg_apply]
  ring

#print axioms bend
#print axioms inverse_acc


/-- A finite deadline for defocusing. The upper bound is needed only at b. -/
theorem deadline (f : Profile) {t b M : ℝ} (ht : 0 < t) (hb : t < b)
    (bound : (inverseScale f).1 b ≤ M)
    (exceeds : M < (inverseScale f).1 0 +
      b * (((inverseScale f).1 t - (inverseScale f).1 0) / t)) :
    ∃ s ∈ Set.Ioo 0 b, ∀ {d : ℕ} [NeZero d], 2 < d →
      ∀ (x : Geometry.Vec d), x 0 = s → ∀ (k : Geometry.Vec d), IsNull k → k 0 ≠ 0 →
        k ⬝ᵥ (Rhat f x *ᵥ k) < 0 := by
  let u := inverseScale f
  have drop : (u.1 b - u.1 t) / (b - t) < (u.1 t - u.1 0) / t := by
    rw [div_lt_iff₀ (sub_pos.mpr hb)]
    have h : u.1 b < u.1 0 + b * ((u.1 t - u.1 0) / t) := bound.trans_lt exceeds
    linarith [div_mul_cancel₀ (u.1 t - u.1 0) ht.ne']
  obtain ⟨s,hs,neg⟩ := bend u.1 u.differentiable u.d1.differentiable ht hb drop
  change (inverseScale f).d1.d1.1 s < 0 at neg
  rw [inverse_acc] at neg
  have sign : f.d1.1 s ^ 2 - f.d1.d1.1 s < 0 :=
    neg_of_mul_neg_right neg (Real.exp_pos _).le
  refine ⟨s,hs,?_⟩
  intro n _ hn x hx k hk time
  rw [null_Rhat _ _ hk,hx]
  have dim : (2 : ℝ) < n := by exact_mod_cast hn
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr dim) (Real.exp_pos _)) sign) (sq_pos_of_ne_zero time)

#print axioms deadline


theorem escape_range (j : ι) (t : ℝ) : escape hK j t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,?_⟩
  rw [escape_readout]
  exact sub_le_self _ (ProbDist.nonneg _ _)

/-- Continuity on the full physical probability interval suffices. -/
theorem readout_ceiling (j : ι) (r : ℝ → ℝ) (hr : ContinuousOn r (Set.Icc 0 1))
    (f : Profile) (law : ∀ t, f.1 t = r (escape hK j t)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∀ t, (inverseScale f).1 t ≤ Real.exp (-r p) := by
  obtain ⟨p,hp,minimal⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hr
  refine ⟨p,hp,fun t => ?_⟩
  change Real.exp (-f.1 t) ≤ _
  rw [law,Real.exp_le_exp,neg_le_neg_iff]
  exact minimal (escape_range hK j t)

/-- Any observed contraction forces failure of future null convergence for
a metric driven continuously by the instantaneous first-read probability. -/
theorem readout_limit (j : ι) (r : ℝ → ℝ) (hr : ContinuousOn r (Set.Icc 0 1))
    (f : Profile) (law : ∀ t, f.1 t = r (escape hK j t))
    {t : ℝ} (ht : 0 < t) (contracts : f.1 t < f.1 0) :
    ∃ s > 0, ∀ {d : ℕ} [NeZero d], 2 < d →
      ∀ (x : Geometry.Vec d), x 0 = s → ∀ (k : Geometry.Vec d), IsNull k → k 0 ≠ 0 →
        k ⬝ᵥ (Rhat f x *ᵥ k) < 0 := by
  obtain ⟨p,_,bound⟩ := readout_ceiling hK j r hr f law
  let u := (inverseScale f).1
  let slope := (u t - u 0) / t
  have pos : 0 < slope := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr
    (neg_lt_neg contracts))) ht
  let M := Real.exp (-r p)
  obtain ⟨b,hb⟩ := exists_gt (max t ((M - u 0) / slope))
  have exceeds : M < u 0 + b * slope := by
    linarith [(div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hb)]
  obtain ⟨s,hs,neg⟩ := deadline f ht ((le_max_left _ _).trans_lt hb) (bound b) exceeds
  exact ⟨s,hs.1,@neg⟩

#print axioms escape_range
#print axioms readout_ceiling
#print axioms readout_limit


open Filter
open scoped Topology

theorem starts_contracting (i j : ι) (sep : K i i ≠ K j j) (mix : K i j ≠ 0)
    (r : Profile) (slope : r.d1.1 0 < 0) (f : Profile)
    (law : ∀ t, f.1 t = r.1 (escape hK j t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f.1 t < f.1 0 := by
  have first : HasDerivAt (fun t => unitaryExp hK t i j) (-Complex.I * K i j) 0 := by
    simpa [unitaryExp_zero] using unitaryExp_hasDerivAt_entry hK 0 i j
  have nz := first.eventually_ne (c := 0)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) mix)
  have escapes : Tendsto (escape hK j) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [escape_zero] using
        (smooth_escape hK j).continuous.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [nz.filter_mono (nhdsGT_le_nhdsNE 0)] with t ht
      change 0 < escape hK j t
      unfold escape
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep⟩,sq_pos_of_pos (norm_pos_iff.mpr ht)⟩
  have neg := (r.differentiable 0).hasDerivAt.tendsto_slope_zero_right.eventually
    (gt_mem_nhds slope)
  filter_upwards [escapes.eventually neg,escapes.eventually self_mem_nhdsWithin] with t hn hp
  change 0 < escape hK j t at hp
  rw [law,law,escape_zero]
  simp only [smul_eq_mul,zero_add] at hn
  exact sub_neg.mp (neg_of_mul_neg_right hn (inv_nonneg.mpr (le_of_lt hp)))

#print axioms starts_contracting


/-- The same separated coupling that drives registration forces a sign
reversal for this whole class of instantaneous geometric responses.
The parameter s is the duration of uninterrupted unitary evolution. -/
theorem reversal (i j : ι) (sep : K i i ≠ K j j) (mix : K i j ≠ 0)
    (r : Profile) (base : r.1 0 = 0) (slope : r.d1.1 0 < 0)
    (f : Profile) (law : ∀ t, f.1 t = r.1 (escape hK j t)) (hd : 2 < d) :
    ∃ s > 0, ∀ (k : Geometry.Vec d), IsNull k → k 0 ≠ 0 →
      0 < k ⬝ᵥ (Rhat f 0 *ᵥ k) ∧
      ∀ x : Geometry.Vec d, x 0 = s → k ⬝ᵥ (Rhat f x *ᵥ k) < 0 := by
  obtain ⟨t,ht,contracts⟩ := (eventually_mem_nhdsWithin.and
    (starts_contracting hK i j sep mix r slope f law)).exists
  obtain ⟨s,hs,neg⟩ := readout_limit hK j r.1 r.2.continuous.continuousOn f law ht contracts
  refine ⟨s,hs,fun k hk time => ⟨?_,fun x hx => neg hd x hx k hk time⟩⟩
  rw [response_focusing hK j r f base law hk]
  have dim : (2 : ℝ) < d := by exact_mod_cast hd
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr dim)
    (mul_pos_of_neg_of_neg (by norm_num) slope)) (strength_pos sep mix)) (sq_pos_of_ne_zero time)

#print axioms reversal


/-- Under Einstein's equation even a freely chosen cosmological constant
cannot maintain the null energy condition for this response. -/
theorem negative_null_energy (i j : ι) (sep : K i i ≠ K j j) (mix : K i j ≠ 0)
    (r : Profile) (base : r.1 0 = 0) (slope : r.d1.1 0 < 0)
    (f : Profile) (law : ∀ t, f.1 t = r.1 (escape hK j t)) (hd : 2 < d)
    (Λ α : ℝ) (hα : 0 < α) (T : Geometry.Vec d → Matrix (Fin d) (Fin d) ℝ)
    (field : ∀ x : Geometry.Vec d, 0 ≤ x 0 → einsteinL f Λ x = α • T x) :
    ∃ x : Geometry.Vec d, 0 < x 0 ∧ ∀ k : Geometry.Vec d, IsNull k → k 0 ≠ 0 →
      k ⬝ᵥ (T x *ᵥ k) < 0 := by
  obtain ⟨s,hs,flip⟩ := reversal hK i j sep mix r base slope f law hd
  let x : Geometry.Vec d := fun _ => s
  refine ⟨x,hs,fun k hk time => ?_⟩
  have null : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  have eq := congrArg (fun A => k ⬝ᵥ (A *ᵥ k)) (field x hs.le)
  simp only [einsteinL,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,null,mul_zero,
    sub_zero,add_zero] at eq
  have neg := (flip k hk time).2 x rfl
  rw [eq] at neg
  exact neg_of_mul_neg_right neg hα.le

#print axioms negative_null_energy

namespace Retarded

/-- Step n ends at n+1. Its heat enters the rate over the following tick. -/
def rate (q : ℕ → ℝ) (t : ℝ) :=
  ∑' n : ℕ, q n * Real.smoothTransition (t - (n + 1 : ℝ))

theorem finite_rate (q : ℕ → ℝ) {t : ℝ} {N : ℕ} (ht : t ≤ N + 1) :
    rate q t = ∑ n ∈ Finset.range N, q n * Real.smoothTransition (t - (n + 1 : ℝ)) := by
  apply tsum_eq_sum
  intro n hn
  have le : (N : ℝ) ≤ n := by exact_mod_cast le_of_not_gt (mt Finset.mem_range.mpr hn)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem tick (q : ℕ → ℝ) (N : ℕ) :
    rate q (N + 1 : ℝ) = ∑ n ∈ Finset.range N, q n := by
  rw [finite_rate q (N := N) le_rfl]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem smooth (q : ℕ → ℝ) : ContDiff ℝ ∞ (rate q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have h : ContDiff ℝ ∞ (fun x : ℝ =>
      ∑ n ∈ Finset.range N, q n * Real.smoothTransition (x - (n + 1 : ℝ))) :=
    ContDiff.sum fun _ _ => contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hN] with x hx
  exact finite_rate q (by change x < N at hx; linarith)

theorem increasing {q : ℕ → ℝ} (pos : ∀ n, 0 ≤ q n) : Monotone (rate q) := by
  intro a b hab
  obtain ⟨N,hN⟩ := exists_nat_gt b
  rw [finite_rate q (N := N) (t := a) (by linarith),finite_rate q (N := N) (by linarith)]
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (sub_le_sub_right hab _)) (pos n)

#print axioms finite_rate
#print axioms tick
#print axioms smooth
#print axioms increasing


def scale (q : ℕ → ℝ) (t : ℝ) := 1 + ∫ x in (0 : ℝ)..t, rate q x

theorem velocity (q : ℕ → ℝ) (t : ℝ) : HasDerivAt (scale q) (rate q t) t := by
  have hc := (smooth q).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add 1

theorem smooth_scale (q : ℕ → ℝ) : ContDiff ℝ ∞ (scale q) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (velocity q t).differentiableAt,?_⟩
  rw [show deriv (scale q) = rate q from funext fun t => (velocity q t).deriv]
  exact smooth q

theorem positive {q : ℕ → ℝ} (pos : ∀ n, 0 ≤ q n) (t : ℝ) : 0 < scale q t := by
  by_cases ht : 0 ≤ t
  · have nn : 0 ≤ ∫ x in (0 : ℝ)..t, rate q x :=
      intervalIntegral.integral_nonneg ht fun x _ =>
        tsum_nonneg fun n => mul_nonneg (pos n) (Real.smoothTransition.nonneg _)
    exact add_pos_of_pos_of_nonneg one_pos nn
  · have eq : (∫ x in (0 : ℝ)..t, rate q x) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_ge (le_of_not_ge ht)] at hx
      simpa using finite_rate q (N := 0) (t := x) (by linarith [hx.2])
    simp [scale,eq]

#print axioms velocity
#print axioms smooth_scale
#print axioms positive


variable {q : ℕ → ℝ} (pos : ∀ n, 0 ≤ q n)

/-- Constitutive law: the inverse scale velocity tracks cumulative payments. -/
def response : Profile :=
  ⟨fun t => -Real.log (scale q t), ((smooth_scale q).log fun t => (positive pos t).ne').neg⟩

theorem inverse : (inverseScale (response pos)).1 = scale q := by
  funext t
  change Real.exp (- -Real.log (scale q t)) = _
  rw [neg_neg,Real.exp_log (positive pos t)]

theorem null_payment (x : Geometry.Vec d) {k : Geometry.Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat (response pos) x *ᵥ k) =
      ((d : ℝ)-2) * scale q (x 0) * deriv (rate q) (x 0) * k 0 ^ 2 := by
  let f := response pos
  have acc := inverse_acc f (x 0)
  change deriv (deriv (inverseScale (response pos)).1) (x 0) = _ at acc
  rw [inverse pos,show deriv (scale q) = rate q from funext fun t => (velocity q t).deriv] at acc
  have eq : scale q (x 0) = Real.exp (-f.1 (x 0)) := congrFun (inverse pos).symm _
  rw [null_Rhat _ _ hk,acc,eq]
  change ((d : ℝ) - 2) * Real.exp (-2 * f.1 (x 0)) * _ * _ = _
  rw [show -2 * f.1 (x 0) = -f.1 (x 0) + -f.1 (x 0) by ring,Real.exp_add]
  ring

theorem convergence (hd : 2 < d) (x : Geometry.Vec d) {k : Geometry.Vec d} (hk : IsNull k) :
    0 ≤ k ⬝ᵥ (Rhat (response pos) x *ᵥ k) := by
  rw [null_payment pos x hk]
  have dim : (2 : ℝ) < d := by exact_mod_cast hd
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr dim).le (positive pos _).le)
    (increasing pos).deriv_nonneg) (sq_nonneg _)

#print axioms inverse
#print axioms null_payment
#print axioms convergence


/-- Coordinate-time integral of frame null Ricci weighted by the conformal
factor. The curve is parametrized by coordinate time, with fixed frame k. -/
def flux (f : Profile) (x : ℝ → Geometry.Vec d) (k : Geometry.Vec d) (m n : ℕ) :=
  ∫ t in (m + 1 : ℝ)..(n + 1 : ℝ), Real.exp (f.1 t) * (k ⬝ᵥ (Rhat f (x t) *ᵥ k))

theorem flux_eq (x : ℝ → Geometry.Vec d) (hx : ∀ t, x t 0 = t)
    {k : Geometry.Vec d} (hk : IsNull k) (m n : ℕ) (mn : m ≤ n) :
    flux (response pos) x k m n =
      ((d : ℝ)-2) * k 0 ^ 2 * ∑ i ∈ Finset.Ico m n, q i := by
  have point (t : ℝ) :
      Real.exp ((response pos).1 t) * (k ⬝ᵥ (Rhat (response pos) (x t) *ᵥ k)) =
        (((d : ℝ)-2) * k 0 ^ 2) * deriv (rate q) t := by
    rw [null_payment pos _ hk,hx]
    have eq : Real.exp ((response pos).1 t) = (scale q t)⁻¹ := by
      change Real.exp (-Real.log (scale q t)) = _
      rw [Real.exp_neg,Real.exp_log (positive pos t)]
    rw [eq]
    have nz := (positive pos t).ne'
    field_simp
  have diff := (contDiff_infty_iff_deriv.mp (smooth q))
  unfold flux
  simp_rw [point]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (diff.1 t).hasDerivAt)
      (diff.2.continuous.intervalIntegrable _ _),tick,tick,
    Finset.sum_Ico_eq_sub _ mn]

#print axioms flux_eq


/-- One oscillator interval and one geometry work for all baths and all
windows of the discard protocol. Each payment uses full post-read entropy,
not the increment in von Neumann entropy. -/
theorem oscillator (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ f : Profile,
      (∀ n : ℕ, vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1))) ∧
      (∀ n : ℕ, 0 < (discard hK bath j t).toHistory.heat n (n+1)) ∧
      (∀ {d : ℕ} [NeZero d], 2 < d → ∀ (y k : Geometry.Vec d), IsNull k →
        0 ≤ k ⬝ᵥ (Rhat f y *ᵥ k)) ∧
      ∀ (B : ThermalBath) {d : ℕ} [NeZero d] (x : ℝ → Geometry.Vec d),
        (∀ s, x s 0 = s) → ∀ k : Geometry.Vec d, IsNull k → ∀ m n : ℕ, m ≤ n →
        flux f x k m n = ((d : ℝ)-2) * k 0 ^ 2 *
          ((discard hK B j t).toHistory.heat m n / B.kT) := by
  obtain ⟨t,mem,run⟩ := fixed_run hK bath i j (fun eq => different (distinct eq)) mix ab
  let payments := fun n : ℕ => vonNeumannEntropy ((localHistory hK j t).state (n+1))
  have nn (n : ℕ) : 0 ≤ payments n := by
    have h := (run n).2
    rw [discard_cost hK bath j t distinct n] at h
    exact (pos_of_mul_pos_right h bath.kT_pos.le).le
  refine ⟨t,mem,response nn,fun n => (run n).1,fun n => (run n).2,?_,?_⟩
  · intro dim _ hd y k hk
    exact convergence nn hd y hk
  intro B dim _ x hx k hk m n mn
  rw [flux_eq nn x hx hk m n mn,CorrRecordHistory.heat,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have step : (discard hK B j t).toHistory.heat l (l+1) =
      ((discard hK B j t).toHistory.proc l).heat := by simp [CorrRecordHistory.heat]
  rw [← step,discard_cost hK B j t distinct l,mul_div_cancel_left₀ _ B.kT_pos.ne']

#print axioms oscillator


/-- Later choices cannot alter the metric before their payment is complete. -/
theorem causal {w : ℕ → ℝ} (other : ∀ n, 0 ≤ w n) {N : ℕ}
    (same : ∀ n < N, q n = w n) {t : ℝ} (early : t ≤ N + 1) :
    (response pos).1 t = (response other).1 t := by
  have eq : scale q t = scale w t := by
    unfold scale
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have le : x ≤ N + 1 := hx.2.trans (max_le (by positivity) early)
    rw [finite_rate q le,finite_rate w le]
    exact Finset.sum_congr rfl fun n hn => by rw [same n (Finset.mem_range.mp hn)]
  change -Real.log (scale q t) = -Real.log (scale w t)
  rw [eq]

#print axioms causal


open Geometry
open Geometry.ConformalFRW (eta δ η_apply ev_C)

/-- Parallel coordinate rays, with tangent normalized for affine transport. -/
def beam (f : Profile) (k : Vec d) : Velocity d :=
  ConformallyFlat.rescale (lift f) (fun i => Geometry.C (k i))

theorem beam_free (f : Profile) {k : Vec d} (hk : IsNull k) (y : Vec d) :
    ev y (tangentSquare (metric f) (beam f k)) = 0 ∧
    ∀ a, ev y (acceleration (metric f) (beam f k) a) = 0 := by
  have null : ∑ i, eta i * k i * k i = 0 := by
    have h := hk.1
    simp [minkowskiForm,mulVec,dotProduct,η_apply,δ,ite_mul] at h
    convert h using 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · rw [beam,ConformallyFlat.ev_tangentSquare]
    simp only [ev_C,null,mul_zero]
  · intro a
    rw [beam,ConformallyFlat.ev_acceleration]
    simp [ev_C,D_const,null]

def affineClock (f : Profile) (t : ℝ) :=
  ∫ s in (0 : ℝ)..t, Real.exp (2 * f.1 s)

theorem clock_rate (f : Profile) (t : ℝ) :
    HasDerivAt (affineClock f) (Real.exp (2 * f.1 t)) t := by
  have hc : Continuous (fun s => Real.exp (2 * f.1 s)) :=
    Real.continuous_exp.comp (continuous_const.mul f.2.continuous)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

def ray (k : Vec d) (t : ℝ) : Vec d := t • k

theorem ray_time {k : Vec d} (unit : k 0 = 1) (t : ℝ) : ray k t 0 = t := by
  simp [ray,unit]

theorem transport (f : Profile) {k : Vec d} (unit : k 0 = 1) (t : ℝ) :
    HasDerivAt (ray k) (deriv (affineClock f) t • value (ray k t) (beam f k)) t := by
  suffices deriv (affineClock f) t • value (ray k t) (beam f k) = k by
    rw [this]
    have h := (hasDerivAt_id' t).smul_const k
    rw [one_smul] at h
    exact h
  ext i
  simp only [(clock_rate f t).deriv,Pi.smul_apply,smul_eq_mul,value,beam,
    ConformallyFlat.rescale,map_mul,ConformallyFlat.ev_eφ,ev_C,ev_lift,ray_time unit]
  rw [← mul_assoc,← Real.exp_add,show 2 * f.1 t + -2 * f.1 t = 0 by ring,Real.exp_zero,one_mul]

#print axioms beam_free
#print axioms clock_rate
#print axioms ray_time
#print axioms transport



theorem clock_strict (f : Profile) : StrictMono (affineClock f) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(clock_rate f t).deriv]
  exact Real.exp_pos _

def direction (f : Profile) (k : Vec d) (t : ℝ) := Real.exp (-f.1 t) • k

omit [NeZero d] in
theorem direction_null (f : Profile) {k : Vec d} (hk : IsNull k) (t : ℝ) :
    IsNull (direction f k t) := by
  refine ⟨?_,smul_ne_zero (Real.exp_pos _).ne' hk.2⟩
  unfold direction minkowskiForm
  have null := hk.1
  unfold minkowskiForm at null
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,null,smul_zero,smul_zero]

/-- At each event the equilibrium light bundle has the passing ray's tangent.
The bundles at successive events need not be the same bundle. -/
theorem matching (f : Profile) {k : Vec d} (hk : IsNull k) (unit : k 0 = 1) (t : ℝ) :
    value (ray k t) (ConformallyFlat.cong (lift f) (ray k t) (direction f k t)) =
      value (ray k t) (beam f k) := by
  rw [ConformallyFlat.cong_tangent _ _ (direction_null f hk t)]
  ext i
  simp only [direction,Pi.smul_apply,smul_eq_mul,value,beam,ConformallyFlat.rescale,
    map_mul,ConformallyFlat.ev_eφ,ev_C,ev_lift,ray_time unit]
  rw [← mul_assoc,← Real.exp_add,show -f.1 t + -f.1 t = -2 * f.1 t by ring]

def localArea (f : Profile) (k : Vec d) (t : ℝ) :=
  congruenceDeltaA (ConformallyFlat.congruences (lift f) (ray k t)) 1 (direction f k t)

theorem density (f : Profile) {k : Vec d} (hk : IsNull k) (t : ℝ) :
    localArea f k t * Real.exp (2 * f.1 t) = k ⬝ᵥ (Rhat f (ray k t) *ᵥ k) := by
  rw [localArea,ConformallyFlat.deltaA_from_congruence _ _ _ _ (direction_null f hk t),one_mul]
  change direction f k t ⬝ᵥ (Rhat f (ray k t) *ᵥ direction f k t) * _ = _
  rw [direction,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have cancel : Real.exp (-f.1 t) * Real.exp (-f.1 t) * Real.exp (2 * f.1 t) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show -f.1 t + -f.1 t + 2 * f.1 t = 0 by ring,Real.exp_zero]
  linear_combination (k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)) * cancel

#print axioms clock_strict
#print axioms direction_null
#print axioms matching
#print axioms density


/-- Affine integral of local equilibrium responses, weighted by transverse
length per unit coordinate separation. Only clock values in range are used. -/
def areaIntegral (f : Profile) (k : Vec d) (m n : ℕ) :=
  ∫ l in affineClock f (m + 1 : ℝ)..affineClock f (n + 1 : ℝ),
    let t := Function.invFun (affineClock f) l
    Real.exp (f.1 t) * localArea f k t

theorem affine_flux (f : Profile) {k : Vec d} (hk : IsNull k) (m n : ℕ) :
    areaIntegral f k m n = flux f (ray k) k m n := by
  unfold areaIntegral flux
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := affineClock f) (f' := fun t => Real.exp (2 * f.1 t))
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t => (clock_rate f t).continuousAt))
    (fun t _ => clock_rate f t) (fun t _ => (Real.exp_pos _).le)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply,Function.leftInverse_invFun (clock_strict f).injective t,
    mul_assoc,density f hk]

theorem area_heat (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ f : Profile,
      (∀ n : ℕ, 0 < (discard hK bath j t).toHistory.heat n (n+1)) ∧
      ∀ (B : ThermalBath) {d : ℕ} [NeZero d] (k : Vec d), IsNull k → k 0 = 1 →
        ∀ m n : ℕ, m ≤ n → areaIntegral f k m n =
          ((d : ℝ)-2) * ((discard hK B j t).toHistory.heat m n / B.kT) := by
  obtain ⟨t,mem,f,_,heat,_,eq⟩ := oscillator hK bath i j different distinct mix ab
  refine ⟨t,mem,f,heat,?_⟩
  intro B dim _ k hk unit m n mn
  rw [affine_flux f hk,eq B (ray k) (ray_time unit) k hk m n mn,unit,one_pow,mul_one]

#print axioms affine_flux
#print axioms area_heat


def width (f : Profile) (t : ℝ) := Real.exp (f.1 t)

theorem separation (f : Profile) (x v : Vec d) (hv : minkowskiForm v v = 1) :
    metricForm (metric f) x v v = width f (x 0) ^ 2 := by
  have h := ConformallyFlat.metricForm_scaled (lift f) x v v
  rw [ev_lift,hv,mul_one,Real.exp_neg,metricForm,smul_dotProduct,smul_eq_mul] at h
  rw [metricForm,metric,width]
  have nz := (Real.exp_pos (f.1 (x 0))).ne'
  field_simp at h
  exact h

/-- Transverse length velocity per affine parameter of the parallel rays. -/
def speed (f : Profile) (t : ℝ) := deriv (width f) t / deriv (affineClock f) t

theorem speed_eq (f : Profile) (t : ℝ) : speed f t = -(inverseScale f).d1.1 t := by
  have h : (inverseScale f).d1.1 t = Real.exp (-f.1 t) * (-deriv f.1 t) :=
    (f.differentiable t).hasDerivAt.neg.exp.deriv
  unfold speed width
  rw [(f.differentiable t).hasDerivAt.exp.deriv,(clock_rate f t).deriv,h,
    Real.exp_neg,two_mul,Real.exp_add]
  have nz := (Real.exp_pos (f.1 t)).ne'
  field_simp

theorem endpoints (f : Profile) {k : Vec d} (hk : IsNull k) (unit : k 0 = 1) (m n : ℕ) :
    areaIntegral f k m n = ((d : ℝ)-2) * (speed f (m + 1) - speed f (n + 1)) := by
  have atRay (t : ℝ) : Real.exp (f.1 t) * (k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)) =
      ((d : ℝ)-2) * (inverseScale f).d1.d1.1 t := by
    rw [null_Rhat _ _ hk,ray_time unit,unit,inverse_acc]
    have h : Real.exp (f.1 t) * Real.exp (-2 * f.1 t) = Real.exp (-f.1 t) := by
      rw [← Real.exp_add,show f.1 t + -2 * f.1 t = -f.1 t by ring]
    rw [← h]
    ring
  rw [affine_flux f hk,flux,speed_eq,speed_eq,neg_sub_neg]
  simp_rw [atRay]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ((inverseScale f).d1.differentiable t).hasDerivAt)
    ((inverseScale f).d1.d1.2.continuous.intervalIntegrable _ _)

#print axioms separation
#print axioms speed_eq
#print axioms endpoints


theorem speed_heat (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) (hd : 2 < d) {k : Vec d} (hk : IsNull k) (unit : k 0 = 1) :
    ∃ t ∈ Set.Ioo a b, ∃ f : Profile,
      (∀ n : ℕ, 0 < (discard hK bath j t).toHistory.heat n (n+1)) ∧
      ∀ (B : ThermalBath) (m n : ℕ), m ≤ n →
        speed f (m + 1) - speed f (n + 1) = (discard hK B j t).toHistory.heat m n / B.kT := by
  obtain ⟨t,mem,f,heat,eq⟩ := area_heat hK bath i j different distinct mix ab
  refine ⟨t,mem,f,heat,fun B m n mn => ?_⟩
  have dim : (2 : ℝ) < d := by exact_mod_cast hd
  exact mul_left_cancel₀ (sub_pos.mpr dim).ne'
    ((endpoints f hk unit m n).symm.trans (eq B k hk unit m n mn))

#print axioms speed_heat


theorem half_transition : (∫ x in (0 : ℝ)..1, Real.smoothTransition x) = 1/2 := by
  have symmetry (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1-x) = 1 := by
    unfold Real.smoothTransition
    rw [sub_sub_cancel,add_comm (expNegInvGlue (1-x)),← add_div,
      div_self (Real.smoothTransition.pos_denom x).ne']
  have hc := Real.smoothTransition.continuous
  have rev : Continuous (fun x : ℝ => Real.smoothTransition (1-x)) :=
    hc.comp (continuous_const.sub continuous_id)
  have h := intervalIntegral.integral_add (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 1) (rev.intervalIntegrable 0 1)
  simp_rw [symmetry] at h
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,
    intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

theorem pulse_weight {a b : ℝ} (ha : 0 ≤ a) (hb : a + 1 ≤ b) :
    (∫ x in (0 : ℝ)..b, Real.smoothTransition (x-a)) = b-a-1/2 := by
  have hc := Real.smoothTransition.continuous
  have left : (∫ x in (0 : ℝ)-a..0, Real.smoothTransition x) = ∫ _ in (0 : ℝ)-a..0, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact Real.smoothTransition.zero_of_nonpos hx.2
  have right : (∫ x in (1 : ℝ)..b-a, Real.smoothTransition x) = ∫ _ in (1 : ℝ)..b-a, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact Real.smoothTransition.one_of_one_le hx.1
  rw [intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable _ _),
    left,right,half_transition,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

def moment (q : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, q i * ((N : ℝ) - i - 1/2)

theorem scale_tick (q : ℕ → ℝ) (N : ℕ) :
    scale q (N + 1 : ℝ) = 1 + moment q N := by
  unfold scale moment
  congr 1
  have eq : (∫ t in (0 : ℝ)..(N + 1 : ℝ), rate q t) =
       ∫ t in (0 : ℝ)..(N + 1 : ℝ), ∑ i ∈ Finset.range N,
         q i * Real.smoothTransition (t - (i + 1 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    exact finite_rate q ht.2
  have hc (i : ℕ) : Continuous (fun t : ℝ => q i * Real.smoothTransition (t - (i + 1 : ℝ))) :=
    continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  rw [eq,intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
  rw [intervalIntegral.integral_const_mul,pulse_weight (by positivity) (by linarith)]
  ring

#print axioms half_transition
#print axioms pulse_weight
#print axioms scale_tick


/-- Area of the parallelogram from its metric Gram determinant. -/
def patch (f : Profile) (x v w : Vec d) :=
  Real.sqrt (metricForm (metric f) x v v * metricForm (metric f) x w w -
    metricForm (metric f) x v w * metricForm (metric f) x w v)

theorem orthogonal (f : Profile) (x v w : Vec d) (h : minkowskiForm v w = 0) :
    metricForm (metric f) x v w = 0 := by
  have eq := ConformallyFlat.metricForm_scaled (lift f) x v w
  rw [h,mul_zero,metricForm,smul_dotProduct,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Real.exp_pos _).ne'

theorem patch_width (f : Profile) (x v w : Vec d) (hv : minkowskiForm v v = 1)
    (hw : minkowskiForm w w = 1) (perp : minkowskiForm v w = 0) :
    patch f x v w = width f (x 0) ^ 2 := by
  rw [patch,separation f x v hv,separation f x w hw,orthogonal f x v w perp,zero_mul,
    sub_zero,← pow_two,Real.sqrt_sq (sq_nonneg _)]

theorem patch_moment {k : Vec d} (unit : k 0 = 1) (v w : Vec d) (hv : minkowskiForm v v = 1)
    (hw : minkowskiForm w w = 1) (perp : minkowskiForm v w = 0) (N : ℕ) :
    patch (response pos) (ray k (N + 1)) v w = ((1 + moment q N)⁻¹) ^ 2 := by
  rw [patch_width _ _ _ _ hv hw perp,ray_time unit,width]
  change Real.exp (-Real.log (scale q (N + 1))) ^ 2 = _
  rw [Real.exp_neg,Real.exp_log (positive pos _),scale_tick]

#print axioms orthogonal
#print axioms patch_width
#print axioms patch_moment


theorem shifted_transport (f : Profile) {k : Vec d} (unit : k 0 = 1)
    (v : Vec d) (spatial : v 0 = 0) (t : ℝ) :
    HasDerivAt (fun s => ray k s + v)
      (deriv (affineClock f) t • value (ray k t + v) (beam f k)) t := by
  have eq : value (ray k t + v) (beam f k) = value (ray k t) (beam f k) := by
    ext i
    simp only [value,beam,ConformallyFlat.rescale,map_mul,ConformallyFlat.ev_eφ,
      ev_C,ev_lift,Pi.add_apply,spatial,add_zero]
  rw [eq]
  exact (transport f unit t).add_const v

theorem delayed_speed (t : ℝ) : speed (response pos) t = -rate q t := by
  rw [speed_eq]
  change -deriv (inverseScale (response pos)).1 t = _
  rw [inverse pos,(velocity q t).deriv]

/-- At a positive cumulative rate, the remaining affine parameter within
the chart is bounded by the current width divided by that rate. -/
theorem affine_bound {s t : ℝ} (st : s < t) (hs : 0 < rate q s) :
    affineClock (response pos) t - affineClock (response pos) s <
      width (response pos) s / rate q s := by
  let f := response pos
  let g := fun x => width f x + rate q s * affineClock f x
  have diff (x : ℝ) : HasDerivAt g
      (deriv (width f) x + rate q s * deriv (affineClock f) x) x := by
    have dw : DifferentiableAt ℝ (width f) x := (f.differentiable x).hasDerivAt.exp.differentiableAt
    exact dw.hasDerivAt.add (((clock_rate f x).differentiableAt.hasDerivAt).const_mul _)
  have dg : Differentiable ℝ g := fun x => (diff x).differentiableAt
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope g st dg.continuous.continuousOn dg.differentiableOn
  have h : 0 < deriv (affineClock f) x := by rw [(clock_rate f x).deriv]; exact Real.exp_pos _
  have slope : deriv (width f) x / deriv (affineClock f) x = -rate q x := delayed_speed pos x
  have nonpos : deriv g x ≤ 0 := by
    rw [(diff x).deriv,(div_eq_iff h.ne').mp slope]
    linarith [mul_le_mul_of_nonneg_right (increasing pos hx.1.le) h.le]
  rw [eq] at nonpos
  have dec := (div_le_iff₀ (sub_pos.mpr st)).mp nonpos
  rw [zero_mul] at dec
  change width f t + rate q s * affineClock f t - (width f s + rate q s * affineClock f s) ≤ 0 at dec
  change affineClock f t - affineClock f s < width f s / rate q s
  rw [lt_div_iff₀ hs]
  have hw : 0 < width f t := Real.exp_pos _
  linarith

#print axioms shifted_transport
#print axioms delayed_speed
#print axioms affine_bound


theorem finite_clock (first : 0 < q 0) :
    BddAbove (Set.range (affineClock (response pos))) := by
  let f := response pos
  have two : rate q 2 = q 0 := by simpa [one_add_one_eq_two] using tick q 1
  refine ⟨affineClock f 2 + width f 2 / q 0,?_⟩
  rintro _ ⟨t,rfl⟩
  rcases le_or_gt t 2 with ht|ht
  · exact ((clock_strict f).monotone ht).trans (le_add_of_nonneg_right
      (div_nonneg (Real.exp_pos _).le first.le))
  · have bound := affine_bound pos ht (two.symm ▸ first)
    rw [two] at bound
    exact (sub_le_iff_le_add'.mp bound.le)

theorem area_limit (first : 0 < q 0) {k : Vec d} (unit : k 0 = 1)
    (v w : Vec d) (hv : minkowskiForm v v = 1) (hw : minkowskiForm w w = 1)
    (perp : minkowskiForm v w = 0) :
    Tendsto (fun n : ℕ => patch (response pos) (ray k (n + 1)) v w) atTop (𝓝 0) := by
  have lower : Tendsto (fun n : ℕ => 1 + q 0 * ((n : ℝ) - 0 - 1/2)) atTop atTop := by
    simp only [sub_zero]
    exact tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop first)
  have grows : Tendsto (fun n => 1 + moment q n) atTop atTop := by
    apply tendsto_atTop_mono' _ _ lower
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply add_le_add_right
    unfold moment
    have le := Finset.single_le_sum (s := Finset.range n)
      (f := fun i => q i * ((n : ℝ) - i - 1/2))
      (fun i hi => mul_nonneg (pos i) (by
        have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
        linarith)) (Finset.mem_range.mpr hn)
    simpa using le
  simp_rw [patch_moment pos unit v w hv hw perp]
  simpa using (grows.inv_tendsto_atTop.pow 2)

#print axioms finite_clock
#print axioms area_limit


/-- The area and affine extent are evaluated on the same selected discard
history, allowing degenerate sectors away from the separated pair. -/
theorem screen_history (bath : ThermalBath) (i j : ι) (sep : K i i ≠ K j j)
    (mix : K i j ≠ 0) {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ f : Profile,
      (∀ n, vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1))) ∧
      BddAbove (Set.range (affineClock f)) ∧
      ∀ (k v w : Vec 4), IsNull k → k 0 = 1 →
        minkowskiForm v v = 1 → minkowskiForm w w = 1 → minkowskiForm v w = 0 →
        (∀ N : ℕ, patch f (ray k (N + 1)) v w =
          ((1 + moment (fun n => (discard hK bath j t).toHistory.heat n (n+1) / bath.kT) N)⁻¹)^2) ∧
        Tendsto (fun n : ℕ => patch f (ray k (n + 1)) v w) atTop (𝓝 0) := by
  obtain ⟨t,mem,run⟩ := fixed_run hK bath i j sep mix ab
  let payments := fun n => (discard hK bath j t).toHistory.heat n (n+1) / bath.kT
  have paid (n : ℕ) : 0 < payments n := div_pos (run n).2 bath.kT_pos
  have nn (n : ℕ) := (paid n).le
  refine ⟨t,mem,response nn,fun n => (run n).1,finite_clock nn (paid 0),?_⟩
  intro k v w _ unit hv hw perp
  exact ⟨patch_moment nn unit v w hv hw perp,area_limit nn (paid 0) unit v w hv hw perp⟩

#print axioms screen_history


/-- A fixed finite patch cannot pay an unbounded discard bill by net area
loss at any constant nonnegative conversion factor, even in another profile. -/
theorem finite_area_limit (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ (f : Profile) (k v w : Vec 4) (σ : ℝ), 0 ≤ σ →
      ∀ᶠ n : ℕ in atTop, σ * (patch f (ray k 1) v w - patch f (ray k (n + 1)) v w) <
        (discard hK bath j t).toHistory.heat 0 n / bath.kT := by
  obtain ⟨t,mem,c,hc,bill⟩ := sustained hK bath i j different distinct mix ab
  refine ⟨t,mem,fun f k v w σ hσ => ?_⟩
  have grows : Tendsto (fun n : ℕ => (n : ℝ) * c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  filter_upwards [grows.eventually (eventually_gt_atTop
    (σ * patch f (ray k 1) v w * bath.kT))] with n hn
  rw [lt_div_iff₀ bath.kT_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hσ) bath.kT_pos.le)
    (lt_of_lt_of_le hn (bill n))

#print axioms finite_area_limit


theorem pulse_rest (i n : ℕ) :
    HasDerivAt (fun t : ℝ => Real.smoothTransition (t - (i + 1 : ℝ))) 0 (n + 1 : ℝ) := by
  let g := fun t : ℝ => Real.smoothTransition (t - (i + 1 : ℝ))
  have hd : Differentiable ℝ g :=
    (Real.smoothTransition.contDiff (n := 1) |>.differentiable (by simp)).comp
      (differentiable_id.sub_const _)
  have zero : deriv g (n + 1 : ℝ) = 0 := by
    rcases le_or_gt n i with h|h
    · have h' : (n : ℝ) ≤ i := by exact_mod_cast h
      apply IsLocalMin.deriv_eq_zero
      exact Eventually.of_forall fun t => by
        unfold g
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact Real.smoothTransition.nonneg _
    · have h' : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
      apply IsLocalMax.deriv_eq_zero
      exact Eventually.of_forall fun t => by
        unfold g
        rw [Real.smoothTransition.one_of_one_le (x := (n : ℝ)+1-(i+1 : ℝ)) (by linarith)]
        exact Real.smoothTransition.le_one _
  rw [← zero]
  exact (hd _).hasDerivAt

theorem rate_rest (q : ℕ → ℝ) (n : ℕ) : deriv (rate q) (n + 1 : ℝ) = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1))
    (fun i _ => (pulse_rest i n).const_mul (q i))
  simp only [mul_zero,Finset.sum_const_zero] at h
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  have bound : (n : ℝ) + 1 < ((n+1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  filter_upwards [gt_mem_nhds bound] with t ht
  exact finite_rate q (le_of_lt ht)

#print axioms pulse_rest
#print axioms rate_rest


/-- Four-dimensional scalar curvature at payment boundaries. -/
theorem scalar_tick (n : ℕ) (x : Vec 4) (hx : x 0 = n + 1) :
    ev x (scalarCurvature (metric (response pos))) =
      12 * (∑ i ∈ Finset.range n, q i) ^ 2 := by
  let f := response pos
  let t := (n : ℝ) + 1
  have rest : (inverseScale f).d1.d1.1 t = 0 := by
    change deriv (deriv (inverseScale (response pos)).1) t = 0
    rw [inverse pos,show deriv (scale q) = rate q from funext fun s => (velocity q s).deriv]
    exact rate_rest q n
  rw [inverse_acc] at rest
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp rest).resolve_left (Real.exp_pos _).ne')
  have vel : Real.exp (-f.1 t) * (-f.d1.1 t) = ∑ i ∈ Finset.range n, q i := by
    have h : (inverseScale f).d1.1 t = Real.exp (-f.1 t) * (-f.d1.1 t) :=
      (f.differentiable t).hasDerivAt.neg.exp.deriv
    rw [← h]
    change deriv (inverseScale (response pos)).1 t = _
    rw [inverse pos,(velocity q t).deriv]
    exact tick q n
  rw [← FrameRegion.trace_Rhat (frame f) x,← vel]
  change minkowskiTrace (Rhat f x) = _
  rw [Rhat_eq,minkowskiTrace_comb,show x 0 = t from hx]
  rw [← eq,show -2 * f.1 t = -f.1 t + -f.1 t by ring,Real.exp_add]
  norm_num
  ring

#print axioms scalar_tick


/-- A finite continuous scalar value at the affine endpoint would bound
the scalar values sampled along every sequence approaching that endpoint. -/
theorem no_continuous_value {l r : ℕ → ℝ} {L : ℝ} (clock : Tendsto l atTop (𝓝 L))
    (blow : Tendsto r atTop atTop) :
    ¬ ∃ g : ℝ → ℝ, ContinuousAt g L ∧ ∀ᶠ n in atTop, g (l n) = r n := by
  rintro ⟨g,hg,same⟩
  have small := (hg.tendsto.comp clock).eventually (gt_mem_nhds (show g L < g L + 1 by linarith))
  obtain ⟨n,eq,lt,gt⟩ := (same.and (small.and (blow.eventually (eventually_gt_atTop (g L + 1))))).exists
  change g (l n) < g L + 1 at lt
  exact (not_lt_of_ge (le_of_lt gt)) (eq ▸ lt)

theorem scalar_limit (first : 0 < q 0)
    (grows : Tendsto (fun n => ∑ i ∈ Finset.range n, q i) atTop atTop) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => affineClock (response pos) (n + 1)) atTop (𝓝 L) ∧
      ∀ k : Vec 4, k 0 = 1 →
        Tendsto (fun n : ℕ => ev (ray k (n + 1))
          (scalarCurvature (metric (response pos)))) atTop atTop := by
  have clock := tendsto_atTop_ciSup (clock_strict (response pos)).monotone (finite_clock pos first)
  have late : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨_,clock.comp late,?_⟩
  intro k unit
  simp_rw [fun n => scalar_tick pos n _ (ray_time unit _)]
  exact ((tendsto_pow_atTop (n := 2) (by decide)).comp grows).const_mul_atTop (by norm_num)

#print axioms no_continuous_value
#print axioms scalar_limit


/-- The selected run has a single geometry across baths. In four dimensions
the scalar curvature samples diverge at a finite affine parameter, precluding
any continuous scalar extension along those samples. -/
theorem oscillator_endpoint (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ (f : Profile) (L : ℝ),
      (∀ n, vonNeumannEntropy ((localHistory hK j t).state n) <
        vonNeumannEntropy ((localHistory hK j t).state (n+1))) ∧
      Tendsto (fun n : ℕ => affineClock f (n + 1)) atTop (𝓝 L) ∧
      ∀ k : Vec 4, k 0 = 1 →
        let R := fun n : ℕ => ev (ray k (n + 1)) (scalarCurvature (metric f))
        (∀ (B : ThermalBath) (n : ℕ), R n =
          12 * ((discard hK B j t).toHistory.heat 0 n / B.kT) ^ 2) ∧
        Tendsto R atTop atTop ∧
        ¬ ∃ g : ℝ → ℝ, ContinuousAt g L ∧ ∀ᶠ n : ℕ in atTop,
          g (affineClock f (n + 1)) = R n := by
  obtain ⟨t,mem,run⟩ := fixed_run hK bath i j (fun eq => different (distinct eq)) mix ab
  let payments := fun n : ℕ => vonNeumannEntropy ((localHistory hK j t).state (n+1))
  have first : 0 < payments 0 := by
    have h := (run 0).2
    rw [discard_cost hK bath j t distinct 0] at h
    exact pos_of_mul_pos_right h bath.kT_pos.le
  have lower (n : ℕ) : payments 0 ≤ payments n :=
    monotone_nat_of_le_succ (localHistory hK j t).entropy_succ_ge (Nat.succ_le_succ (Nat.zero_le n))
  have nn (n : ℕ) := first.le.trans (lower n)
  have grows : Tendsto (fun n => ∑ i ∈ Finset.range n, payments i) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_mul_const first)
    intro n
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => lower i)
  obtain ⟨L,clock,blow⟩ := scalar_limit nn first grows
  refine ⟨t,mem,response nn,L,fun n => (run n).1,clock,?_⟩
  intro k unit R
  refine ⟨?_,blow k unit,no_continuous_value clock (blow k unit)⟩
  intro B n
  have heat : (discard hK B j t).toHistory.heat 0 n / B.kT =
      ∑ i ∈ Finset.range n, payments i := by
    rw [CorrRecordHistory.heat,← Finset.range_eq_Ico,Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    have step : (discard hK B j t).toHistory.heat l (l+1) =
        ((discard hK B j t).toHistory.proc l).heat := by simp [CorrRecordHistory.heat]
    rw [← step,discard_cost hK B j t distinct l,mul_div_cancel_left₀ _ B.kT_pos.ne']
  rw [heat]
  exact scalar_tick nn n _ (ray_time unit _)

#print axioms oscillator_endpoint


/-- Exact diagnostic for the sampled curvature, with no assertion on values
between samples. A finite record alone need not cause scalar blow-up. -/
theorem bounded_samples_iff {k : Vec 4} (unit : k 0 = 1) :
    BddAbove (Set.range (fun n : ℕ => ev (ray k (n + 1))
      (scalarCurvature (metric (response pos))))) ↔
      BddAbove (Set.range (fun n : ℕ => ∑ i ∈ Finset.range n, q i)) := by
  simp_rw [fun n => scalar_tick pos n _ (ray_time unit _)]
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M + 1,?_⟩
    rintro _ ⟨n,rfl⟩
    have le : 12 * (∑ i ∈ Finset.range n, q i) ^ 2 ≤ M := hM ⟨n,rfl⟩
    nlinarith [sq_nonneg ((∑ i ∈ Finset.range n, q i) - 1),
      sq_nonneg (∑ i ∈ Finset.range n, q i)]
  · rintro ⟨M,hM⟩
    refine ⟨12 * M ^ 2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pos i)
      (hM ⟨n,rfl⟩) 2) (by norm_num)

#print axioms bounded_samples_iff


/-- Trace of the square of the mixed Ricci tensor in the orthonormal frame. -/
def ricciSquare (f : Profile) (x : Vec 4) :=
  Matrix.trace ((minkowskiMatrix 4 * Rhat f x) ^ 2)

theorem mixed_trace (a b : ℝ) :
    Matrix.trace ((minkowskiMatrix 4 * (a • minkowskiMatrix 4 + b • e00 4)) ^ 2) =
      (a-b)^2 + 3*a^2 := by
  have diag : minkowskiMatrix 4 * (a • minkowskiMatrix 4 + b • e00 4) =
      Matrix.diagonal (fun i : Fin 4 => if i = 0 then a-b else a) := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,minkowskiMatrix_mul_self]
    ext i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [minkowskiMatrix,e00,δ,sub_eq_add_neg]
      · simp [minkowskiMatrix,e00,δ,hj,Ne.symm hj]
    · by_cases hj : i = j
      · subst j
        simp [minkowskiMatrix,e00,δ,hi]
      · simp [minkowskiMatrix,e00,δ,hi,hj]
  rw [diag,pow_two,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [Fin.sum_univ_succ]
  ring

theorem square_bound (f : Profile) (x : Vec 4) :
    9 * speed f (x 0) ^ 4 ≤ ricciSquare f x := by
  have vel : (inverseScale f).d1.1 (x 0) = Real.exp (-f.1 (x 0)) * (-f.d1.1 (x 0)) :=
    (f.differentiable _).hasDerivAt.neg.exp.deriv
  rw [ricciSquare,Rhat_eq,mixed_trace,speed_eq,vel,
    show -2 * f.1 (x 0) = -f.1 (x 0) + -f.1 (x 0) by ring,Real.exp_add]
  norm_num
  have h := sq_nonneg (Real.exp (-f.1 (x 0)) ^ 2 *
    (f.d1.1 (x 0) ^ 2 + 2 * f.d1.d1.1 (x 0)))
  linear_combination 3 * h

#print axioms mixed_trace
#print axioms square_bound


/-- Matching the integrated response determines a velocity difference,
independent of how payments are distributed within each tick. -/
theorem matched_speed (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (Q : ℕ → ℝ) (matchesHeat : ∀ n, areaIntegral f k 0 n = 2 * Q n) (n : ℕ) :
    (inverseScale f).d1.1 (n + 1) = Q n + (inverseScale f).d1.1 1 := by
  have eq := matchesHeat n
  rw [endpoints f hk unit,speed_eq,speed_eq] at eq
  norm_num at eq
  linarith

theorem forced_samples (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (Q : ℕ → ℝ) (matchesHeat : ∀ n, areaIntegral f k 0 n = 2 * Q n)
    (unbounded : Tendsto Q atTop atTop) :
    Tendsto (fun n : ℕ => ricciSquare f (ray k (n + 1))) atTop atTop := by
  have large := tendsto_atTop_add_const_right _ ((inverseScale f).d1.1 1) unbounded
  have limit := ((tendsto_pow_atTop (n := 4) (by decide)).comp large).const_mul_atTop
    (show (0 : ℝ) < 9 by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) limit
  have h := square_bound f (ray k (n + 1))
  rw [ray_time unit,speed_eq,matched_speed f hk unit Q matchesHeat,show ∀ x : ℝ, (-x)^4 = x^4 by intro x; ring] at h
  exact h

theorem speed_monotone (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (converges : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)) :
    Monotone (inverseScale f).d1.1 := by
  apply monotone_of_deriv_nonneg (inverseScale f).d1.differentiable
  intro t
  change 0 ≤ (inverseScale f).d1.d1.1 t
  rw [inverse_acc]
  have h := converges t
  rw [null_Rhat _ _ hk,ray_time unit,unit,one_pow,mul_one] at h
  exact mul_nonneg (Real.exp_pos _).le (nonneg_of_mul_nonneg_right h (by norm_num; positivity))

#print axioms matched_speed
#print axioms forced_samples
#print axioms speed_monotone


theorem clock_ceiling (f : Profile) (grows : Tendsto (inverseScale f).d1.1 atTop atTop) :
    BddAbove (Set.range (affineClock f)) := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (grows.eventually (eventually_ge_atTop 1))
  let g := fun t => width f t + affineClock f t
  have diff (x : ℝ) : HasDerivAt g
      (deriv (width f) x + deriv (affineClock f) x) x := by
    have dw : DifferentiableAt ℝ (width f) x := (f.differentiable x).hasDerivAt.exp.differentiableAt
    exact dw.hasDerivAt.add (clock_rate f x).differentiableAt.hasDerivAt
  have dg : Differentiable ℝ g := fun x => (diff x).differentiableAt
  have le (t : ℝ) : affineClock f t ≤ g t := le_add_of_nonneg_left (Real.exp_pos _).le
  refine ⟨g s,?_⟩
  rintro _ ⟨t,rfl⟩
  rcases le_or_gt t s with h|h
  · exact ((clock_strict f).monotone h).trans (le s)
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope g h dg.continuous.continuousOn dg.differentiableOn
  have slope : speed f x ≤ -1 := by rw [speed_eq]; exact neg_le_neg (hs x hx.1.le)
  have posClock : 0 < deriv (affineClock f) x := by rw [(clock_rate f x).deriv]; exact Real.exp_pos _
  have nonpos : deriv g x ≤ 0 := by
    rw [(diff x).deriv]
    linarith [(div_le_iff₀ posClock).mp slope]
  rw [eq,div_le_iff₀ (sub_pos.mpr h),zero_mul] at nonpos
  exact (le t).trans (sub_nonpos.mp nonpos)

#print axioms clock_ceiling


/-- With null convergence, any interpolation matching the integrated
payments has divergent Ricci contraction along the whole future ray. -/
theorem forced_endpoint (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (Q : ℕ → ℝ) (matchesHeat : ∀ n, areaIntegral f k 0 n = 2 * Q n)
    (unbounded : Tendsto Q atTop atTop)
    (converges : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  have large := tendsto_atTop_add_const_right _ ((inverseScale f).d1.1 1) unbounded
  have grows : Tendsto (inverseScale f).d1.1 atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩ := (large.eventually (eventually_ge_atTop b)).exists
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with t ht
    apply le_trans _ (speed_monotone f hk unit converges ht)
    rw [matched_speed f hk unit Q matchesHeat]
    exact hn
  refine ⟨⟨_,tendsto_atTop_ciSup (clock_strict f).monotone (clock_ceiling f grows)⟩,?_⟩
  have limit := ((tendsto_pow_atTop (n := 4) (by decide)).comp grows).const_mul_atTop
    (show (0 : ℝ) < 9 by norm_num)
  refine tendsto_atTop_mono (fun t => ?_) limit
  have h := square_bound f (ray k t)
  rw [ray_time unit,speed_eq,show ∀ x : ℝ, (-x)^4 = x^4 by intro x; ring] at h
  exact h

theorem discard_obstruction (bath : ThermalBath) (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ (f : Profile) (k : Vec 4), IsNull k → k 0 = 1 →
      (∀ n, areaIntegral f k 0 n =
        2 * ((discard hK bath j t).toHistory.heat 0 n / bath.kT)) →
      Tendsto (fun n : ℕ => ricciSquare f (ray k (n + 1))) atTop atTop ∧
      ((∀ s, 0 ≤ k ⬝ᵥ (Rhat f (ray k s) *ᵥ k)) →
        (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun s => ricciSquare f (ray k s)) atTop atTop) := by
  obtain ⟨t,mem,c,hc,bill⟩ := sustained hK bath i j different distinct mix ab
  refine ⟨t,mem,fun f k hk unit eq => ?_⟩
  let Q := fun n => (discard hK bath j t).toHistory.heat 0 n / bath.kT
  have grows : Tendsto Q atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hc bath.kT_pos))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bill n) bath.kT_pos.le
  exact ⟨forced_samples f hk unit Q eq grows,forced_endpoint f hk unit Q eq grows⟩

#print axioms forced_endpoint
#print axioms discard_obstruction


/-- Adding a smooth ripple to inverse scale preserves both scale and
velocity at the tick boundaries. No null convergence is assumed here. -/
def ripple (t : ℝ) := Real.sin (Real.pi * t) ^ 2

theorem smooth_ripple : ContDiff ℝ ∞ ripple :=
  ((contDiff_const.mul contDiff_id).sin).pow 2

theorem ripple_rest (n : ℕ) : ripple (n + 1) = 0 ∧ deriv ripple (n + 1) = 0 := by
  have zero : ripple (n + 1) = 0 := by
    have h := Real.sin_nat_mul_pi (n+1)
    push_cast at h
    rw [ripple,mul_comm,h]
    norm_num
  refine ⟨zero,IsLocalMin.deriv_eq_zero ?_⟩
  exact Eventually.of_forall fun t => zero.trans_le (sq_nonneg _)

theorem ambiguous (f : Profile) :
    ∃ g : Profile, g.1 (3/2) ≠ f.1 (3/2) ∧
      (∀ n : ℕ, g.1 (n + 1) = f.1 (n + 1)) ∧
      ∀ (k : Vec 4), IsNull k → k 0 = 1 →
        ∀ m n, areaIntegral g k m n = areaIntegral f k m n := by
  let u := (inverseScale f).1
  have posU (t : ℝ) : 0 < u t := Real.exp_pos _
  have ok (t : ℝ) : 0 < u t + ripple t :=
    add_pos_of_pos_of_nonneg (posU t) (sq_nonneg _)
  let g : Profile := ⟨fun t => -Real.log (u t + ripple t),
    (((inverseScale f).2.add smooth_ripple).log (fun t => (ok t).ne')).neg⟩
  have inv : (inverseScale g).1 = fun t => u t + ripple t := by
    funext t
    change Real.exp (- -Real.log (u t + ripple t)) = _
    rw [neg_neg,Real.exp_log (ok t)]
  have same (n : ℕ) : speed g (n + 1) = speed f (n + 1) := by
    rw [speed_eq,speed_eq]
    change -deriv (inverseScale g).1 (n + 1) = -deriv u (n + 1)
    rw [inv,deriv_fun_add ((inverseScale f).differentiable _)
      (smooth_ripple.differentiable (by simp) _),(ripple_rest n).2,add_zero]
  refine ⟨g,?_,?_,?_⟩
  · intro eq
    have h := congrFun inv (3/2)
    change Real.exp (-g.1 (3/2)) = _ at h
    rw [eq,ripple,show Real.pi * (3/2) = Real.pi / 2 + Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two,neg_one_sq] at h
    change u (3/2) = u (3/2) + 1 at h
    linarith
  · intro n
    change -Real.log (Real.exp (-f.1 (n + 1)) + ripple (n + 1)) = _
    rw [(ripple_rest n).1,add_zero,Real.log_exp,neg_neg]
  · intro k hk unit m n
    rw [endpoints g hk unit,endpoints f hk unit,same,same]

#print axioms smooth_ripple
#print axioms ripple_rest
#print axioms ambiguous


namespace Tape

/-- N cells, initially blank. The policy writes the first L labels,
up to the physical capacity, then leaves the cells untouched. -/
def write (N L n : ℕ) (m : Fin N → β) (b : β) : Fin N → β :=
  fun i => if i.val = n ∧ n < L then b else m i

def record (G : QuantumHistory ι β) (B : ThermalBath) (blank : β) (N L : ℕ) :
    QuantumCutRecord B ι β (Fin N → β) where
  hist := G
  init := ProbDist.pointMass (fun _ => blank)
  u := write N L
  slot := blank
  proc n := tightProcess B
    (G.recJoint (ProbDist.pointMass (fun _ => blank)) (write N L) n)
    ((G.recLaw (ProbDist.pointMass (fun _ => blank)) (write N L) (n+1)).prod
      (ProbDist.pointMass blank))
  initial_eq _ := rfl
  final_eq _ := rfl

variable (G : QuantumHistory ι β) (B : ThermalBath) (blank : β) (N L : ℕ)

omit [Fintype β] [DecidableEq β] in
theorem untouched (n : ℕ) (m : Fin N → β) (b : Fin n → β) (i : Fin N)
    (late : n ≤ i.val ∨ L ≤ i.val) :
    cutMemAt (write N L) n m b i = m i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutMemAt_succ,write,ite_eq_right (by omega)]
    exact ih _ (by omega)

theorem fresh (n : ℕ) (p : (Fin N → β) × β)
    (hp : 0 < (G.recJoint (ProbDist.pointMass (fun _ => blank)) (write N L) n).prob p)
    (i : Fin N) (late : n ≤ i.val ∨ L ≤ i.val) : p.1 i = blank := by
  by_contra ne
  apply hp.ne'
  rw [QuantumHistory.recJoint,pushDist_prob]
  apply Finset.sum_eq_zero
  intro z hz
  have eq := (Finset.mem_filter.mp hz).2
  have h : z.1 ≠ (fun _ => blank) := by
    intro same
    apply ne
    rw [← eq]
    exact (untouched N L n z.1 (Fin.init z.2) i late).trans (congrFun same i)
  simp [ProbDist.prod,ProbDist.pointMass,h]

#print axioms untouched
#print axioms fresh


theorem saved (n : ℕ) (fits : n < N) (active : n < L) :
    ((record G B blank N L).toHistory.proc n).heat = 0 := by
  let ν : ProbDist (Fin N → β) := ProbDist.pointMass (fun _ => blank)
  change B.kT * (shannonEntropy (G.recJoint ν (write N L) n) -
    shannonEntropy ((G.recLaw ν (write N L) (n+1)).prod (ProbDist.pointMass blank))) = 0
  rw [shannonEntropy_prod,shannonEntropy_pointMass,add_zero,G.recLaw_succ]
  suffices eq : shannonEntropy (pushDist (fun p : (Fin N → β) × β => write N L n p.1 p.2)
      (G.recJoint ν (write N L) n)) = shannonEntropy (G.recJoint ν (write N L) n) by
    rw [eq,sub_self,mul_zero]
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  intro p hp z hz same
  apply Prod.ext
  · funext i
    by_cases h : i.val = n
    · exact (fresh G blank N L n p hp i (Or.inl h.ge)).trans
        (fresh G blank N L n z hz i (Or.inl h.ge)).symm
    · simpa [write,h] using congrFun same i
  · simpa [write,active] using congrFun same ⟨n,fits⟩

theorem free {m n : ℕ} (fits : n ≤ N) (active : n ≤ L) :
    (record G B blank N L).toHistory.heat m n = 0 :=
  Finset.sum_eq_zero fun i hi => saved G B blank N L i
    ((Finset.mem_Ico.mp hi).2.trans_le fits) ((Finset.mem_Ico.mp hi).2.trans_le active)

theorem idle (n : ℕ) :
    (record G B blank N 0).toHistory.record n = ProbDist.pointMass (fun _ => blank) := by
  rw [QuantumCutRecord.toHistory_record]
  change G.recLaw (ProbDist.pointMass (fun _ => blank)) (write N 0) n = _
  induction n with
  | zero => rw [G.recLaw_zero]
  | succ n ih =>
    rw [G.recLaw_succ]
    have eq : (fun p : (Fin N → β) × β => write N 0 n p.1 p.2) = Prod.fst := by
      funext p i
      simp [write]
    rw [eq]
    exact (G.fstDist_recJoint _ _ n).trans ih

#print axioms saved
#print axioms free
#print axioms idle


theorem idle_cost (n : ℕ) :
    ((record G B blank N 0).toHistory.proc n).heat =
      B.kT * shannonEntropy (blockDist (G.blk n) (G.pre n)) := by
  let ν : ProbDist (Fin N → β) := ProbDist.pointMass (fun _ => blank)
  let J := G.recJoint ν (write N 0) n
  have eq : shannonEntropy (sndDist J) = shannonEntropy J := by
    apply (shannonEntropy_push_eq_iff_injOn Prod.snd J).mpr
    intro p hp z hz same
    refine Prod.ext ?_ same
    funext i
    exact (fresh G blank N 0 n p hp i (Or.inr (Nat.zero_le _))).trans
      (fresh G blank N 0 n z hz i (Or.inr (Nat.zero_le _))).symm
  have unchanged : G.recLaw ν (write N 0) (n+1) = ProbDist.pointMass (fun _ => blank) := by
    have h := idle G B blank N (n+1)
    rw [QuantumCutRecord.toHistory_record] at h
    exact h
  change B.kT * (shannonEntropy J -
    shannonEntropy ((G.recLaw ν (write N 0) (n+1)).prod (ProbDist.pointMass blank))) = _
  rw [unchanged,shannonEntropy_prod,shannonEntropy_pointMass,shannonEntropy_pointMass,
    add_zero,sub_zero,← eq]
  rw [show sndDist J = _ from G.sndDist_recJoint ν (write N 0) n]

theorem idle_discard (j : ι) (t : ℝ) (m n : ℕ) :
    (record (localHistory hK j t) B j N 0).toHistory.heat m n =
      (discard hK B j t).toHistory.heat m n := by
  let H := localHistory hK j t
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [idle_cost]
  let ν := ProbDist.pointMass ()
  let u := fun (_ : ℕ) (_ : Unit) (_ : ι) => ()
  let J := H.recJoint ν u l
  have eq : shannonEntropy (sndDist J) = shannonEntropy J :=
    (shannonEntropy_push_eq_iff_injOn Prod.snd _).mpr
      (fun _ _ _ _ h => Prod.ext (Subsingleton.elim _ _) h)
  have point : H.recLaw ν u (l+1) = ProbDist.pointMass () := by
    ext x
    simpa [ProbDist.pointMass] using (H.recLaw ν u (l+1)).sum_eq_one
  change _ = B.kT * (shannonEntropy J -
    shannonEntropy ((H.recLaw ν u (l+1)).prod (ProbDist.pointMass j)))
  rw [point,shannonEntropy_prod,shannonEntropy_pointMass,shannonEntropy_pointMass,
    add_zero,sub_zero,← eq,show sndDist J = _ from H.sndDist_recJoint ν u l]

#print axioms idle_cost
#print axioms idle_discard


theorem memory_gain {m n : ℕ} (mn : m ≤ n) (fits : n ≤ N)
    (gain : vonNeumannEntropy (G.state m) < vonNeumannEntropy (G.state n)) :
    shannonEntropy ((record G B blank N N).toHistory.record m) <
      shannonEntropy ((record G B blank N N).toHistory.record n) := by
  have bound := (record G B blank N N).quantum_clausius_stretch mn
  rw [free G B blank N N fits fits] at bound
  have le := nonpos_of_mul_nonpos_right bound B.kT_pos
  change vonNeumannEntropy (G.state n) - vonNeumannEntropy (G.state m) - _ ≤ 0 at le
  linarith

/-- Two recorders start with the same finite memory and receive the same
quantum sequence. Across any prescribed finite depth, the choice of whether
to retain the labels changes both the heat and the memory entropy. -/
theorem policy_split (i j : ι) (sep : K i i ≠ K j j) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ N : ℕ,
      let H := localHistory hK j t
      let S := record H B j N N
      let E := record H B j N 0
      S.hist = E.hist ∧ S.init = E.init ∧
      ∀ n < N, vonNeumannEntropy (H.state n) < vonNeumannEntropy (H.state (n+1)) ∧
        S.toHistory.heat n (n+1) = 0 ∧
        shannonEntropy (S.toHistory.record n) < shannonEntropy (S.toHistory.record (n+1)) ∧
        0 < E.toHistory.heat n (n+1) := by
  obtain ⟨t,mem,run⟩ := fixed_run hK B i j sep mix ab
  refine ⟨t,mem,fun n => ⟨rfl,rfl,?_⟩⟩
  intro l hl
  refine ⟨(run l).1,free _ _ _ _ _ hl hl,memory_gain _ _ _ _ (Nat.le_succ _) hl (run l).1,?_⟩
  rw [idle_discard]
  exact (run l).2

/-- Any common prediction of the integrated affine response has a linear
worst-case error on these two policies, even if fitted anew at every N. -/
theorem area_mismatch (i j : ι) (different : i ≠ j)
    (distinct : Function.Injective (fun i => K i i)) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (f : Profile) (k : Vec 4),
      let H := localHistory hK j t
      let error := fun L => |areaIntegral f k 0 N -
        2 * ((record H B j N L).toHistory.heat 0 N / B.kT)|
      (N : ℝ) * c ≤ max (error N) (error 0) := by
  obtain ⟨t,mem,c,hc,bill⟩ := sustained hK B i j different distinct mix ab
  refine ⟨t,mem,c / B.kT,div_pos hc B.kT_pos,?_⟩
  intro n f k H error
  have le : (n : ℝ) * (c / B.kT) ≤ (discard hK B j t).toHistory.heat 0 n / B.kT := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bill n) B.kT_pos.le
  dsimp only [error,H]
  rw [free _ _ _ _ _ le_rfl le_rfl,idle_discard,zero_div,mul_zero,sub_zero]
  rcases le_total ((n : ℝ) * (c / B.kT)) (areaIntegral f k 0 n) with h|h
  · exact le_max_of_le_left (h.trans (le_abs_self _))
  · apply le_max_of_le_right
    apply le_trans _ (neg_le_abs _)
    linarith

#print axioms memory_gain
#print axioms policy_split
#print axioms area_mismatch


/-- Clear all cells together without side information, in the same tight
process model used for the individual reads. -/
def clear (n : ℕ) :=
  tightProcess B ((record G B blank N N).toHistory.record n)
    (ProbDist.pointMass (fun _ : Fin N => blank))

def overlap (n : ℕ) :=
  let J := G.recJoint (ProbDist.pointMass (fun _ => blank)) (write N N) n
  shannonEntropy (fstDist J) + shannonEntropy (sndDist J) - shannonEntropy J

theorem overlap_nonneg (n : ℕ) : 0 ≤ overlap G blank N n :=
  sub_nonneg.mpr (shannonEntropy_le_add_marginals _)

theorem clear_eq (n : ℕ) : (clear G B blank N n).heat =
    B.kT * shannonEntropy (G.recLaw (ProbDist.pointMass (fun _ => blank)) (write N N) n) := by
  unfold clear tightProcess
  simp only [QuantumCutRecord.toHistory_record,shannonEntropy_pointMass,sub_zero]
  rfl

theorem clearing_balance {n : ℕ} (fits : n ≤ N) :
    (record G B blank N 0).toHistory.heat 0 n = (clear G B blank N n).heat +
      B.kT * ∑ i ∈ Finset.range n, overlap G blank N i := by
  rw [clear_eq,CorrRecordHistory.heat,← Finset.range_eq_Ico]
  induction n with
  | zero => simp [G.recLaw_zero,shannonEntropy_pointMass]
  | succ n ih =>
    let ν : ProbDist (Fin N → β) := ProbDist.pointMass (fun _ => blank)
    have paid := saved G B blank N N n fits fits
    change B.kT * (shannonEntropy (G.recJoint ν (write N N) n) -
      shannonEntropy ((G.recLaw ν (write N N) (n+1)).prod (ProbDist.pointMass blank))) = 0 at paid
    rw [shannonEntropy_prod,shannonEntropy_pointMass,add_zero] at paid
    have same := sub_eq_zero.mp ((mul_eq_zero.mp paid).resolve_left B.kT_pos.ne')
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih (Nat.le_of_succ_le fits),idle_cost]
    simp only [overlap,G.fstDist_recJoint,G.sndDist_recJoint]
    unfold ν at same
    rw [same]
    ring

#print axioms overlap_nonneg
#print axioms clear_eq
#print axioms clearing_balance


/-- Net entropy exported to the bath or retained in memory, in nats. -/
def budget {M : Type*} [Fintype M] [DecidableEq M] {bath : ThermalBath}
    (R : QuantumCutRecord bath ι β M) (m n : ℕ) :=
  R.toHistory.heat m n / bath.kT +
    (shannonEntropy (R.toHistory.record n) - shannonEntropy (R.toHistory.record m))

def information (m n : ℕ) :=
  shannonEntropy (G.seqDist n) - shannonEntropy (G.seqDist m)

theorem required {M : Type*} [Fintype M] [DecidableEq M]
    (R : QuantumCutRecord B ι β M) (same : R.hist = G) {m n : ℕ} (mn : m ≤ n) :
    information G m n ≤ budget R m n := by
  have bound := R.heat_ge_outcomes mn
  rw [same] at bound
  unfold budget information
  rw [← sub_le_iff_le_add,le_div_iff₀ B.kT_pos,mul_comm]
  exact bound

theorem attained {n : ℕ} (fits : n ≤ N) :
    shannonEntropy ((record G B blank N N).toHistory.record n) =
      shannonEntropy (G.seqDist n) := by
  apply le_antisymm
  · rw [QuantumCutRecord.toHistory_record]
    change shannonEntropy (G.recLaw (ProbDist.pointMass (fun _ => blank)) (write N N) n) ≤ _
    unfold QuantumHistory.recLaw
    refine (shannonEntropy_push_le _ _).trans ?_
    rw [shannonEntropy_prod,shannonEntropy_pointMass,zero_add]
  · have h := required G B (record G B blank N N) rfl (Nat.zero_le n)
    have init : (record G B blank N N).toHistory.record 0 =
        ProbDist.pointMass (fun _ => blank) := by
      rw [QuantumCutRecord.toHistory_record,QuantumHistory.recLaw_zero]
      rfl
    rw [information,budget,free G B blank N N fits fits,init,shannonEntropy_pointMass,
      G.seqDist_eq_sum 0] at h
    simpa using h

theorem optimal {m n : ℕ} (mn : m ≤ n) (fits : n ≤ N) :
    budget (record G B blank N N) m n = information G m n := by
  rw [budget,free G B blank N N fits fits,attained G B blank N fits,
    attained G B blank N (mn.trans fits),zero_div,zero_add,information]

#print axioms required
#print axioms attained
#print axioms optimal


theorem batch_cost {n : ℕ} (fits : n ≤ N) :
    (clear G B blank N n).heat / B.kT = shannonEntropy (G.seqDist n) := by
  rw [clear_eq,mul_div_cancel_left₀ _ B.kT_pos.ne']
  have h := attained G B blank N fits
  rw [QuantumCutRecord.toHistory_record] at h
  exact h

theorem discard_excess {n : ℕ} (fits : n ≤ N) :
    budget (record G B blank N 0) 0 n = information G 0 n +
      ∑ i ∈ Finset.range n, overlap G blank N i := by
  rw [budget,idle,idle,sub_self,add_zero,clearing_balance G B blank N fits,
    add_div,batch_cost G B blank N fits,mul_div_cancel_left₀ _ B.kT_pos.ne',
    information,G.seqDist_eq_sum 0]
  simp

/-- A recorder attains the minimum exactly when there is no excess heat
and its current memory is as predictive as the full past at every step. -/
theorem optimal_iff {M : Type*} [Fintype M] [DecidableEq M]
    (R : QuantumCutRecord B ι β M) (same : R.hist = G) {m n : ℕ} (mn : m ≤ n) :
    budget R m n = information G m n ↔
      budget R m n = R.toHistory.condInfo m n ∧
      ∀ i ∈ Finset.Ico m n, condEntropy (G.seqJoint i) =
        condEntropy (G.recJoint R.init R.u i) := by
  have lower : R.toHistory.condInfo m n ≤ budget R m n := by
    unfold budget
    rw [← sub_le_iff_le_add,le_div_iff₀ B.kT_pos,mul_comm]
    exact R.toHistory.heat_ge mn
  subst G
  have step := fun i (_ : i ∈ Finset.Ico m n) =>
    R.hist.condEntropy_seqJoint_le_recJoint R.init R.u i
  have eq : information R.hist m n = R.toHistory.condInfo m n ↔
      ∀ i ∈ Finset.Ico m n, condEntropy (R.hist.seqJoint i) =
        condEntropy (R.hist.recJoint R.init R.u i) := by
    rw [information,← (R.hist.entropy_stretch_le mn).2]
    exact Finset.sum_eq_sum_iff_of_le step
  have le : information R.hist m n ≤ R.toHistory.condInfo m n := by
    rw [information,← (R.hist.entropy_stretch_le mn).2]
    exact Finset.sum_le_sum step
  rw [← eq]
  exact ⟨fun h => ⟨le_antisymm (h.trans_le le) lower,le_antisymm le (lower.trans_eq h)⟩,
    fun h => h.1.trans h.2.symm⟩

#print axioms batch_cost
#print axioms discard_excess
#print axioms optimal_iff


/-- The possible budgets on N cells include all policies on that space,
with arbitrary initial distributions and admissible processes. -/
def costs (m n : ℕ) : Set ℝ :=
  {z | ∃ R : QuantumCutRecord B ι β (Fin N → β), R.hist = G ∧ budget R m n = z}

include blank in
theorem least {m n : ℕ} (mn : m ≤ n) (fits : n ≤ N) :
    IsLeast (costs G B N m n) (information G m n) := by
  refine ⟨⟨record G B blank N N,rfl,optimal G B blank N mn fits⟩,?_⟩
  rintro _ ⟨R,same,rfl⟩
  exact required G B R same mn

/-- Feed the conditional entropy of each new label into the existing
delayed metric. This choice uses only the quantum history. -/
def outcomeProfile : Profile :=
  response (fun i => condEntropy_nonneg (G.seqJoint i))

theorem outcomeProfile_area {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    {m n : ℕ} (mn : m ≤ n) :
    areaIntegral (outcomeProfile G) k m n / 2 = information G m n := by
  rw [affine_flux _ hk,outcomeProfile,flux_eq _ _ (ray_time unit) hk m n mn,
    (G.entropy_stretch_le mn).2,unit,information]
  norm_num

include blank in
theorem outcomeProfile_least {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    {m n : ℕ} (mn : m ≤ n) (fits : n ≤ N) :
    IsLeast (costs G B N m n) (areaIntegral (outcomeProfile G) k m n / 2) := by
  rw [outcomeProfile_area G hk unit mn]
  exact least G B blank N mn fits

theorem outcomeProfile_bounds {M : Type*} [Fintype M] [DecidableEq M]
    (R : QuantumCutRecord B ι β M) (same : R.hist = G)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) {m n : ℕ} (mn : m ≤ n) :
    vonNeumannEntropy (G.state n) - vonNeumannEntropy (G.state m) ≤
      areaIntegral (outcomeProfile G) k m n / 2 ∧
    areaIntegral (outcomeProfile G) k m n / 2 ≤ budget R m n := by
  rw [outcomeProfile_area G hk unit mn]
  exact ⟨(G.entropy_stretch_le mn).1.trans_eq (G.entropy_stretch_le mn).2,
    required G B R same mn⟩

#print axioms least
#print axioms outcomeProfile_area
#print axioms outcomeProfile_least
#print axioms outcomeProfile_bounds


include blank in
/-- A minimum-budget postulate fixes the boundary velocities up to the
initial velocity. This equivalence has no interpolation hypothesis. -/
theorem least_iff_speed (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ n : ℕ, IsLeast (costs G B n 0 n) (areaIntegral f k 0 n / 2)) ↔
      ∀ n : ℕ, speed f (n + 1) = speed f 1 - shannonEntropy (G.seqDist n) := by
  have eq (n : ℕ) : information G 0 n = shannonEntropy (G.seqDist n) := by
    simp [information,G.seqDist_eq_sum 0]
  have area (n : ℕ) : areaIntegral f k 0 n / 2 = speed f 1 - speed f (n+1) := by
    rw [endpoints f hk unit]
    norm_num
  constructor
  · intro h n
    have e := (h n).unique (least G B blank n (Nat.zero_le n) le_rfl)
    rw [eq,area] at e
    linarith
  · intro h n
    rw [area,h,sub_sub_cancel,← eq]
    exact least G B blank n (Nat.zero_le n) le_rfl

#print axioms least_iff_speed


theorem capacity_bound {M : Type*} [Fintype M] [DecidableEq M]
    (R : QuantumCutRecord B ι β M) (same : R.hist = G)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) {m n : ℕ} (mn : m ≤ n) :
    areaIntegral (outcomeProfile G) k m n / 2 - Real.log (Fintype.card M : ℝ) ≤
      R.toHistory.heat m n / B.kT := by
  have bound := (outcomeProfile_bounds G B R same hk unit mn).2
  unfold budget at bound
  linarith [shannonEntropy_nonneg (R.toHistory.record m),
    shannonEntropy_le_log_card (R.toHistory.record n)]

/-- One interval works for every finite window, including repeated
diagonal labels outside the separated pair. The geometry is independent
of both the bath and the choice of recorder. -/
theorem oscillator_minimum (i j : ι) (sep : K i i ≠ K j j) (mix : K i j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ (k : Vec 4), IsNull k → k 0 = 1 →
      let H := localHistory hK j t
      let f := outcomeProfile H
      (∀ s, 0 ≤ k ⬝ᵥ (Rhat f (ray k s) *ᵥ k)) ∧
      ∀ (m n : ℕ), m < n →
        0 < areaIntegral f k m n ∧
        ∀ bath : ThermalBath, IsLeast (costs H bath n m n) (areaIntegral f k m n / 2) := by
  obtain ⟨bad,count,all⟩ := fixed_ticks hK i j sep mix
  have miss : ¬ Set.Ioo a b ⊆ bad := fun h =>
    ab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨t,mem,good⟩ := Set.not_subset.mp miss
  refine ⟨t,mem,fun k hk unit => ?_⟩
  intro H f
  refine ⟨fun s => convergence _ (by decide) _ hk,?_⟩
  intro m n mn
  refine ⟨?_,fun bath => outcomeProfile_least H bath j n hk unit mn.le le_rfl⟩
  have inc : StrictMono (fun l => vonNeumannEntropy (H.state l)) :=
    strictMono_nat_of_lt_succ (all t good)
  have lower := (H.entropy_stretch_le mn.le).1.trans_eq (H.entropy_stretch_le mn.le).2
  have h : 0 < areaIntegral f k m n / 2 := by
    rw [show f = outcomeProfile H from rfl,outcomeProfile_area H hk unit mn.le]
    exact lt_of_lt_of_le (sub_pos.mpr (inc mn)) lower
  linarith

#print axioms capacity_bound
#print axioms oscillator_minimum


section Latest

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A statistic preserving the entire conditional law also preserves
the conditional entropy, including when some branches have zero mass. -/
theorem sufficient (J : ProbDist (A × β)) (s : A → β) (P : β → ProbDist β)
    (law : ∀ a b, J.prob (a,b) = (fstDist J).prob a * (P (s a)).prob b) :
    condEntropy (pushDist (fun x => (s x.1,x.2)) J) = condEntropy J := by
  have grouped (i b : β) : (pushDist (fun x => (s x.1,x.2)) J).prob (i,b) =
      (fstDist (pushDist (fun x => (s x.1,x.2)) J)).prob i * (P i).prob b := by
    rw [fstDist_push_map_fst,pushDist_prob,pushDist_prob,Finset.sum_filter,
      Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : s a = i
    · simp [h,law]
    · simp [h]
  rw [condEntropy_eq_sum_of_cond _ P grouped,condEntropy_eq_sum_of_cond J (fun a => P (s a)) law,
    fstDist_push_map_fst,sum_pushDist_mul]

def latest (blank : β) : (n : ℕ) → (Fin n → β) → β
  | 0, _ => blank
  | n+1, b => b (Fin.last n)

def overwrite (_ : ℕ) (_ b : β) := b

def rolling : QuantumCutRecord B ι β β where
  hist := G
  init := ProbDist.pointMass blank
  u := overwrite
  slot := blank
  proc n := tightProcess B
    (G.recJoint (ProbDist.pointMass blank) overwrite n)
    ((G.recLaw (ProbDist.pointMass blank) overwrite (n+1)).prod (ProbDist.pointMass blank))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem rolling_joint (n : ℕ) :
    G.recJoint (ProbDist.pointMass blank) overwrite n =
      pushDist (fun x => (latest blank n x.1,x.2)) (G.seqJoint n) := by
  unfold QuantumHistory.recJoint QuantumHistory.seqJoint
  rw [pushDist_pushDist]
  ext p
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,pushDist_prob,Finset.sum_filter]
  rw [Finset.sum_eq_single blank]
  · cases n <;> simp [cutMemAt,overwrite,latest,ProbDist.prod,ProbDist.pointMass]
    rfl
  · intro a _ h
    simp [ProbDist.prod,ProbDist.pointMass,h]
  · simp

#print axioms sufficient
#print axioms rolling_joint

theorem branch_support (n : ℕ) (b : Fin (n+1) → β)
    (live : (G.seqDist (n+1)).prob b ≠ 0) (i j : ι)
    (miss : G.blk n i ≠ b (Fin.last n) ∨ G.blk n j ≠ b (Fin.last n)) :
    (G.branch (n+1) b).mat i j = 0 := by
  rw [G.branch_mat_of_ne live,Matrix.smul_apply]
  suffices zero : G.branchOp (n+1) b i j = 0 by rw [zero,smul_zero]
  let P := blockProj (G.blk n) (b (Fin.last n))
  let V := G.U n * G.seqOp n (Fin.init b)
  have eq : G.branchOp (n+1) b = P * (V * G.ρ₀.mat * Vᴴ) * P := by
    unfold QuantumHistory.branchOp P V
    simp only [QuantumHistory.seqOp,Matrix.conjTranspose_mul,blockProj_conjTranspose,Matrix.mul_assoc]
  rw [eq]
  unfold P blockProj
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases miss with h|h <;> simp [h]

theorem resolved [Nonempty ι] (n : ℕ) (inj : Function.Injective (G.blk n))
    (b : Fin (n+1) → β) (live : (G.seqDist (n+1)).prob b ≠ 0) :
    G.branch (n+1) b = basisState (Function.invFun (G.blk n) (b (Fin.last n))) := by
  let a := Function.invFun (G.blk n) (b (Fin.last n))
  let ρ := G.branch (n+1) b
  have miss (i : ι) (h : i ≠ a) : G.blk n i ≠ b (Fin.last n) := by
    intro eq
    exact h ((Function.leftInverse_invFun inj i).symm.trans (congrArg _ eq))
  have diag : ρ.mat a a = 1 := by
    have tr := ρ.trace_eq_one
    rw [Matrix.trace,Finset.sum_eq_single a] at tr
    · exact tr
    · intro i _ hi
      exact branch_support G n b live i i (Or.inl (miss i hi))
    · simp
  apply DensityMatrix.ext
  change ρ.mat = basisStateMat a
  ext i j
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      simp [basisStateMat,diag]
    · rw [show ρ.mat a j = 0 from branch_support G n b live a j (Or.inr (miss j hj))]
      simp [basisStateMat,Ne.symm hj]
  · rw [show ρ.mat i j = 0 from branch_support G n b live i j (Or.inl (miss i hi))]
    simp [basisStateMat,Ne.symm hi]

#print axioms branch_support
#print axioms resolved


def predicted [Nonempty ι] : ℕ → β → DensityMatrix ι
  | 0, _ => G.ρ₀
  | n+1, b => basisState (Function.invFun (G.blk n) b)

theorem latest_law [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i))
    (n : ℕ) (b : Fin n → β) (c : β) :
    (G.seqJoint n).prob (b,c) = (fstDist (G.seqJoint n)).prob b *
      (krausDist (G.stepKraus n) (predicted G n (latest blank n b))).prob c := by
  rw [G.seqJoint_fst]
  by_cases h : (G.seqDist n).prob b = 0
  · rw [h,zero_mul]
    have le := le_pushDist_prob Prod.fst (G.seqJoint n) (b,c)
    change _ ≤ (fstDist (G.seqJoint n)).prob b at le
    rw [G.seqJoint_fst,h] at le
    exact le_antisymm le ((G.seqJoint n).nonneg _)
  have state : G.branch n b = predicted G n (latest blank n b) := by
    cases n with
    | zero =>
      have mass : (G.seqDist 0).prob b = 1 := by
        simpa [Fintype.sum_unique,Subsingleton.elim (default : Fin 0 → β) b]
          using (G.seqDist 0).sum_eq_one
      apply DensityMatrix.ext
      rw [G.branch_mat_of_ne h,mass]
      simp [QuantumHistory.branchOp,QuantumHistory.seqOp,predicted]
    | succ n => exact resolved G n (inj n) b h
  rw [← state,G.krausDist_branch h,← mul_assoc,mul_inv_cancel₀ h,one_mul,G.seqJoint_prob]

theorem rolling_predicts [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i)) (n : ℕ) :
    condEntropy (G.recJoint (ProbDist.pointMass blank) overwrite n) =
      condEntropy (G.seqJoint n) := by
  rw [rolling_joint]
  exact sufficient _ _ (fun b => krausDist (G.stepKraus n) (predicted G n b))
    (latest_law G blank inj n)

#print axioms latest_law
#print axioms rolling_predicts


theorem rolling_step [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i)) (n : ℕ) :
    let R := (rolling G B blank).toHistory
    (R.proc n).heat / B.kT = condEntropy (G.seqJoint n) +
      shannonEntropy (R.record n) - shannonEntropy (R.record (n+1)) := by
  intro R
  let ν := ProbDist.pointMass blank
  change B.kT * (shannonEntropy (G.recJoint ν overwrite n) -
    shannonEntropy ((G.recLaw ν overwrite (n+1)).prod (ProbDist.pointMass blank))) / B.kT = _
  rw [mul_div_cancel_left₀ _ B.kT_pos.ne',shannonEntropy_prod,shannonEntropy_pointMass,
    add_zero,shannonEntropy_eq_add_condEntropy,← rolling_predicts G blank inj n,add_comm]
  change _ = _ - shannonEntropy ((rolling G B blank).toHistory.record (n+1))
  rw [G.fstDist_recJoint,QuantumCutRecord.toHistory_record,QuantumCutRecord.toHistory_record]
  rfl

theorem rolling_optimal [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i))
    {m n : ℕ} (mn : m ≤ n) : budget (rolling G B blank) m n = information G m n := by
  induction n, mn using Nat.le_induction with
  | base => simp [budget,information,CorrRecordHistory.heat]
  | succ n le ih =>
    unfold budget information at *
    rw [CorrRecordHistory.heat,Finset.sum_Ico_succ_top le,add_div,G.seqDist_succ]
    have step := rolling_step G B blank inj n
    dsimp only at step
    unfold CorrRecordHistory.heat at ih
    linarith

theorem rolling_minimum [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i))
    {M : Type*} [Fintype M] [DecidableEq M] (R : QuantumCutRecord B ι β M)
    (same : R.hist = G) {m n : ℕ} (mn : m ≤ n) :
    budget (rolling G B blank) m n ≤ budget R m n := by
  rw [rolling_optimal G B blank inj mn]
  exact required G B R same mn

theorem oscillator_rolling (j : ι) (t : ℝ)
    (distinct : Function.Injective (fun i => K i i))
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) (m n : ℕ) (mn : m ≤ n) :
    let H := localHistory hK j t
    budget (rolling H B j) m n = areaIntegral (outcomeProfile H) k m n / 2 := by
  let _ : Nonempty ι := ⟨j⟩
  intro H
  have inj (l : ℕ) : Function.Injective (H.blk l) :=
    fun a b eq => distinct ((sector_eq (fun i => K i i) a b).mpr eq)
  rw [rolling_optimal H B j inj mn,outcomeProfile_area H hk unit mn]

#print axioms rolling_step
#print axioms rolling_optimal
#print axioms rolling_minimum
#print axioms oscillator_rolling


theorem resolved_entropy (ρ : DensityMatrix ι) (blk : ι → β) (inj : Function.Injective blk) :
    shannonEntropy (blockDist blk ρ) = vonNeumannEntropy (pinchDensity blk ρ) := by
  have cut : pinchDensity blk ρ = pinchDensity (fun i => i) ρ := by
    apply DensityMatrix.ext
    ext a b
    simp only [pinchDensity_mat,pinch_apply,inj.eq_iff]
  rw [cut,vonNeumann_pinch_id,blockDist_eq_pushDist]
  exact (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn

theorem rolling_memory (inj : ∀ i, Function.Injective (G.blk i))
    (pure : vonNeumannEntropy G.ρ₀ = 0) (n : ℕ) :
    shannonEntropy ((rolling G B blank).toHistory.record n) =
      vonNeumannEntropy (G.state n) := by
  cases n with
  | zero =>
    rw [QuantumCutRecord.toHistory_record_zero]
    change shannonEntropy (ProbDist.pointMass blank) = vonNeumannEntropy G.ρ₀
    rw [shannonEntropy_pointMass,pure]
  | succ n =>
    rw [QuantumCutRecord.toHistory_record]
    change shannonEntropy (G.recLaw (ProbDist.pointMass blank) overwrite (n+1)) = _
    rw [G.recLaw_succ]
    change shannonEntropy (sndDist (G.recJoint (ProbDist.pointMass blank) overwrite n)) = _
    rw [G.sndDist_recJoint,G.state_succ,resolved_entropy _ _ (inj n)]

theorem rolling_heat [Nonempty ι] (inj : ∀ i, Function.Injective (G.blk i))
    (pure : vonNeumannEntropy G.ρ₀ = 0) {m n : ℕ} (mn : m ≤ n) :
    (rolling G B blank).toHistory.heat m n / B.kT = G.unpaid n - G.unpaid m := by
  have eq := rolling_optimal G B blank inj mn
  rw [budget,rolling_memory G B blank inj pure,rolling_memory G B blank inj pure,information] at eq
  unfold QuantumHistory.unpaid
  linarith

#print axioms resolved_entropy
#print axioms rolling_memory
#print axioms rolling_heat


/-- The selected geometric response splits exactly into erasure heat and
quantum entropy growth for one fixed-size latest-label recorder. -/
theorem rolling_balance (j : ι) (t : ℝ)
    (distinct : Function.Injective (fun i => K i i))
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) (m n : ℕ) (mn : m ≤ n) :
    let H := localHistory hK j t
    areaIntegral (outcomeProfile H) k m n / 2 =
      (rolling H B j).toHistory.heat m n / B.kT +
      (vonNeumannEntropy (H.state n) - vonNeumannEntropy (H.state m)) := by
  intro H
  have inj (l : ℕ) : Function.Injective (H.blk l) :=
    fun a b eq => distinct ((sector_eq (fun i => K i i) a b).mpr eq)
  have pure : vonNeumannEntropy H.ρ₀ = 0 := by
    have cut : pinchDensity (fun i : ι => i) (basisState j) = basisState j := by
      apply DensityMatrix.ext
      rw [pinchDensity_mat,pinch_basisState]
    have eq := resolved_entropy (basisState j) (fun i => i) Function.injective_id
    rw [cut,blockDist_basisState,shannonEntropy_pointMass] at eq
    exact eq.symm
  have eq := oscillator_rolling hK B j t distinct hk unit m n mn
  change budget (rolling H B j) m n = _ at eq
  rw [budget,rolling_memory H B j inj pure,rolling_memory H B j inj pure] at eq
  exact eq.symm

#print axioms rolling_balance


namespace Hidden

variable (p : ProbDist ι) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) (read : ℕ → ι → β)

def history : QuantumHistory ι β where
  ρ₀ := sqrtState p
  U _ := turn w 1
  unitary _ := reversible w hw 1
  blk := read

def word (n : ℕ) (i : ι) (l : Fin n) := read l.val i

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem word_eq (n : ℕ) (i : ι) (b : Fin (n+1) → β) :
    word read (n+1) i = b ↔
      word read n i = Fin.init b ∧ read n i = b (Fin.last n) := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,e⟩
    funext l
    refine Fin.lastCases e (fun j => ?_) l
    exact congrFun h j

omit [Fintype β] in
theorem branch_diagonal (n : ℕ) (b : Fin n → β) (i : ι) :
    ((history p w hw read).branchOp n b i i).re =
      if word read n i = b then p.prob i else 0 := by
  let H := history p w hw read
  induction n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h => (h (Subsingleton.elim _ _)).elim)]
    simp only [QuantumHistory.branchOp,QuantumHistory.seqOp,Matrix.one_mul,
      Matrix.conjTranspose_one,Matrix.mul_one]
    exact congrArg (fun q : ProbDist ι => q.prob i) (diagDist_sqrtState p)
  | succ n ih =>
    let P := blockProj (read n) (b (Fin.last n))
    let U := turn w 1
    have eq : H.branchOp (n+1) b =
        P * U * H.branchOp n (Fin.init b) * Uᴴ * P := by
      unfold QuantumHistory.branchOp
      simp only [QuantumHistory.seqOp,Matrix.conjTranspose_mul,blockProj_conjTranspose,Matrix.mul_assoc]
      rfl
    change (H.branchOp (n+1) b i i).re = _
    rw [eq]
    simp only [word_eq]
    rw [Matrix.mul_assoc P U]
    unfold P U blockProj turn
    simp only [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,
      pow_one,Pi.star_apply,Complex.star_def]
    by_cases h : read n i = b (Fin.last n)
    · simp only [h,ite_true,one_mul,mul_one,and_true]
      rw [mul_comm (w i),mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
      simpa [H] using ih (Fin.init b)
    · simp [h]

#print axioms word_eq
#print axioms branch_diagonal


theorem sequence (n : ℕ) :
    (history p w hw read).seqDist n = pushDist (word read n) p := by
  ext b
  rw [pushDist_prob,Finset.sum_filter]
  change ((history p w hw read).branchOp n b).trace.re = _
  rw [Matrix.trace,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => branch_diagonal p w hw read n b i

theorem pair (blank : β) (n : ℕ) :
    (history p w hw read).recJoint (ProbDist.pointMass blank) overwrite (n+1) =
      pushDist (fun i => (read n i,read (n+1) i)) p := by
  rw [rolling_joint,QuantumHistory.seqJoint,sequence,pushDist_pushDist,pushDist_pushDist]
  rfl

#print axioms sequence
#print axioms pair


def alternate (n : ℕ) (x : β × β) := if n % 2 = 0 then x.1 else x.2

omit [Fintype β] [DecidableEq β] in
theorem two_readings {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (word (alternate (β := β)) n) := by
  intro x y eq
  exact Prod.ext (congrFun eq ⟨0,by omega⟩) (congrFun eq ⟨1,by omega⟩)

omit [Fintype β] [DecidableEq β] in
theorem adjacent (n : ℕ) :
    Function.Injective (fun i : β × β => (alternate n i,alternate (n+1) i)) := by
  intro x y eq
  by_cases h : n % 2 = 0
  · have h' : (n+1) % 2 ≠ 0 := by omega
    simpa [alternate,h,h'] using eq
  · have h' : (n+1) % 2 = 0 := by omega
    simp [alternate,h,h'] at eq
    exact Prod.ext eq.2 eq.1

#print axioms two_readings
#print axioms adjacent


variable (ν : ProbDist β) (z : β × β → ℂ) (hz : ∀ i, ‖z i‖ = 1)

abbrev alternating := history (ν.prod ν) z hz alternate

theorem word_entropy {n : ℕ} (hn : 2 ≤ n) :
    shannonEntropy ((alternating ν z hz).seqDist n) = 2 * shannonEntropy ν := by
  rw [alternating,sequence,shannonEntropy_push_of_injective (two_readings hn),
    shannonEntropy_prod,two_mul]

theorem area_stationary {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    {m n : ℕ} (hm : 2 ≤ m) (mn : m ≤ n) :
    areaIntegral (outcomeProfile (alternating ν z hz)) k m n = 0 := by
  have eq := outcomeProfile_area (alternating ν z hz) hk unit mn
  rw [information,word_entropy ν z hz (hm.trans mn),word_entropy ν z hz hm] at eq
  linarith

theorem last_law (n : ℕ) :
    (alternating ν z hz).recLaw (ProbDist.pointMass blank) overwrite (n+1) = ν := by
  let H := alternating ν z hz
  rw [QuantumHistory.recLaw_succ]
  change sndDist (H.recJoint (ProbDist.pointMass blank) overwrite n) = _
  rw [H.sndDist_recJoint,← H.seqDist_last]
  unfold H alternating
  rw [sequence,pushDist_pushDist]
  change pushDist (alternate n) (ν.prod ν) = _
  by_cases h : n % 2 = 0
  · rw [show alternate (β := β) n = Prod.fst by funext x; simp [alternate,h]]
    exact fstDist_prod _ _
  · rw [show alternate (β := β) n = Prod.snd by funext x; simp [alternate,h]]
    exact sndDist_prod _ _

theorem rolling_cost (n : ℕ) :
    ((rolling (alternating ν z hz) B blank).toHistory.proc (n+1)).heat =
      B.kT * shannonEntropy ν := by
  let H := alternating ν z hz
  change B.kT * (shannonEntropy (H.recJoint (ProbDist.pointMass blank) overwrite (n+1)) -
    shannonEntropy ((H.recLaw (ProbDist.pointMass blank) overwrite (n+1+1)).prod
      (ProbDist.pointMass blank))) = _
  unfold H
  rw [last_law,shannonEntropy_prod,shannonEntropy_pointMass]
  rw [alternating,pair,shannonEntropy_push_of_injective (adjacent n),shannonEntropy_prod]
  ring

#print axioms word_entropy
#print axioms area_stationary
#print axioms last_law
#print axioms rolling_cost


/-- A deterministic recorder starting blank is also an image of the
original hidden mode. -/
theorem joint_image {M : Type*} [Fintype M] [DecidableEq M] (m : M)
    (u : ℕ → M → β → M) (n : ℕ) :
    (history p w hw read).recJoint (ProbDist.pointMass m) u n =
      pushDist (fun i => (cutMemAt u n m (word read n i),read n i)) p := by
  let F := fun b : Fin (n+1) → β => (cutMemAt u n m (Fin.init b),b (Fin.last n))
  have eq : (history p w hw read).recJoint (ProbDist.pointMass m) u n =
      pushDist F ((history p w hw read).seqDist (n+1)) := by
    ext x
    rw [QuantumHistory.recJoint,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,
      pushDist_prob,Finset.sum_filter,Finset.sum_eq_single m]
    · simp [ProbDist.prod,ProbDist.pointMass,F]
    · intro a _ h
      simp [ProbDist.prod,ProbDist.pointMass,h]
    · simp
  rw [eq,sequence,pushDist_pushDist]
  rfl

theorem frozen (n : ℕ) (hn : 2 ≤ n) :
    (record (alternating ν z hz) B blank 2 2).toHistory.record n =
      (record (alternating ν z hz) B blank 2 2).toHistory.record 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    rw [← ih,QuantumCutRecord.toHistory_record,QuantumCutRecord.toHistory_record]
    rw [QuantumHistory.recLaw_succ]
    have eq : (fun p : (Fin 2 → β) × β => write 2 2 n p.1 p.2) = Prod.fst := by
      funext a i
      simp [write,not_lt.mpr le]
    change pushDist (fun p : (Fin 2 → β) × β => write 2 2 n p.1 p.2)
      ((alternating ν z hz).recJoint (ProbDist.pointMass (fun _ => blank)) (write 2 2) n) = _
    rw [eq]
    exact QuantumHistory.fstDist_recJoint _ _ _ _

theorem two_cells (n : ℕ) :
    ((record (alternating ν z hz) B blank 2 2).toHistory.proc n).heat = 0 := by
  by_cases h : n < 2
  · exact saved _ _ _ _ _ _ h h
  have hn := le_of_not_gt h
  let H := alternating ν z hz
  let R := record H B blank 2 2
  let J := H.recJoint R.init R.u n
  have full : shannonEntropy (R.toHistory.record n) = 2 * shannonEntropy ν := by
    rw [show R = record (alternating ν z hz) B blank 2 2 from rfl,
      frozen B blank ν z hz n hn,attained _ _ _ _ le_rfl,word_entropy ν z hz le_rfl]
  have lower : shannonEntropy (R.toHistory.record n) ≤ shannonEntropy J :=
    shannonEntropy_push_le Prod.fst J
  have upper : shannonEntropy J ≤ 2 * shannonEntropy ν := by
    change shannonEntropy ((history (ν.prod ν) z hz alternate).recJoint
      (ProbDist.pointMass (fun _ : Fin 2 => blank)) (write 2 2) n) ≤ _
    rw [joint_image]
    exact (shannonEntropy_push_le _ _).trans_eq (by rw [shannonEntropy_prod,two_mul])
  have same := le_antisymm upper (full.symm.trans_le lower)
  change B.kT * (shannonEntropy J -
    shannonEntropy ((H.recLaw R.init R.u (n+1)).prod (ProbDist.pointMass blank))) = 0
  have final : H.recLaw R.init R.u (n+1) = R.toHistory.record n := by
    change R.hist.recLaw R.init R.u (n+1) = _
    rw [← QuantumCutRecord.toHistory_record]
    exact (frozen B blank ν z hz (n+1) (by omega)).trans (frozen B blank ν z hz n hn).symm
  rw [final,shannonEntropy_prod,shannonEntropy_pointMass,add_zero,same,full,sub_self,mul_zero]

#print axioms joint_image
#print axioms frozen
#print axioms two_cells


variable {M : Type*} [Fintype M] [DecidableEq M]

theorem joint_general (μ : ProbDist M) (u : ℕ → M → β → M) (n : ℕ) :
    (history p w hw read).recJoint μ u n =
      pushDist (fun y : M × ι => (cutMemAt u n y.1 (word read n y.2),read n y.2))
        (μ.prod p) := by
  rw [QuantumHistory.recJoint,sequence,← pushDist_prod_map_snd,pushDist_pushDist]
  rfl

theorem pair_information (μ : ProbDist M) (u : ℕ → M → β → M) (n : ℕ) :
    let H := alternating ν z hz
    2 * shannonEntropy ν ≤ shannonEntropy (H.recJoint μ u n) +
      condEntropy (H.recJoint μ u (n+1)) := by
  intro H
  let J := pushDist (fun y : M × (β × β) =>
    ((cutMemAt u n y.1 (word alternate n y.2),alternate n y.2),alternate (n+1) y.2))
    (μ.prod (ν.prod ν))
  have before : fstDist J = H.recJoint μ u n := by
    unfold fstDist J H alternating
    rw [pushDist_pushDist,joint_general]
    rfl
  have after : pushDist (fun x : (M × β) × β => (u n x.1.1 x.1.2,x.2)) J =
      H.recJoint μ u (n+1) := by
    unfold J H alternating
    rw [pushDist_pushDist,joint_general]
    rfl
  have labels := shannonEntropy_push_le (fun x : (M × β) × β => (x.1.2,x.2)) J
  have marginal : pushDist (fun x : (M × β) × β => (x.1.2,x.2)) J =
      pushDist (fun i => (alternate n i,alternate (n+1) i)) (ν.prod ν) := by
    unfold J
    rw [pushDist_pushDist]
    conv_rhs => rw [← sndDist_prod μ (ν.prod ν)]
    simp only [sndDist,pushDist_pushDist]
    rfl
  rw [marginal,shannonEntropy_push_of_injective (adjacent n),shannonEntropy_prod,
    ← two_mul,shannonEntropy_eq_add_condEntropy J,before] at labels
  rw [← after]
  exact labels.trans (add_le_add_right (condEntropy_le_push J (fun x => u n x.1 x.2)) _)

#print axioms joint_general
#print axioms pair_information


/-- Each pair of consecutive readings specifies the full hidden mode.
Even a randomized initial register must export whatever cannot fit. -/
theorem capacity_cost (R : QuantumCutRecord B (β × β) β M)
    (same : R.hist = alternating ν z hz) (n : ℕ) :
    2 * shannonEntropy ν - Real.log (Fintype.card M : ℝ) ≤
      R.toHistory.heat n (n+2) / B.kT := by
  have pairBound := pair_information ν z hz R.init R.u n
  dsimp only at pairBound
  rw [← same,shannonEntropy_eq_add_condEntropy] at pairBound
  change 2 * shannonEntropy ν ≤ shannonEntropy (R.toHistory.record n) +
    condEntropy (R.toHistory.joint n) + condEntropy (R.toHistory.joint (n+1)) at pairBound
  have heat := R.toHistory.heat_ge (show n ≤ n+2 by omega)
  rw [CorrRecordHistory.condInfo,Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (le_refl n),Finset.Ico_self,Finset.sum_empty,zero_add] at heat
  have lower := (le_div_iff₀' B.kT_pos).mpr heat
  linarith [shannonEntropy_le_log_card (R.toHistory.record (n+2))]

#print axioms capacity_cost


theorem undersized [Nonempty β] (R : QuantumCutRecord B (β × β) β M)
    (same : R.hist = alternating ProbDist.uniform z hz)
    (small : Fintype.card M < Fintype.card β ^ 2) (n : ℕ) :
    0 < R.toHistory.heat n (n+2) := by
  have lower := capacity_cost B ProbDist.uniform z hz R same n
  rw [shannonEntropy_uniform] at lower
  have size : (Fintype.card M : ℝ) < (Fintype.card β : ℝ) ^ 2 := by exact_mod_cast small
  have gap := Real.log_lt_log R.init.card_pos_real size
  rw [Real.log_pow] at gap
  norm_num at gap
  have h := (lt_div_iff₀ B.kT_pos).mp ((sub_pos.mpr gap).trans_le lower)
  simpa using h

#print axioms undersized


namespace Exchange

def flipOp (β : Type*) [DecidableEq β] : Matrix (β × β) (β × β) ℂ :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

def generator (β : Type*) [DecidableEq β] : Matrix (β × β) (β × β) ℂ := 1 - flipOp β

omit [Fintype β] in
theorem hermitian : (generator β).IsHermitian := by
  have h : (flipOp β).IsHermitian := by
    ext i j
    have eq : j.swap = i ↔ i.swap = j :=
      ⟨fun e => by rw [← e,Prod.swap_swap],fun e => by rw [← e,Prod.swap_swap]⟩
    simp [flipOp,Matrix.conjTranspose_apply,eq]
  exact Matrix.isHermitian_one.sub h

theorem flip_vec (v : β × β → ℂ) (i : β × β) : (flipOp β *ᵥ v) i = v i.swap := by
  simp [flipOp,Matrix.mulVec,dotProduct,ite_mul]

theorem swap_of_phase (t : ℝ)
    (phase : Complex.exp (-Complex.I * (t : ℂ) * ((2 : ℝ) : ℂ)) = -1) :
    unitaryExp (hermitian (β := β)) t = flipOp β := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : β × β → ℂ := Pi.single j 1
  let u := flipOp β *ᵥ v
  have plus : generator β *ᵥ (v + u) = 0 := by
    rw [generator,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,flip_vec,add_comm]
  have minus : generator β *ᵥ (v - u) = ((2 : ℝ) : ℂ) • (v - u) := by
    rw [generator,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,flip_vec]
    ring
  have hp := unitaryExp_mulVec_of_zero hermitian plus t
  have hm := unitaryExp_mulVec_of_eigen hermitian minus t
  rw [phase,neg_one_smul,Matrix.mulVec_sub] at hm
  rw [Matrix.mulVec_add] at hp
  change unitaryExp hermitian t *ᵥ v = u
  ext i
  have p := congrFun hp i
  have m := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at p m
  linear_combination (p + m) / 2

theorem half_period :
    unitaryExp (hermitian (β := β)) (Real.pi / 2) = flipOp β := by
  have phase : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = -1 := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  exact swap_of_phase _ phase

#print axioms swap_of_phase
#print axioms hermitian
#print axioms flip_vec
#print axioms half_period


/-- The same generator, duration and second-coordinate probe at every step. -/
def run : QuantumHistory (β × β) β where
  ρ₀ := sqrtState (ν.prod ν)
  U _ := unitaryExp hermitian (Real.pi / 2)
  unitary _ := (unitaryExp_isUnitary hermitian _).2
  blk _ := Prod.snd

def orbit (n : ℕ) : Equiv.Perm (β × β) :=
  if n % 2 = 0 then Equiv.refl _ else Equiv.prodComm _ _

omit [Fintype β] [DecidableEq β] in
theorem advance (n : ℕ) (i : β × β) :
    orbit (n+1) i = (orbit n i).swap ∧ (orbit (n+1) i).2 = alternate n i := by
  by_cases h : n % 2 = 0
  · have h' : (n+1) % 2 ≠ 0 := by omega
    simp [orbit,alternate,h,h']
  · have h' : (n+1) % 2 = 0 := by omega
    simp [orbit,alternate,h,h']

theorem flip_diag (D : Matrix (β × β) (β × β) ℂ) (i : β × β) :
    (flipOp β * D * (flipOp β)ᴴ) i i = D i.swap i.swap := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,flipOp,ite_mul,mul_ite]

theorem path (n : ℕ) (b : Fin n → β) (i : β × β) :
    ((run ν).branchOp n b (orbit n i) (orbit n i)).re =
      if word alternate n i = b then (ν.prod ν).prob i else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h => (h (Subsingleton.elim _ _)).elim)]
    simp only [QuantumHistory.branchOp,QuantumHistory.seqOp,Matrix.one_mul,
      Matrix.conjTranspose_one,Matrix.mul_one]
    exact congrArg (fun q : ProbDist (β × β) => q.prob i) (diagDist_sqrtState (ν.prod ν))
  | succ n ih =>
    let P := blockProj (Prod.snd : β × β → β) (b (Fin.last n))
    let S := flipOp β
    have eq : (run ν).branchOp (n+1) b =
        P * (S * (run ν).branchOp n (Fin.init b) * Sᴴ) * P := by
      unfold QuantumHistory.branchOp
      simp only [QuantumHistory.seqOp,Matrix.conjTranspose_mul,blockProj_conjTranspose,Matrix.mul_assoc]
      simp only [run,half_period,P,S]
    rw [eq]
    unfold P blockProj S
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,flip_diag,(advance n i).2,word_eq]
    rw [(advance n i).1,Prod.swap_swap]
    by_cases h : alternate n i = b (Fin.last n)
    · simpa [h] using ih (Fin.init b)
    · simp [h]

theorem law (n : ℕ) : (run ν).seqDist n = pushDist (word alternate n) (ν.prod ν) := by
  ext b
  rw [pushDist_prob,Finset.sum_filter]
  change ((run ν).branchOp n b).trace.re = _
  rw [Matrix.trace,Complex.re_sum,← Equiv.sum_comp (orbit n)]
  exact Finset.sum_congr rfl fun i _ => path ν n b i

#print axioms advance
#print axioms flip_diag
#print axioms path
#print axioms law


theorem same_law (n : ℕ) :
    (run ν).seqDist n = (alternating ν z hz).seqDist n := by
  rw [law,alternating,sequence]

theorem same_joint (μ : ProbDist M) (u : ℕ → M → β → M) (n : ℕ) :
    (run ν).recJoint μ u n = (alternating ν z hz).recJoint μ u n := by
  unfold QuantumHistory.recJoint
  rw [same_law ν z hz]

theorem same_memory (μ : ProbDist M) (u : ℕ → M → β → M) (n : ℕ) :
    (run ν).recLaw μ u n = (alternating ν z hz).recLaw μ u n := by
  unfold QuantumHistory.recLaw
  rw [same_law ν z hz]

/-- Every thermodynamic process for the fixed probe is admissible on the
alternating history with the same initial register and updates. -/
def replay (R : QuantumCutRecord B (β × β) β M) (same : R.hist = run ν) :
    QuantumCutRecord B (β × β) β M where
  hist := alternating ν z hz
  init := R.init
  u := R.u
  slot := R.slot
  proc := R.proc
  initial_eq n := by rw [R.initial_eq,same,same_joint ν z hz]
  final_eq n := by rw [R.final_eq,same,same_memory ν z hz]

theorem bound (R : QuantumCutRecord B (β × β) β M) (same : R.hist = run ν) (n : ℕ) :
    2 * shannonEntropy ν - Real.log (Fintype.card M : ℝ) ≤
      R.toHistory.heat n (n+2) / B.kT := by
  let phase := fun _ : β × β => (1 : ℂ)
  have unit : ∀ i, ‖phase i‖ = 1 := fun _ => norm_one
  have pairBound := pair_information ν phase unit R.init R.u n
  dsimp only at pairBound
  rw [← same_joint ν phase unit,← same_joint ν phase unit,← same,shannonEntropy_eq_add_condEntropy] at pairBound
  change 2 * shannonEntropy ν ≤ shannonEntropy (R.toHistory.record n) +
    condEntropy (R.toHistory.joint n) + condEntropy (R.toHistory.joint (n+1)) at pairBound
  have heat := R.toHistory.heat_ge (show n ≤ n+2 by omega)
  rw [CorrRecordHistory.condInfo,Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (le_refl n),Finset.Ico_self,Finset.sum_empty,zero_add] at heat
  have lower := (le_div_iff₀' B.kT_pos).mpr heat
  linarith [shannonEntropy_le_log_card (R.toHistory.record (n+2))]

theorem sufficient_pair (n : ℕ) :
    ((record (run ν) B blank 2 2).toHistory.proc n).heat = 0 := by
  let phase := fun _ : β × β => (1 : ℂ)
  have unit : ∀ i, ‖phase i‖ = 1 := fun _ => norm_one
  have eq := two_cells B blank ν phase unit n
  simp only [QuantumCutRecord.toHistory,record,tightProcess] at eq ⊢
  rw [same_joint ν phase unit,same_memory ν phase unit]
  exact eq

theorem same_geometry : outcomeProfile (run ν) = outcomeProfile (alternating ν z hz) := by
  have eq : (fun i => condEntropy ((run ν).seqJoint i)) =
      (fun i => condEntropy ((alternating ν z hz).seqJoint i)) := by
    funext i
    unfold QuantumHistory.seqJoint
    rw [same_law ν z hz]
  apply Subtype.ext
  change (fun t => -Real.log (scale (fun i => condEntropy ((run ν).seqJoint i)) t)) = _
  rw [eq]
  rfl

#print axioms same_law
#print axioms same_joint
#print axioms same_memory
#print axioms bound
#print axioms sufficient_pair
#print axioms same_geometry


/-- If a single unequal pair has zero amplitude to remain in its original
mode, the antisymmetric component must have acquired exactly a half turn. -/
theorem resonance {a b : β} (ne : a ≠ b) (t : ℝ)
    (zero : unitaryExp hermitian t (a,b) (a,b) = 0) :
    Complex.exp (-Complex.I * (t : ℂ) * 2) = -1 := by
  let v : β × β → ℂ := Pi.single (a,b) 1
  let u := flipOp β *ᵥ v
  have plus : generator β *ᵥ (v + u) = 0 := by
    rw [generator,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,flip_vec,add_comm]
  have minus : generator β *ᵥ (v - u) = ((2 : ℝ) : ℂ) • (v - u) := by
    rw [generator,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,flip_vec]
    ring
  have hp := congrFun (unitaryExp_mulVec_of_zero hermitian plus t) (a,b)
  have hm := congrFun (unitaryExp_mulVec_of_eigen hermitian minus t) (a,b)
  have stay : (unitaryExp hermitian t *ᵥ v) (a,b) = 0 := by
    simpa [v,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using zero
  have off : u (a,b) = 0 := by simp [u,v,flipOp,Ne.symm ne]
  have on : v (a,b) = 1 := by simp [v]
  simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,stay,zero_add,zero_sub,on,off,add_zero,sub_zero,mul_one,Complex.ofReal_ofNat] at hp hm
  rw [← hm,hp]

theorem selected_interval {a b : β} (ne : a ≠ b) (t : ℝ)
    (zero : unitaryExp hermitian t (a,b) (a,b) = 0) :
    ∃ n : ℤ, t = Real.pi / 2 + n * Real.pi := by
  have eq := resonance ne t zero
  rw [← Complex.exp_pi_mul_I,Complex.exp_eq_exp_iff_exists_int] at eq
  obtain ⟨n,h⟩ := eq
  refine ⟨-n-1,?_⟩
  have im := congrArg Complex.im h
  simp [Complex.mul_im,Complex.mul_re] at im
  push_cast
  linarith

#print axioms resonance
#print axioms selected_interval


theorem swap_iff {a b : β} (ne : a ≠ b) (t : ℝ) :
    unitaryExp (hermitian (β := β)) t = flipOp β ↔
      ∃ n : ℤ, t = Real.pi / 2 + n * Real.pi := by
  constructor
  · intro eq
    exact selected_interval ne t (by rw [eq]; simp [flipOp,Ne.symm ne])
  · rintro ⟨n,rfl⟩
    apply swap_of_phase
    rw [← Complex.exp_pi_mul_I,Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n-1,?_⟩
    push_cast
    ring

theorem earliest {a b : β} (ne : a ≠ b) {t : ℝ} (posT : 0 < t)
    (zero : unitaryExp hermitian t (a,b) (a,b) = 0) : Real.pi / 2 ≤ t := by
  obtain ⟨n,eq⟩ := selected_interval ne t zero
  by_cases hn : 0 ≤ n
  · have h : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_nonneg h Real.pi_pos.le]
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le,Real.pi_pos]

#print axioms swap_iff
#print axioms earliest


open scoped Kronecker

def collective (A : Matrix β β ℂ) :=
  A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ A

/-- Invariance under the same infinitesimal unitary change on both factors. -/
def Isotropic (H : Matrix (β × β) (β × β) ℂ) :=
  ∀ A : Matrix β β ℂ, A.IsHermitian → Commute H (collective A)

variable {H : Matrix (β × β) (β × β) ℂ}

omit [Fintype β] in
theorem collective_add (A D : Matrix β β ℂ) :
    collective (A+D) = collective A + collective D := by
  rw [collective,add_kronecker,kronecker_add,collective,collective]
  abel

omit [Fintype β] in
theorem collective_smul (c : ℂ) (A : Matrix β β ℂ) :
    collective (c • A) = c • collective A := by
  rw [collective,smul_kronecker,kronecker_smul,collective,smul_add]

theorem extend_symmetry (symm : Isotropic H) (A : Matrix β β ℂ) :
    Commute H (collective A) := by
  have realPart (X : Matrix β β ℂ) : Commute H (collective (X + Xᴴ)) :=
    symm _ (by rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm])
  have re := (realPart A).eq
  have im := (realPart (Complex.I • A)).eq
  rw [collective_add,Matrix.mul_add,Matrix.add_mul] at re
  rw [collective_add,conjTranspose_smul,Complex.star_def,Complex.conj_I,
    collective_smul,collective_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at im
  show H * collective A = collective A * H
  ext i j
  have r := congrArg (fun M : Matrix (β × β) (β × β) ℂ => M i j) re
  have s := congrArg (fun M : Matrix (β × β) (β × β) ℂ => M i j) im
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at r s
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (Complex.I * r + s) / 2

#print axioms collective_add
#print axioms collective_smul
#print axioms extend_symmetry

theorem mixed_commute (symm : Isotropic H) (A D : Matrix β β ℂ) :
    Commute H (A ⊗ₖ D + D ⊗ₖ A) := by
  have eq : collective A * collective D - collective (A * D) = A ⊗ₖ D + D ⊗ₖ A := by
    simp only [collective,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
    abel
  rw [← eq]
  exact ((extend_symmetry symm A).mul_right (extend_symmetry symm D)).sub_right
    (extend_symmetry symm (A*D))

theorem classify (symm : Isotropic H) {a b : β} (ne : a ≠ b) :
    H = H (a,b) (a,b) • (1 : Matrix (β × β) (β × β) ℂ) +
      H (b,a) (a,b) • flipOp β := by
  ext x y
  obtain ⟨i,j⟩ := y
  have eq := (mixed_commute symm (Matrix.single i a 1) (Matrix.single j b 1)).eq
  simp only [Matrix.single_kronecker_single,one_mul,
    Matrix.mul_add,Matrix.add_mul] at eq
  have e := congrArg (fun M : Matrix (β × β) (β × β) ℂ => M x (a,b)) eq
  have pair : (a,b) ≠ (b,a) := fun h => ne (congrArg Prod.fst h)
  simp only [Matrix.add_apply,Matrix.mul_single_apply_same,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ pair,mul_one,add_zero] at e
  rw [e]
  have swap : x.swap = (i,j) ↔ x = (j,i) := by
    obtain ⟨l,r⟩ := x
    simp [and_comm]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    flipOp,Matrix.of_apply,swap]
  by_cases h : x = (i,j)
  · rw [ite_eq_left h,h,Matrix.single_mul_apply_same,one_mul,mul_one]
    by_cases h' : (i,j) = (j,i)
    · rw [ite_eq_left h',h',Matrix.single_mul_apply_same,one_mul,mul_one]
    · rw [ite_eq_right h',Matrix.single_mul_apply_of_ne _ _ _ _ _ h',mul_zero]
  · rw [ite_eq_right h,Matrix.single_mul_apply_of_ne _ _ _ _ _ h,mul_zero]
    by_cases h' : x = (j,i)
    · rw [ite_eq_left h',h',Matrix.single_mul_apply_same,one_mul,mul_one]
    · rw [ite_eq_right h',Matrix.single_mul_apply_of_ne _ _ _ _ _ h',mul_zero]

#print axioms mixed_commute
#print axioms classify


theorem flip_commute (A : Matrix β β ℂ) : Commute (flipOp β) (collective A) := by
  show flipOp β * collective A = collective A * flipOp β
  ext i j
  have swap (x : β × β) : x.swap = j ↔ x = j.swap :=
    ⟨fun h => by rw [← h,Prod.swap_swap],fun h => by rw [h,Prod.swap_swap]⟩
  simp [Matrix.mul_apply,flipOp,mul_ite,swap,collective,Matrix.kroneckerMap_apply,
    mul_comm,add_comm]
  exact add_comm _ _

theorem isotropic_iff (herm : H.IsHermitian) {a b : β} (ne : a ≠ b) :
    Isotropic H ↔ ∃ α g : ℝ,
      H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β := by
  constructor
  · intro symm
    have eq := classify symm ne
    have diag : star (H (a,b) (a,b)) = H (a,b) (a,b) := herm.apply _ _
    have off : star (H (b,a) (a,b)) = H (b,a) (a,b) := by
      rw [herm.apply]
      conv_lhs => rw [eq]
      simp [flipOp,ne]
    have real (z : ℂ) (h : star z = z) : (z.re : ℂ) = z := by
      apply Complex.ext
      · rfl
      · have hi := congrArg Complex.im h
        simp at hi
        rw [Complex.ofReal_im]
        linarith
    exact ⟨(H (a,b) (a,b)).re,(H (b,a) (a,b)).re,by rw [real _ diag,real _ off]; exact eq⟩
  · rintro ⟨α,g,rfl⟩ A _
    show _ * collective A = collective A * _
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,(flip_commute A).eq]

#print axioms flip_commute
#print axioms isotropic_iff


/-- The two independent phases are determined by the symmetric and
antisymmetric energies. -/
def phaseAt (E t : ℝ) := Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ))

theorem involution_flow {X : Type*} [Fintype X] [DecidableEq X]
    {K S : Matrix X X ℂ} (sq : S * S = 1) (herm : K.IsHermitian) {α g : ℝ}
    (form : K = (α : ℂ) • (1 : Matrix X X ℂ) + (g : ℂ) • S)
    (t : ℝ) :
    unitaryExp herm t =
      ((phaseAt (α+g) t + phaseAt (α-g) t)/2) • (1 : Matrix X X ℂ) +
      ((phaseAt (α+g) t - phaseAt (α-g) t)/2) • S := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : X → ℂ := Pi.single j 1
  let u := S *ᵥ v
  have plus : K *ᵥ (v+u) = ((α+g : ℝ) : ℂ) • (v+u) := by
    rw [form,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    ext i
    simp only [u,Matrix.mulVec_add,Matrix.mulVec_mulVec,sq,Matrix.one_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  have minus : K *ᵥ (v-u) = ((α-g : ℝ) : ℂ) • (v-u) := by
    rw [form,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    ext i
    simp only [u,Matrix.mulVec_sub,Matrix.mulVec_mulVec,sq,Matrix.one_mulVec,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  have hp := unitaryExp_mulVec_of_eigen herm plus t
  have hm := unitaryExp_mulVec_of_eigen herm minus t
  rw [Matrix.mulVec_add] at hp
  rw [Matrix.mulVec_sub] at hm
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext i
  have p := congrFun hp i
  have m := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,phaseAt,u,v] at p m ⊢
  linear_combination (p + m) / 2

#print axioms involution_flow

theorem split_flow (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (t : ℝ) :
    unitaryExp herm t =
      ((phaseAt (α+g) t + phaseAt (α-g) t)/2) • (1 : Matrix (β × β) (β × β) ℂ) +
      ((phaseAt (α+g) t - phaseAt (α-g) t)/2) • flipOp β := by
  apply involution_flow _ herm form
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  funext i
  rw [flip_vec,flip_vec,Prod.swap_swap]

#print axioms split_flow


theorem opposite (α g t : ℝ) :
    phaseAt (α-g) t = -phaseAt (α+g) t ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  unfold phaseAt
  rw [← neg_one_mul (Complex.exp _),← Complex.exp_pi_mul_I,← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    have im := congrArg Complex.im h
    simp [Complex.mul_im,Complex.mul_re] at im
    linarith
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    have c := congrArg Complex.ofReal h
    push_cast at c ⊢
    linear_combination 2 * Complex.I * c

theorem transfer_iff (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (t : ℝ) :
    unitaryExp herm t (a,b) (a,b) = 0 ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  rw [split_flow herm form,← opposite α]
  simp [flipOp,Ne.symm ne,div_eq_zero_iff]
  constructor <;> intro h <;> linear_combination h

theorem exchange_flow (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {t : ℝ} (res : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) :
    unitaryExp herm t = phaseAt (α+g) t • flipOp β := by
  rw [split_flow herm form,(opposite α g t).mpr res,add_neg_cancel,zero_div,zero_smul,zero_add]
  congr 1
  ring

theorem phase_unit (E t : ℝ) : ‖phaseAt E t‖ = 1 := by
  rw [phaseAt,Complex.norm_exp]
  simp [Complex.mul_re]

#print axioms opposite
#print axioms transfer_iff
#print axioms exchange_flow
#print axioms phase_unit


def experiment (herm : H.IsHermitian) (t : ℝ) : QuantumHistory (β × β) β where
  ρ₀ := sqrtState (ν.prod ν)
  U _ := unitaryExp herm t
  unitary _ := (unitaryExp_isUnitary herm _).2
  blk _ := Prod.snd

theorem phase_blind (herm : H.IsHermitian) {t : ℝ} {c : ℂ} (unit : ‖c‖ = 1)
    (step : unitaryExp herm t = c • flipOp β) (n : ℕ) :
    (experiment ν herm t).seqDist n = (run ν).seqDist n := by
  have ops (l : ℕ) (b : Fin l → β) :
      (experiment ν herm t).seqOp l b = c^l • (run ν).seqOp l b := by
    induction l with
    | zero => simp [QuantumHistory.seqOp]
    | succ l ih =>
      rw [QuantumHistory.seqOp,QuantumHistory.seqOp,ih]
      simp only [experiment,run,step,half_period,Matrix.mul_smul,Matrix.smul_mul,
        smul_smul,pow_succ]
  ext b
  rw [seqDist_prob,seqDist_prob,ops,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_pow,unit,one_pow,one_pow,Complex.ofReal_one,one_smul]
  rfl

theorem selected_law (herm : H.IsHermitian) (symm : Isotropic H)
    {a b : β} (ne : a ≠ b) {t : ℝ} (zero : unitaryExp herm t (a,b) (a,b) = 0)
    (n : ℕ) : (experiment ν herm t).seqDist n = pushDist (word alternate n) (ν.prod ν) := by
  obtain ⟨α,g,form⟩ := (isotropic_iff herm ne).mp symm
  have res := (transfer_iff herm form ne t).mp zero
  rw [phase_blind ν herm (phase_unit (α+g) t) (exchange_flow herm form res),law]

#print axioms phase_blind
#print axioms selected_law


theorem selected_geometry (herm : H.IsHermitian) (symm : Isotropic H)
    {a b : β} (ne : a ≠ b) {t : ℝ} (zero : unitaryExp herm t (a,b) (a,b) = 0) :
    outcomeProfile (experiment ν herm t) = outcomeProfile (run ν) := by
  have eq : (fun i => condEntropy ((experiment ν herm t).seqJoint i)) =
      (fun i => condEntropy ((run ν).seqJoint i)) := by
    funext i
    unfold QuantumHistory.seqJoint
    rw [selected_law ν herm symm ne zero,law]
  apply Subtype.ext
  change (fun s => -Real.log (scale (fun i => condEntropy ((experiment ν herm t).seqJoint i)) s)) = _
  rw [eq]
  rfl

#print axioms selected_geometry


theorem sequence_mass (herm : H.IsHermitian) (t : ℝ) (n : ℕ) (b : Fin n → β) :
    ((experiment ν herm t).seqDist n).prob b =
      ∑ i, ‖((experiment ν herm t).seqOp n b *ᵥ sqrtAmp (ν.prod ν)) i‖ ^ 2 := by
  let V := (experiment ν herm t).seqOp n b
  let x := sqrtAmp (ν.prod ν)
  change (V * Matrix.vecMulVec x (star x) * Vᴴ).trace.re = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    Matrix.trace_vecMulVec,dotProduct,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem symmetric_start (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (t : ℝ) :
    unitaryExp herm t *ᵥ sqrtAmp (ν.prod ν) =
      phaseAt (α+g) t • sqrtAmp (ν.prod ν) := by
  have inv : flipOp β *ᵥ sqrtAmp (ν.prod ν) = sqrtAmp (ν.prod ν) := by
    ext i
    rw [flip_vec]
    simp [sqrtAmp,ProbDist.prod,mul_comm]
  rw [split_flow herm form,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,inv,← add_smul]
  congr 1
  ring

theorem repeated_amplitude (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (t : ℝ) (a i : β) :
    let ψ := sqrtAmp (ν.prod ν)
    let e := phaseAt (α+g) t
    let o := phaseAt (α-g) t
    ((experiment ν herm t).seqOp 2 (fun _ => a) *ᵥ ψ) (i,a) =
      (if i = a then e else (e+o)/2) * (e * ψ (i,a)) := by
  intro ψ e o
  let P := blockProj (Prod.snd : β × β → β) a
  let U := unitaryExp herm t
  change ((P * U * (P * U * 1)) *ᵥ ψ) (i,a) = _
  rw [Matrix.mul_one,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have first : U *ᵥ ψ = e • ψ := symmetric_start ν herm form t
  rw [first]
  unfold U
  rw [split_flow herm form,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  unfold P blockProj
  simp only [Matrix.mulVec_diagonal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flip_vec,
    Prod.swap_prod_mk,ite_true,one_mul]
  by_cases h : i = a
  · subst i
    simp [e]
    ring
  · simp [h,e,o]

#print axioms sequence_mass
#print axioms symmetric_start
#print axioms repeated_amplitude


omit [DecidableEq β] in
theorem amp_sq (i : β × β) :
    ‖sqrtAmp (ν.prod ν) i‖ ^ 2 = ν.prob i.1 * ν.prob i.2 := by
  have h := sqrtAmp_mul_star (ν.prod ν) i
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_inj] at h
  rw [Complex.sq_norm,h]
  rfl

/-- An unequal pair with positive weight makes the probability of a
repeated reading strictly larger than its independent value off resonance. -/
theorem repeat_bound (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (t : ℝ) :
    ν.prob a * ν.prob a +
      ‖(phaseAt (α+g) t + phaseAt (α-g) t)/2‖ ^ 2 * (ν.prob b * ν.prob a) ≤
      ((experiment ν herm t).seqDist 2).prob (fun _ => a) := by
  rw [sequence_mass]
  let s : Finset (β × β) := {(a,a),(b,a)}
  have sub : s ⊆ Finset.univ := Finset.subset_univ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _))
  rw [show s = insert (a,a) {(b,a)} from rfl,Finset.sum_insert (by simp [ne]),Finset.sum_singleton]
  simp only [repeated_amplitude ν herm form,ite_true,ite_eq_right ne.symm,
    norm_mul,phase_unit,one_mul,mul_pow,amp_sq]
  exact le_rfl

theorem repeat_selects (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (ha : 0 < ν.prob a) (hb : 0 < ν.prob b) {t : ℝ}
    (eq : ((experiment ν herm t).seqDist 2).prob (fun _ => a) = ν.prob a * ν.prob a) :
    ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  have le := repeat_bound ν herm form ne t
  rw [eq,add_le_iff_nonpos_right] at le
  have h := nonpos_of_mul_nonpos_left le (mul_pos hb ha)
  have zero := le_antisymm h (sq_nonneg _)
  rw [sq_eq_zero_iff,norm_eq_zero,div_eq_zero_iff] at zero
  rw [← opposite α]
  linear_combination zero.resolve_right (by norm_num)

#print axioms amp_sq
#print axioms repeat_bound
#print axioms repeat_selects


variable [Nonempty β]

theorem pair_ceiling (herm : H.IsHermitian) (t : ℝ) :
    shannonEntropy ((experiment ProbDist.uniform herm t).seqDist 2) ≤
      2 * Real.log (Fintype.card β : ℝ) := by
  simpa [Fintype.card_fun,Real.log_pow] using
    shannonEntropy_le_log_card ((experiment ProbDist.uniform herm t).seqDist 2)

theorem maximal_iff (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (t : ℝ) :
    shannonEntropy ((experiment ProbDist.uniform herm t).seqDist 2) =
      2 * Real.log (Fintype.card β : ℝ) ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  constructor
  · intro sat
    let P := (experiment ProbDist.uniform herm t).seqDist 2
    have eq : shannonEntropy P = Real.log ((Finset.univ : Finset (Fin 2 → β)).card : ℝ) := by
      simpa [Fintype.card_fun,Real.log_pow,P] using sat
    have flat := (shannonEntropy_eq_log_card_iff P Finset.univ Finset.univ_nonempty
      (by simp)).mp eq (fun _ => a) (Finset.mem_univ _)
    apply repeat_selects ProbDist.uniform herm form ne
    · simp [ProbDist.uniform]; positivity
    · simp [ProbDist.uniform]; positivity
    · simpa [P,Fintype.card_fun,ProbDist.uniform,pow_two] using flat
  · intro res
    rw [phase_blind ProbDist.uniform herm (phase_unit (α+g) t) (exchange_flow herm form res),
      law,shannonEntropy_push_of_injective (two_readings le_rfl),
      shannonEntropy_prod,shannonEntropy_uniform,two_mul]

#print axioms pair_ceiling
#print axioms maximal_iff


/-- Entropy carried by two successive labels for a uniform product input. -/
def yieldPair (herm : H.IsHermitian) (t : ℝ) :=
  shannonEntropy ((experiment ProbDist.uniform herm t).seqDist 2)

theorem first_peak (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (coupled : g ≠ 0) :
    IsLeast {t : ℝ | 0 < t ∧ ∀ s : ℝ, 0 < s → yieldPair herm s ≤ yieldPair herm t}
      ((Real.pi / 2) / |g|) := by
  let τ := (Real.pi / 2) / |g|
  have posτ : 0 < τ := div_pos (by positivity) (abs_pos.mpr coupled)
  have hits : yieldPair herm τ = 2 * Real.log (Fintype.card β : ℝ) := by
    apply (maximal_iff herm form ne τ).mpr
    have step : |g| * τ = Real.pi / 2 := mul_div_cancel₀ _ (abs_pos.mpr coupled).ne'
    rcases lt_or_gt_of_ne coupled with neg|pos
    · rw [abs_of_neg neg] at step
      refine ⟨-1,?_⟩
      push_cast
      linarith
    · rw [abs_of_pos pos] at step
      exact ⟨0,by simpa using step⟩
  refine ⟨⟨posτ,fun s _ => (pair_ceiling herm s).trans_eq hits.symm⟩,?_⟩
  rintro t ⟨ht,best⟩
  have full := le_antisymm (pair_ceiling herm t) (hits.symm.trans_le (best τ posτ))
  obtain ⟨n,eq⟩ := (maximal_iff herm form ne t).mp full
  rw [div_le_iff₀' (abs_pos.mpr coupled),← abs_of_pos ht,← abs_mul,eq]
  rcases le_or_gt 0 n with hn|hn
  · have h : (0 : ℝ) ≤ n := by exact_mod_cast hn
    exact le_trans (le_add_of_nonneg_right (mul_nonneg h Real.pi_pos.le)) (le_abs_self _)
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

theorem area_peak (herm : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (t : ℝ) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    areaIntegral (outcomeProfile (experiment ProbDist.uniform herm t)) k 0 2 =
      4 * Real.log (Fintype.card β : ℝ) ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  have eq := outcomeProfile_area (experiment ProbDist.uniform herm t) hk unit (Nat.zero_le 2)
  rw [information,QuantumHistory.seqDist_eq_sum _ 0,Finset.range_zero,
    Finset.sum_empty,sub_zero] at eq
  rw [← maximal_iff herm form ne]
  constructor <;> intro h <;> linarith

#print axioms first_peak
#print axioms area_peak


namespace Three

abbrev bits := experiment ProbDist.uniformBit (hermitian (β := Bool)) (Real.pi / 4)

theorem quarter :
    bits.U 0 = ((1 - Complex.I)/2) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
      ((1 + Complex.I)/2) • flipOp Bool := by
  have form : generator Bool = ((1 : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
      ((-1 : ℝ) : ℂ) • flipOp Bool := by simp [generator,sub_eq_add_neg]
  change unitaryExp hermitian (Real.pi / 4) = _
  rw [split_flow hermitian form]
  have e : phaseAt (1 + -1) (Real.pi / 4) = 1 := by simp [phaseAt]
  have o : phaseAt (1 - -1) (Real.pi / 4) = -Complex.I := by
    rw [phaseAt,show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((1 - -1 : ℝ) : ℂ) =
      -(Real.pi / 2 * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
    simp
  rw [e,o,sub_neg_eq_add,sub_eq_add_neg]

def amp (n : ℕ) (b : Fin n → Bool) (i j : Bool) :=
  (bits.seqOp n b *ᵥ sqrtAmp (ProbDist.uniformBit.prod ProbDist.uniformBit)) (i,j)

theorem start (b : Fin 0 → Bool) (i j : Bool) : amp 0 b i j = 1/2 := by
  simp only [amp,QuantumHistory.seqOp,Matrix.one_mulVec,sqrtAmp,ProbDist.prod,
    ProbDist.uniformBit,ProbDist.uniform,Fintype.card_bool]
  rw [Real.sqrt_mul_self (by positivity)]
  push_cast
  ring

theorem next_amp (n : ℕ) (b : Fin (n+1) → Bool) (i j : Bool) :
    amp (n+1) b i j = if j = b (Fin.last n) then
      (1-Complex.I)/2 * amp n (Fin.init b) i j +
      (1+Complex.I)/2 * amp n (Fin.init b) j i else 0 := by
  unfold amp
  rw [QuantumHistory.seqOp,show bits.U n = bits.U 0 from rfl,quarter,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp [-Matrix.mulVec_mulVec,blockProj,Matrix.mulVec_diagonal,flip_vec,ite_mul,show bits.blk n = Prod.snd from rfl]

#print axioms quarter
#print axioms start
#print axioms next_amp


theorem first_amp (b : Fin 1 → Bool) (i j : Bool) :
    amp 1 b i j = if j = b 0 then 1/2 else 0 := by
  rw [next_amp,start,start,show Fin.last 0 = 0 from rfl]
  split <;> ring

def gain (x : ℂ) := (1-Complex.I)/2 * x
def crossGain (x : ℂ) := (1+Complex.I)/2 * x

theorem gain_norm (x : ℂ) :
    ‖gain x‖ ^ 2 = ‖x‖ ^ 2 / 2 ∧ ‖crossGain x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  simp only [gain,crossGain,norm_mul,mul_pow,Complex.sq_norm,Complex.normSq_div,
    Complex.normSq_sub,Complex.normSq_add]
  norm_num
  ring

theorem mass_step (n : ℕ) (b : Fin (n+2) → Bool) (i j : Bool) :
    ‖amp (n+2) b i j‖ ^ 2 = if j = b (Fin.last (n+1)) then
      (‖amp (n+1) (Fin.init b) i j‖ ^ 2 + ‖amp (n+1) (Fin.init b) j i‖ ^ 2)/2 else 0 := by
  rw [next_amp (n+1)]
  split
  · by_cases eq : i = j
    · subst i
      rw [show ∀ x : ℂ, (1-Complex.I)/2*x + (1+Complex.I)/2*x = x by intro x; ring]
      ring
    · by_cases h : i = Fin.init b (Fin.last n)
      · have zero : amp (n+1) (Fin.init b) i j = 0 := by
          rw [next_amp,ite_eq_right (by grind)]
        rw [zero,mul_zero,zero_add,norm_zero,zero_pow (by decide),zero_add]
        exact (gain_norm _).2
      · have zero : amp (n+1) (Fin.init b) j i = 0 := by rw [next_amp,ite_eq_right h]
        rw [zero,mul_zero,add_zero,norm_zero,zero_pow (by decide),add_zero]
        exact (gain_norm _).1
  · simp

#print axioms first_amp
#print axioms gain_norm
#print axioms mass_step


theorem constant_mass (n : ℕ) (b : Fin n → Bool) (i : Bool) :
    ‖amp n b i i‖ ^ 2 = if (fun _ => i) = b then 1/4 else 0 := by
  induction n with
  | zero =>
    rw [start,ite_eq_left (Subsingleton.elim _ _)]
    norm_num
  | succ n ih =>
    rw [next_amp]
    have eq : ((fun _ => i) = b) ↔ i = b (Fin.last n) ∧ (fun _ => i) = Fin.init b := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨h,e⟩
        funext l
        exact Fin.lastCases h (fun j => congrFun e j) l
    simp only [eq,show ∀ x : ℂ, (1-Complex.I)/2*x + (1+Complex.I)/2*x = x by intro x; ring]
    split
    · rename_i h
      rw [ih]
      simp [h]
    · rename_i h
      simp [h]

theorem mixed_mass (n : ℕ) (b : Fin n → Bool) :
    ‖amp n b false true‖ ^ 2 + ‖amp n b true false‖ ^ 2 = (1/2 : ℝ) ^ (n+1) := by
  induction n with
  | zero => norm_num [start]
  | succ n ih =>
    cases n with
    | zero =>
      rw [first_amp,first_amp]
      cases b 0 <;> norm_num
    | succ n =>
      rw [mass_step,mass_step]
      have h := ih (Fin.init b)
      cases b (Fin.last (n+1)) <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
        ite_true,ite_false,pow_succ] at * <;> linarith

theorem distribution (n : ℕ) (b : Fin n → Bool) :
    (bits.seqDist n).prob b = (1/2 : ℝ) ^ (n+1) +
      (if (fun _ => false) = b then 1/4 else 0) +
      (if (fun _ => true) = b then 1/4 else 0) := by
  rw [bits,sequence_mass]
  change ∑ i : Bool × Bool, ‖amp n b i.1 i.2‖ ^ 2 = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,constant_mass]
  linarith [mixed_mass n b]

#print axioms constant_mass
#print axioms mixed_mass
#print axioms distribution


theorem entropy (n : ℕ) (hn : 0 < n) :
    let u := (1/2 : ℝ) ^ (n+1)
    shannonEntropy (bits.seqDist n) =
      ((2 : ℝ)^n - 2) * Real.negMulLog u + 2 * Real.negMulLog (u + 1/4) := by
  intro u
  let lo := fun _ : Fin n => false
  let hi := fun _ : Fin n => true
  have ne : lo ≠ hi := fun h => Bool.false_ne_true (congrFun h ⟨0,hn⟩)
  let c := Real.negMulLog (u + 1/4) - Real.negMulLog u
  have term (b : Fin n → Bool) : Real.negMulLog ((bits.seqDist n).prob b) =
      Real.negMulLog u + (if lo = b then c else 0) + (if hi = b then c else 0) := by
    rw [distribution]
    change Real.negMulLog (u + (if lo = b then 1/4 else 0) +
      (if hi = b then 1/4 else 0)) = _
    by_cases h : lo = b
    · subst b; simp [ne.symm,c]
    · by_cases e : hi = b <;> simp [e,h,c]
  unfold shannonEntropy
  simp_rw [term]
  simp [Finset.sum_add_distrib,c]
  ring

theorem third_gain : 2 * Real.log 2 < shannonEntropy (bits.seqDist 3) := by
  rw [entropy 3 (by decide)]
  have lt := Real.log_lt_log (show (0 : ℝ) < 5^5 by norm_num)
    (show (5 : ℝ)^5 < 2^16 by norm_num)
  rw [Real.log_pow,Real.log_pow] at lt
  norm_num [Real.negMulLog] at lt ⊢
  ring_nf
  rw [show (16 : ℝ) = 2^4 by norm_num,Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_one]
  push_cast
  linarith

#print axioms entropy
#print axioms third_gain


theorem linear_lower (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (Real.log 2 / 4) ≤ shannonEntropy (bits.seqDist n) := by
  let u := (1/2 : ℝ) ^ (n+1)
  have size : (4 : ℝ) ≤ 2 ^ n := by
    exact le_trans (show (4 : ℝ) ≤ 2^2 by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
  have small : u ≤ 1/2 := by
    unfold u
    simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/2 by norm_num)
      (by norm_num) (show 1 ≤ n+1 by omega)
  have posU : 0 < u := by unfold u; positivity
  have nn := Real.negMulLog_nonneg posU.le (show u ≤ 1 by linarith)
  have extra := Real.negMulLog_nonneg (show 0 ≤ u + 1/4 by positivity)
    (show u + 1/4 ≤ 1 by linarith)
  have cancel : (2 : ℝ)^n * u = 1/2 := by
    unfold u
    rw [pow_succ,← mul_assoc,← mul_pow]
    norm_num
  have mass : (2 : ℝ)^n * Real.negMulLog u = ((n : ℝ)+1) * Real.log 2 / 2 := by
    have lu : Real.log u = -((n : ℝ)+1) * Real.log 2 := by
      unfold u
      rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
      push_cast
      ring
    rw [Real.negMulLog,lu]
    linear_combination ((n : ℝ)+1) * Real.log 2 * cancel
  rw [entropy n (by omega)]
  change _ ≤ ((2 : ℝ)^n - 2) * Real.negMulLog u + 2 * Real.negMulLog (u + 1/4)
  linarith [mul_nonneg (sub_nonneg.mpr size) nn,Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

#print axioms linear_lower


theorem growth : Tendsto (fun n => shannonEntropy (bits.seqDist n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (show 0 < Real.log 2 / 4 from div_pos (Real.log_pos (by norm_num)) (by norm_num)))
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact linear_lower n hn

theorem heat_growth (R : QuantumCutRecord B (Bool × Bool) Bool M) (same : R.hist = bits) :
    Tendsto (fun n => R.toHistory.heat 0 n / B.kT) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_atTop_add_const_right _ (-Real.log (Fintype.card M : ℝ)) growth)
  have lower := required bits B R same (Nat.zero_le n)
  rw [information,budget,bits.seqDist_eq_sum 0,Finset.range_zero,Finset.sum_empty,sub_zero] at lower
  linarith [shannonEntropy_le_log_card (R.toHistory.record n),
    shannonEntropy_nonneg (R.toHistory.record 0)]

theorem resonant_entropy (n : ℕ) (hn : 2 ≤ n) :
    shannonEntropy ((run ProbDist.uniformBit).seqDist n) = 2 * Real.log 2 := by
  rw [law,shannonEntropy_push_of_injective (two_readings hn),shannonEntropy_prod,
    shannonEntropy_uniformBit,two_mul]

theorem reversal_at_three :
    shannonEntropy (bits.seqDist 2) < shannonEntropy ((run ProbDist.uniformBit).seqDist 2) ∧
    ∀ n : ℕ, 3 ≤ n →
      shannonEntropy ((run ProbDist.uniformBit).seqDist n) < shannonEntropy (bits.seqDist n) := by
  constructor
  · rw [resonant_entropy 2 le_rfl]
    have le := pair_ceiling (hermitian (β := Bool)) (Real.pi / 4)
    rw [Fintype.card_bool,Nat.cast_ofNat] at le
    refine lt_of_le_of_ne le ?_
    intro eq
    have form : generator Bool = ((1 : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        ((-1 : ℝ) : ℂ) • flipOp Bool := by simp [generator,sub_eq_add_neg]
    have res := (maximal_iff hermitian form Bool.false_ne_true _).mp eq
    have zero := (transfer_iff hermitian form Bool.false_ne_true _).mpr res
    linarith [earliest Bool.false_ne_true (by positivity) zero,Real.pi_pos]
  · intro n hn
    rw [resonant_entropy n (by omega)]
    have nn := Finset.sum_nonneg (s := Finset.Ico 3 n)
      (fun i _ => condEntropy_nonneg (bits.seqJoint i))
    rw [(bits.entropy_stretch_le hn).2] at nn
    exact third_gain.trans_le (sub_nonneg.mp nn)

theorem geometric_limit {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∃ L, Tendsto (affineClock (outcomeProfile bits)) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare (outcomeProfile bits) (ray k t)) atTop atTop := by
  apply forced_endpoint _ hk unit _ _ growth
  · intro s
    exact convergence _ (by decide) _ hk
  · intro n
    have eq := outcomeProfile_area bits hk unit (Nat.zero_le n)
    rw [information,bits.seqDist_eq_sum 0,Finset.range_zero,Finset.sum_empty,sub_zero] at eq
    linarith

#print axioms growth
#print axioms heat_growth
#print axioms resonant_entropy
#print axioms reversal_at_three
#print axioms geometric_limit

end Three


namespace Partial

omit [Nonempty β]

def firstTwo : (n : ℕ) → (Fin (n+2) → β) → (Fin 2 → β)
  | 0, s => s
  | n+1, s => firstTwo n (Fin.init s)

theorem marginal (G : QuantumHistory (β × β) β) (n : ℕ) :
    pushDist (firstTwo n) (G.seqDist (n+2)) = G.seqDist 2 := by
  induction n with
  | zero => exact pushDist_id' _
  | succ n ih =>
    rw [show (firstTwo (β := β) (n+1)) = firstTwo n ∘ Fin.init from rfl,
      ← pushDist_pushDist,G.seqDist_init,ih]

variable (herm : H.IsHermitian) (t : ℝ) {A D : ℂ}

def amp (n : ℕ) (s : Fin n → β) :=
  (experiment ν herm t).seqOp n s *ᵥ sqrtAmp (ν.prod ν)

theorem step (flow : unitaryExp herm t =
    A • (1 : Matrix (β × β) (β × β) ℂ) + D • flipOp β)
    (n : ℕ) (s : Fin (n+1) → β) (i : β × β) :
    amp ν herm t (n+1) s i = if i.2 = s (Fin.last n) then
      A * amp ν herm t n (Fin.init s) i + D * amp ν herm t n (Fin.init s) i.swap else 0 := by
  unfold amp
  rw [QuantumHistory.seqOp,show (experiment ν herm t).U n = unitaryExp herm t from rfl,flow,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp [-Matrix.mulVec_mulVec,blockProj,Matrix.mulVec_diagonal,flip_vec,ite_mul,
    show (experiment ν herm t).blk n = Prod.snd from rfl]

def localized (v : β × β → ℂ) (i : β × β) :=
  i.1 ≠ i.2 ∧ ∀ j, j ≠ i → v j = 0

theorem single_mass {n : ℕ} {s : Fin n → β} {i : β × β}
    (loc : localized (amp ν herm t n s) i) :
    ((experiment ν herm t).seqDist n).prob s = ‖amp ν herm t n s i‖ ^ 2 := by
  rw [sequence_mass,Finset.sum_eq_single i]
  · rfl
  · intro j _ h
    change ‖amp ν herm t n s j‖ ^ 2 = 0
    simp [loc.2 j h]
  · simp

omit [Fintype β] in
theorem advance {v w : β × β → ℂ} {i : β × β} (c : β) (loc : localized v i)
    (eq : ∀ j, w j = if j.2 = c then A * v j + D * v j.swap else 0) :
    ∃ j, localized w j ∧ ‖w j‖ ^ 2 ≤ max (‖A‖ ^ 2) (‖D‖ ^ 2) * ‖v i‖ ^ 2 := by
  have ne := loc.1
  have off := loc.2
  have zero : v i.swap = 0 := off _ (fun h => ne (congrArg Prod.snd h))
  by_cases h : i.2 = c
  · refine ⟨i,⟨ne,fun j hj => ?_⟩,?_⟩
    · rw [eq,off j hj]
      split
      · rw [off j.swap (by grind [Prod.swap])]
        ring
      · rfl
    · rw [eq,ite_eq_left h,zero,mul_zero,add_zero,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · refine ⟨i.swap,⟨ne.symm,fun j hj => ?_⟩,?_⟩
    · rw [eq,off j.swap (by grind [Prod.swap])]
      split
      · rw [off j (by grind)]
        ring
      · rfl
    · rw [eq,zero,Prod.swap_swap]
      split
      · rw [mul_zero,zero_add,norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      · simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
        positivity

#print axioms marginal
#print axioms step
#print axioms single_mass
#print axioms advance


variable (flow : unitaryExp herm t =
    A • (1 : Matrix (β × β) (β × β) ℂ) + D • flipOp β)

include flow

theorem change_pair {a b : β} (ne : a ≠ b) :
    localized (amp ν herm t 2 ![a,b]) (a,b) ∧
    ((experiment ν herm t).seqDist 2).prob ![a,b] =
      ‖D‖ ^ 2 * (‖A+D‖ ^ 2 * (ν.prob b * ν.prob a)) := by
  have one (i : β × β) : amp ν herm t 1 (Fin.init ![a,b]) i =
      if i.2 = a then (A+D) * sqrtAmp (ν.prod ν) i else 0 := by
    rw [step ν herm t flow]
    have sym : sqrtAmp (ν.prod ν) i.swap = sqrtAmp (ν.prod ν) i := by
      simp [sqrtAmp,ProbDist.prod,mul_comm]
    simp only [amp,QuantumHistory.seqOp,Matrix.one_mulVec,sym,add_mul]
    rfl
  have loc : localized (amp ν herm t 2 ![a,b]) (a,b) := by
    refine ⟨ne,?_⟩
    rintro ⟨i,j⟩ h
    rw [step ν herm t flow,one,one,show (![a,b] : Fin 2 → β) (Fin.last 1) = b from rfl]
    simp only [Prod.swap_prod_mk]
    grind
  refine ⟨loc,?_⟩
  rw [single_mass ν herm t loc,step ν herm t flow,one,one,
    show (![a,b] : Fin 2 → β) (Fin.last 1) = b from rfl]
  simp [ne.symm,mul_pow,amp_sq]

theorem decay {s : Fin 2 → β} {i : β × β} (loc : localized (amp ν herm t 2 s) i)
    (n : ℕ) (u : Fin (n+2) → β) (h : firstTwo n u = s) :
    ∃ j, localized (amp ν herm t (n+2) u) j ∧
      ‖amp ν herm t (n+2) u j‖ ^ 2 ≤ (max (‖A‖ ^ 2) (‖D‖ ^ 2)) ^ n := by
  induction n with
  | zero =>
    change u = s at h
    subst u
    refine ⟨i,loc,?_⟩
    rw [← single_mass ν herm t loc,pow_zero]
    exact ProbDist.prob_le_one _ _
  | succ n ih =>
    obtain ⟨j,hj,bound⟩ := ih (Fin.init u) h
    obtain ⟨k,hk,le⟩ := advance (u (Fin.last (n+2))) hj (step ν herm t flow (n+2) u)
    exact ⟨k,hk,le.trans (by rw [pow_succ' _ n]; exact mul_le_mul_of_nonneg_left bound ((sq_nonneg _).trans (le_max_left _ _)))⟩

#print axioms change_pair
#print axioms decay


omit flow in
theorem entropy_bound (G : QuantumHistory (β × β) β) (s : Fin 2 → β)
    (n : ℕ) {r : ℝ}
    (small : ∀ u, firstTwo n u = s → (G.seqDist (n+2)).prob u ≤ r ^ n) :
    (n : ℝ) * ((G.seqDist 2).prob s * (-Real.log r)) ≤ shannonEntropy (G.seqDist (n+2)) := by
  rw [show (n : ℝ) * ((G.seqDist 2).prob s * (-Real.log r)) =
      (G.seqDist 2).prob s * (-Real.log (r ^ n)) by rw [Real.log_pow]; ring,
    ← marginal G n,pushDist_prob,Finset.sum_mul,Finset.sum_filter,shannonEntropy]
  apply Finset.sum_le_sum
  intro u _
  let P := G.seqDist (n+2)
  have nn := P.nonneg u
  split
  next h =>
    rcases nn.eq_or_lt with zero|lt
    · change P.prob u * _ ≤ Real.negMulLog (P.prob u)
      simp [← zero,Real.negMulLog]
    · have le := Real.log_le_log lt (small u h)
      unfold Real.negMulLog
      linarith [mul_le_mul_of_nonneg_left le nn]
  next => exact Real.negMulLog_nonneg nn (P.prob_le_one u)

theorem growth {a b : β} (ne : a ≠ b) (ha : 0 < ν.prob a) (hb : 0 < ν.prob b)
    (mix : D ≠ 0) (unit : ‖A+D‖ = 1) (lt : max (‖A‖ ^ 2) (‖D‖ ^ 2) < 1) :
    Tendsto (fun n => shannonEntropy ((experiment ν herm t).seqDist n)) atTop atTop := by
  let G := experiment ν herm t
  obtain ⟨loc,eq⟩ := change_pair ν herm t flow ne
  have pos : 0 < (G.seqDist 2).prob ![a,b] := by
    unfold G
    rw [eq,unit]
    positivity
  have pr : 0 < max (‖A‖ ^ 2) (‖D‖ ^ 2) :=
    lt_of_lt_of_le (by positivity : 0 < ‖D‖ ^ 2) (le_max_right _ _)
  rw [← tendsto_add_atTop_iff_nat 2]
  refine tendsto_atTop_mono (fun n => entropy_bound G ![a,b] n (r := max (‖A‖ ^ 2) (‖D‖ ^ 2)) ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos pos (neg_pos.mpr (Real.log_neg pr lt))))
  intro u h
  obtain ⟨j,hj,bound⟩ := decay ν herm t flow loc n u h
  exact (single_mass ν herm t hj).le.trans bound

#print axioms entropy_bound
#print axioms growth


omit flow

theorem weights (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(x+y)/2‖ ^ 2 + ‖(x-y)/2‖ ^ 2 = 1 := by
  simp only [Complex.sq_norm,Complex.normSq_div,Complex.normSq_add,Complex.normSq_sub]
  rw [← Complex.sq_norm,← Complex.sq_norm,hx,hy]
  norm_num
  ring

variable {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (ha : 0 < ν.prob a) (hb : 0 < ν.prob b)
    (mix : unitaryExp herm t (a,b) (b,a) ≠ 0)

include form ne ha hb mix

theorem partial_growth (stay : unitaryExp herm t (a,b) (a,b) ≠ 0) :
    Tendsto (fun n => shannonEntropy ((experiment ν herm t).seqDist n)) atTop atTop := by
  rw [split_flow herm form] at mix stay
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,flipOp,
    Matrix.of_apply,Prod.swap_prod_mk,Prod.mk.injEq,ne,ne.symm,ite_false,
    mul_zero,zero_add,add_zero,ite_true,mul_one,and_self] at mix stay
  apply growth ν herm t (split_flow herm form t) ne ha hb mix
  · rw [show ∀ x y : ℂ, (x+y)/2 + (x-y)/2 = x by intros; ring,phase_unit]
  · have eq := weights _ _ (phase_unit (α+g) t) (phase_unit (α-g) t)
    exact max_lt (by linarith [sq_pos_of_pos (norm_pos_iff.mpr mix)])
      (by linarith [sq_pos_of_pos (norm_pos_iff.mpr stay)])

theorem heat_growth (stay : unitaryExp herm t (a,b) (a,b) ≠ 0)
    (R : QuantumCutRecord B (β × β) β M) (same : R.hist = experiment ν herm t) :
    Tendsto (fun n => R.toHistory.heat 0 n / B.kT) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_atTop_add_const_right _ (-Real.log (Fintype.card M : ℝ))
      (partial_growth ν herm t form ne ha hb mix stay))
  have lower := required (experiment ν herm t) B R same (Nat.zero_le n)
  rw [information,budget,QuantumHistory.seqDist_eq_sum _ 0,Finset.range_zero,
    Finset.sum_empty,sub_zero] at lower
  linarith [shannonEntropy_le_log_card (R.toHistory.record n),
    shannonEntropy_nonneg (R.toHistory.record 0)]

#print axioms weights
#print axioms partial_growth
#print axioms heat_growth


/-- Bounded cumulative heat and nonzero exchange force a resonance.
This selects a phase class, leaving the coupling and sampling interval linked. -/
theorem resonance_of_bounded_heat
    (R : QuantumCutRecord B (β × β) β M) (same : R.hist = experiment ν herm t)
    (bound : ∃ C : ℝ, ∀ n : ℕ, R.toHistory.heat 0 n / B.kT ≤ C) :
    ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  apply (transfer_iff herm form ne t).mp
  by_contra stay
  obtain ⟨C,hC⟩ := bound
  obtain ⟨n,hn⟩ := ((heat_growth (B := B) ν herm t form ne ha hb mix stay R same).eventually
    (eventually_gt_atTop C)).exists
  exact (hC n).not_gt hn

/-- This conclusion uses the specified conformal response to outcome entropy. -/
theorem geometric_limit (stay : unitaryExp herm t (a,b) (a,b) ≠ 0)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    let G := experiment ν herm t
    (∃ L, Tendsto (affineClock (outcomeProfile G)) atTop (𝓝 L)) ∧
      Tendsto (fun s => ricciSquare (outcomeProfile G) (ray k s)) atTop atTop := by
  intro G
  apply forced_endpoint _ hk unit _ _ (partial_growth ν herm t form ne ha hb mix stay)
  · intro s
    exact convergence _ (by decide) _ hk
  · intro n
    have eq := outcomeProfile_area G hk unit (Nat.zero_le n)
    rw [information,G.seqDist_eq_sum 0,Finset.range_zero,Finset.sum_empty,sub_zero] at eq
    linarith

#print axioms resonance_of_bounded_heat
#print axioms geometric_limit

end Partial


namespace ThermalSelection

omit [Nonempty β]

variable (herm : H.IsHermitian) (t : ℝ) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (res : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)

include form res

theorem free_pair (n : ℕ) :
    ((record (experiment ν herm t) B blank 2 2).toHistory.proc n).heat = 0 := by
  have lawEq := phase_blind ν herm (phase_unit (α+g) t) (exchange_flow herm form res)
  have eq := sufficient_pair B blank ν n
  simp only [QuantumCutRecord.toHistory,record,tightProcess,
    QuantumHistory.recJoint,QuantumHistory.recLaw,lawEq] at eq ⊢
  exact eq

def asExchange (R : QuantumCutRecord B (β × β) β M)
    (same : R.hist = experiment ν herm t)
    (eq : ∀ n, (experiment ν herm t).seqDist n = (run ν).seqDist n) :
    QuantumCutRecord B (β × β) β M where
  hist := run ν
  init := R.init
  u := R.u
  slot := R.slot
  proc := R.proc
  initial_eq n := by rw [R.initial_eq,same]; unfold QuantumHistory.recJoint; rw [eq]
  final_eq n := by rw [R.final_eq,same]; unfold QuantumHistory.recLaw; rw [eq]

theorem accumulated (R : QuantumCutRecord B (β × β) β M)
    (same : R.hist = experiment ν herm t) (n : ℕ) :
    (n : ℝ) * (2 * shannonEntropy ν - Real.log (Fintype.card M : ℝ)) ≤
      R.toHistory.heat 0 (2*n) / B.kT := by
  induction n with
  | zero => simp [CorrRecordHistory.heat]
  | succ n ih =>
    let S := asExchange B ν herm t R same
      (phase_blind ν herm (phase_unit (α+g) t) (exchange_flow herm form res))
    have step := Exchange.bound B ν S (show S.hist = run ν from rfl) (2*n)
    have eq : S.toHistory.heat (2*n) (2*n+2) = R.toHistory.heat (2*n) (2*n+2) := by
      unfold CorrRecordHistory.heat
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [eq] at step
    rw [Nat.cast_succ,add_mul,one_mul,Nat.mul_succ]
    have plus := add_le_add ih step
    rw [← add_div,CorrRecordHistory.heat,CorrRecordHistory.heat,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)] at plus
    exact plus

#print axioms free_pair
#print axioms accumulated


omit res in
theorem capacity [Nonempty β] {a b : β} (ne : a ≠ b)
    (mix : unitaryExp herm t (a,b) (b,a) ≠ 0)
    (R : QuantumCutRecord B (β × β) β M)
    (same : R.hist = experiment ProbDist.uniform herm t)
    (upper : ∃ C : ℝ, ∀ n : ℕ, R.toHistory.heat 0 n / B.kT ≤ C) :
    (∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) ∧ Fintype.card β ^ 2 ≤ Fintype.card M := by
  have pos (x : β) : 0 < (ProbDist.uniform (Ω := β)).prob x := by
    simp [ProbDist.uniform]
    positivity
  have hit := Partial.resonance_of_bounded_heat (B := B) ProbDist.uniform herm t form ne
    (pos a) (pos b) mix R same upper
  refine ⟨hit,?_⟩
  by_contra! small
  have size : (Fintype.card M : ℝ) < (Fintype.card β : ℝ) ^ 2 := by exact_mod_cast small
  have gap := Real.log_lt_log R.init.card_pos_real size
  rw [Real.log_pow] at gap
  norm_num at gap
  obtain ⟨C,hC⟩ := upper
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (2 * Real.log (Fintype.card β : ℝ) -
    Real.log (Fintype.card M : ℝ)))
  have le := accumulated B ProbDist.uniform herm t form hit R same n
  rw [shannonEntropy_uniform] at le
  exact ((div_lt_iff₀ (sub_pos.mpr gap)).mp hn).not_ge (le.trans (hC _))

#print axioms capacity


omit form res

universe uRec

/-- A single finite recorder operates for all time with a fixed bound on total heat. -/
def Feasible {γ : Type uRec} [Fintype γ] [DecidableEq γ] (bath : ThermalBath)
    (G : QuantumHistory (γ × γ) γ) (slots : ℕ) : Prop :=
  ∃ (S : Type uRec) (_ : Fintype S) (_ : DecidableEq S),
    Fintype.card S ≤ slots ∧ ∃ R : QuantumCutRecord bath (γ × γ) γ S,
      R.hist = G ∧ ∃ C : ℝ, ∀ n : ℕ, R.toHistory.heat 0 n / bath.kT ≤ C

include form

theorem feasible_pair (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)
    {slots : ℕ} (size : Fintype.card β ^ 2 ≤ slots) (initial : β) :
    Feasible B (experiment ν herm t) slots := by
  let R := record (experiment ν herm t) B initial 2 2
  refine ⟨Fin 2 → β,inferInstance,inferInstance,?_,R,rfl,0,?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin] using size
  · intro n
    have zero : ∀ i, (R.toHistory.proc i).heat = 0 := free_pair B initial ν herm t form hit
    simp [CorrRecordHistory.heat,zero]

/-- Sharp memory and timing criterion for uniform input and nonzero transfer. -/
theorem feasible_iff [Nonempty β] {a b : β} (ne : a ≠ b)
    (mix : unitaryExp herm t (a,b) (b,a) ≠ 0) (slots : ℕ) :
    Feasible B (experiment ProbDist.uniform herm t) slots ↔
      (∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) ∧ Fintype.card β ^ 2 ≤ slots := by
  constructor
  · rintro ⟨S,fs,ds,size,R,same,upper⟩
    obtain ⟨hit,lower⟩ := capacity B herm t form ne mix R same upper
    exact ⟨hit,lower.trans size⟩
  · rintro ⟨hit,size⟩
    exact feasible_pair B ProbDist.uniform herm t form hit size a

#print axioms feasible_pair
#print axioms feasible_iff


/-- In the outcome-driven conformal model, even a bounded tail of the area
integral forces complete exchange. At resonance the tail vanishes identically. -/
theorem bounded_area_iff {a b : β} (ne : a ≠ b) (ha : 0 < ν.prob a) (hb : 0 < ν.prob b)
    (mix : unitaryExp herm t (a,b) (b,a) ≠ 0) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      areaIntegral (outcomeProfile (experiment ν herm t)) k 2 n ≤ C) ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  constructor
  · rintro ⟨C,hC⟩
    apply (transfer_iff herm form ne t).mp
    by_contra stay
    have grow := Partial.partial_growth ν herm t form ne ha hb mix stay
    obtain ⟨n,hn,large⟩ := ((eventually_ge_atTop 2).and (grow.eventually
      (eventually_gt_atTop (C/2 + shannonEntropy ((experiment ν herm t).seqDist 2))))).exists
    have eq := outcomeProfile_area (experiment ν herm t) hk unit hn
    rw [information] at eq
    linarith [hC n hn]
  · intro hit
    refine ⟨0,fun n hn => ?_⟩
    have sy := (isotropic_iff herm ne).mpr ⟨α,g,form⟩
    have zero := (transfer_iff herm form ne t).mpr hit
    let phase := fun _ : β × β => (1 : ℂ)
    have one : ∀ i, ‖phase i‖ = 1 := fun _ => norm_one
    rw [selected_geometry ν herm sy ne zero,same_geometry ν phase one,
      area_stationary ν phase one hk unit le_rfl hn]

theorem heat_area_iff [Nonempty β] {a b : β} (ne : a ≠ b)
    (mix : unitaryExp herm t (a,b) (b,a) ≠ 0) (slots : ℕ)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Feasible B (experiment ProbDist.uniform herm t) slots ↔
      (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        areaIntegral (outcomeProfile (experiment ProbDist.uniform herm t)) k 2 n ≤ C) ∧
        Fintype.card β ^ 2 ≤ slots := by
  have pos (x : β) : 0 < (ProbDist.uniform (Ω := β)).prob x := by
    simp [ProbDist.uniform]
    positivity
  rw [feasible_iff B herm t form ne mix slots,
    bounded_area_iff ProbDist.uniform herm t form ne (pos a) (pos b) mix hk unit]

#print axioms bounded_area_iff
#print axioms heat_area_iff

end ThermalSelection


namespace Program

section
omit [Nonempty β] [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M]

/-- A representation respects composition and identity on the entire memory,
and intertwines the action on every encoded state. -/
def Represents (q : β × β → M) : Prop :=
  ∃ act : Equiv.Perm (β × β) →* Equiv.Perm M, Function.Injective act ∧
    ∀ p x, act p (q x) = q (p x)

def Tracks (q : β × β → M) : Prop :=
  ∃ update : M → M, ∀ x, update (q x) = q x.swap

theorem faithful {q : β × β → M} (h : Function.Injective q) : Represents q := by
  classical
  let e := Equiv.ofInjective q h
  refine ⟨Equiv.Perm.extendDomainHom e,Equiv.Perm.extendDomainHom_injective e,?_⟩
  intro p x
  exact Equiv.Perm.extendDomain_apply_image p e x

theorem tracks {q : β × β → M} (h : Represents q) : Tracks q := by
  obtain ⟨act,_,comm⟩ := h
  exact ⟨act (Equiv.prodComm β β),comm _⟩

theorem decode {q : β × β → M} (read : M → β) (visible : ∀ x, read (q x) = x.2)
    (h : Tracks q) : Function.Injective q := by
  obtain ⟨u,hu⟩ := h
  have left (x : β × β) : read (u (q x)) = x.1 := by rw [hu,visible]; rfl
  intro x y eq
  exact Prod.ext (by rw [← left x,eq,left]) (by rw [← visible x,eq,visible])

theorem tracks_iff {q : β × β → M} (read : M → β) (visible : ∀ x, read (q x) = x.2) :
    Tracks q ↔ Represents q := ⟨fun h => faithful (decode read visible h),tracks⟩

/-- Two histories meet at the same observed value and separate under the same swap. -/
theorem fork {a b : β} (ne : a ≠ b) (c : β) :
    (a,c).2 = (b,c).2 ∧ (a,c).swap.2 ≠ (b,c).swap.2 ∧
      ¬ Tracks (Prod.snd : β × β → β) := by
  refine ⟨rfl,ne,?_⟩
  intro h
  exact ne (congrArg Prod.fst (decode id (fun _ => rfl) h
    (show (a,c).2 = (b,c).2 from rfl)))

#print axioms faithful
#print axioms tracks
#print axioms decode
#print axioms tracks_iff
#print axioms fork


/-- Direction of deterministic postprocessing, with the same underlying histories. -/
def Factors {X Y Z : Type*} (q : X → Y) (r : X → Z) := ∃ f : Y → Z, ∀ x, f (q x) = r x

theorem compose {X Y Z W : Type*} {q : X → Y} {r : X → Z} {s : X → W}
    (h : Factors q r) (k : Factors r s) : Factors q s := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨g ∘ f,fun x => by rw [Function.comp_apply,hf,hg]⟩

/-- After discarding the earlier reading no deterministic continuation of
the retained value alone can recover a memory that tracks the exchange. -/
theorem strict_loss {q : β × β → M} (read : M → β) (visible : ∀ x, read (q x) = x.2)
    (h : Tracks q) {a b : β} (ne : a ≠ b) {Z : Type*} {r : β × β → Z}
    (post : Factors Prod.snd r) : Factors q r ∧ ¬ Factors r q := by
  refine ⟨compose ⟨read,visible⟩ post,?_⟩
  intro back
  obtain ⟨f,hf⟩ := compose post back
  have eq : q (a,a) = q (b,a) := (hf (a,a)).symm.trans (hf (b,a))
  exact ne (congrArg Prod.fst (decode read visible h eq))

def cells (init : β) (x : β × β) :=
  cutMemAt (write 2 2) 2 (fun _ => init) (word alternate 2 x)

theorem contents (init : β) (x : β × β) :
    cells init x 0 = x.1 ∧ cells init x 1 = x.2 := by
  constructor <;> rfl

theorem cells_program (init : β) : Represents (cells init) := by
  apply faithful
  intro x y eq
  apply Prod.ext
  · exact congrFun eq 0
  · exact congrFun eq 1

#print axioms compose
#print axioms strict_loss
#print axioms contents
#print axioms cells_program

end

omit [Nonempty β]

open ThermalSelection

theorem rolling_swap (herm : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) (n : ℕ) :
    ((rolling (experiment ν herm t) B blank).toHistory.proc (n+1)).heat =
      B.kT * shannonEntropy ν := by
  let phase := fun _ : β × β => (1 : ℂ)
  have one : ∀ i, ‖phase i‖ = 1 := fun _ => norm_one
  have eq (m : ℕ) : (experiment ν herm t).seqDist m = (alternating ν phase one).seqDist m :=
    (phase_blind ν herm (phase_unit (α+g) t) (exchange_flow herm form hit) m).trans
      (same_law ν phase one m)
  have cost := rolling_cost B blank ν phase one n
  simp only [QuantumCutRecord.toHistory,rolling,tightProcess,
    QuantumHistory.recJoint,QuantumHistory.recLaw,eq] at cost ⊢
  exact cost

#print axioms rolling_swap


/-- At resonance the thermal threshold coincides with the least capacity for
a readable representation. This is existential on both sides. -/
theorem feasible_iff_program [Nonempty β] (herm : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)
    {a b : β} (ne : a ≠ b) (slots : ℕ) :
    Feasible B (experiment ProbDist.uniform herm t) slots ↔
      ∃ (q : β × β → Fin slots) (read : Fin slots → β),
        (∀ x, read (q x) = x.2) ∧ Represents q := by
  have mix : unitaryExp herm t (a,b) (b,a) ≠ 0 := by
    rw [exchange_flow herm form hit]
    simp [flipOp,phaseAt,Complex.exp_ne_zero]
  rw [feasible_iff B herm t form ne mix slots]
  constructor
  · rintro ⟨_,size⟩
    have le : Fintype.card (β × β) ≤ Fintype.card (Fin slots) := by
      simpa [sq] using size
    obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le le
    refine ⟨q,Prod.snd ∘ Function.invFun q,?_,faithful q.injective⟩
    intro x
    rw [Function.comp_apply,Function.leftInverse_invFun q.injective x]
  · rintro ⟨q,read,visible,act⟩
    have le := Fintype.card_le_of_injective q (decode read visible (tracks act))
    exact ⟨hit,by simpa [sq] using le⟩

#print axioms feasible_iff_program

end Program


namespace Control

omit [Nonempty β]

abbrev Op (X : Type*) := Matrix X X ℂ

/-- Finite coherent pulse sequences. Each pulse may choose its own duration
and generator in the allowed class. There are no intermediate readings. -/
inductive Circuit {X : Type*} [Fintype X] [DecidableEq X] (allow : Op X → Prop) :
    Op X → Prop where
  | idle : Circuit allow 1
  | pulse {U K : Op X} (prev : Circuit allow U) (ok : allow K)
      (herm : K.IsHermitian) (t : ℝ) (pos : 0 < t) :
      Circuit allow (unitaryExp herm t * U)

/-- Phases of individual columns are immaterial to a basis reading. -/
def Routes {X : Type*} (U : Op X) (p : Equiv.Perm X) :=
  ∀ x y, U y x ≠ 0 ↔ y = p x

theorem span {a b : β} (ne : a ≠ b) {U : Op (β × β)} (c : Circuit Isotropic U) :
    ∃ A D : ℂ, U = A • (1 : Op (β × β)) + D • flipOp β := by
  induction c with
  | idle => exact ⟨1,0,by simp⟩
  | @pulse U K _ ok herm t _ ih =>
    obtain ⟨A,D,rfl⟩ := ih
    obtain ⟨α,g,form⟩ := (isotropic_iff herm ne).mp ok
    rw [split_flow herm form]
    let E := (phaseAt (α+g) t + phaseAt (α-g) t)/2
    let F := (phaseAt (α+g) t - phaseAt (α-g) t)/2
    refine ⟨E*A + F*D,E*D + F*A,?_⟩
    apply Matrix.ext_of_mulVec_single
    intro j
    funext i
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,flip_vec,Prod.swap_swap]
    unfold E F
    ring

theorem classify_routes {a b : β} (ne : a ≠ b) {U : Op (β × β)}
    (c : Circuit Isotropic U) {p : Equiv.Perm (β × β)} (route : Routes U p) :
    p = 1 ∨ p = Equiv.prodComm β β := by
  obtain ⟨A,D,eq⟩ := span ne c
  by_cases z : A = 0
  · right
    ext x : 1
    have h := (route x (p x)).mpr rfl
    by_contra miss
    have off : (p x).swap ≠ x := fun e => miss (by
      change p x ≠ x.swap at miss
      simpa using congrArg Prod.swap e)
    simp [eq,z,flipOp,off] at h
  · have zero : D = 0 := by
      by_contra nz
      have ha := (route (a,b) (a,b)).mp (by simp [eq,flipOp,ne.symm,z])
      have hb := (route (a,b) (b,a)).mp (by simp [eq,flipOp,ne.symm,nz])
      exact ne (congrArg Prod.fst (ha.trans hb.symm))
    left
    ext x : 1
    exact ((route x x).mp (by simp [eq,zero,z])).symm

#print axioms span
#print axioms classify_routes


theorem isotropic_iff_routes {a b : β} (ne : a ≠ b) (p : Equiv.Perm (β × β)) :
    (∃ U, Circuit Isotropic U ∧ Routes U p) ↔ p = 1 ∨ p = Equiv.prodComm β β := by
  constructor
  · rintro ⟨_,c,h⟩
    exact classify_routes ne c h
  · rintro (rfl|rfl)
    · exact ⟨1,.idle,by intro x y; simp [Matrix.one_apply]⟩
    · have ok : Isotropic (generator β) := (isotropic_iff hermitian ne).mpr
        ⟨1,-1,by simp [generator,sub_eq_add_neg]⟩
      have c := Circuit.pulse Circuit.idle ok hermitian (Real.pi/2) (by positivity)
      rw [half_period,mul_one] at c
      refine ⟨_,c,?_⟩
      intro x y
      have eq : y.swap = x ↔ y = x.swap :=
        ⟨fun h => by rw [← h,Prod.swap_swap],fun h => by rw [h,Prod.swap_swap]⟩
      simp [flipOp,eq]

#print axioms isotropic_iff_routes

variable {X : Type*} [Fintype X] [DecidableEq X]

def edge (x y : X) : Op X := Matrix.of fun i j => if Equiv.swap x y i = j then 1 else 0

def drive (x y : X) : Op X := 1 - edge x y

def Allowed (links : X → X → Prop) (K : Op X) :=
  ∃ x y, links x y ∧ K = drive x y

omit [Fintype X] in
theorem selfAdj (x y : X) : (drive x y).IsHermitian := by
  apply Matrix.isHermitian_one.sub
  ext i j
  have eq : Equiv.swap x y j = i ↔ Equiv.swap x y i = j :=
    ⟨fun e => by rw [← e,Equiv.swap_apply_self],fun e => by rw [← e,Equiv.swap_apply_self]⟩
  simp [edge,Matrix.conjTranspose_apply,eq]

theorem edge_vec (x y : X) (v : X → ℂ) (i : X) :
    (edge x y *ᵥ v) i = v (Equiv.swap x y i) := by
  simp [edge,Matrix.mulVec,dotProduct,ite_mul]

theorem pulse_vec (x y : X) (v : X → ℂ) (t : ℝ) :
    let u := edge x y *ᵥ v
    unitaryExp (selfAdj x y) t *ᵥ v =
      (2 : ℂ)⁻¹ • ((v+u) + phaseAt 2 t • (v-u)) := by
  intro u
  have plus : drive x y *ᵥ (v + u) = 0 := by
    rw [drive,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,edge_vec,add_comm]
  have minus : drive x y *ᵥ (v - u) = ((2 : ℝ) : ℂ) • (v - u) := by
    rw [drive,Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,edge_vec]
    ring
  have hp := unitaryExp_mulVec_of_zero (selfAdj x y) plus t
  have hm := unitaryExp_mulVec_of_eigen (selfAdj x y) minus t
  rw [Matrix.mulVec_add] at hp
  rw [Matrix.mulVec_sub] at hm
  funext i
  have p := congrFun hp i
  have m := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,phaseAt] at p m ⊢
  linear_combination (p + m) / 2

theorem pulse_edge (x y : X) : unitaryExp (selfAdj x y) (Real.pi/2) = edge x y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [pulse_vec]
  have phase : phaseAt 2 (Real.pi/2) = -1 := by
    rw [phaseAt,show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  funext i
  simp only [phase,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring

#print axioms pulse_vec
#print axioms selfAdj
#print axioms edge_vec
#print axioms pulse_edge


variable {links : X → X → Prop}

def Can (links : X → X → Prop) (p : Equiv.Perm X) :=
  ∃ U, Circuit (Allowed links) U ∧ Routes U p

theorem one : Can links 1 := ⟨1,.idle,by intro x y; simp [Matrix.one_apply]⟩

theorem join {p q : Equiv.Perm X} (hp : Can links p) (hq : Can links q) :
    Can links (p*q) := by
  obtain ⟨U,hu,r⟩ := hp
  obtain ⟨V,hv,s⟩ := hq
  refine ⟨U*V,?_,?_⟩
  · clear r
    induction hu with
    | idle => simpa
    | pulse _ ok h t ht ih => rw [mul_assoc]; exact .pulse ih ok h t ht
  · intro x y
    rw [Matrix.mul_apply,Finset.sum_eq_single (q x)]
    · rw [mul_ne_zero_iff,r (q x) y,s x (q x)]; simp
    · intro i _ ne
      rw [not_ne_iff.mp (mt (s x i).mp ne),mul_zero]
    · simp

theorem linked {x y : X} (h : Relation.EqvGen links x y) : Can links (Equiv.swap x y) := by
  induction h with
  | rel x y h =>
    have ok : Allowed links (drive x y) := ⟨x,y,h,rfl⟩
    have c := Circuit.pulse Circuit.idle ok (selfAdj x y) (Real.pi/2) (by positivity)
    rw [pulse_edge,mul_one] at c
    refine ⟨_,c,?_⟩
    intro i j
    have eq : Equiv.swap x y j = i ↔ j = Equiv.swap x y i :=
      ⟨fun e => by rw [← e,Equiv.swap_apply_self],fun e => by rw [e,Equiv.swap_apply_self]⟩
    simp [edge,eq]
  | refl x => rw [Equiv.swap_self]; exact one
  | symm x y _ ih => rw [Equiv.swap_comm]; exact ih
  | trans x y z _ _ left right =>
    by_cases xy : x = y
    · subst y; exact right
    by_cases xz : x = z
    · subst z; rw [Equiv.swap_self]; exact one
    rw [Equiv.swap_comm,← Equiv.swap_mul_swap_mul_swap xy xz]
    exact join (join right left) right

#print axioms one
#print axioms join
#print axioms linked


theorem support {U : Op X} (c : Circuit (Allowed links) U) (x y : X)
    (h : ¬ Relation.EqvGen links x y) : U y x = 0 := by
  induction c generalizing y with
  | idle =>
    have ne : y ≠ x := by rintro rfl; exact h (.refl _)
    simp [ne]
  | @pulse V K _ ok herm t _ ih =>
    obtain ⟨a,b,ab,rfl⟩ := ok
    have link : Relation.EqvGen links (Equiv.swap a b y) y := by
      by_cases ya : y = a
      · subst y; rw [Equiv.swap_apply_left]; exact .symm _ _ (.rel _ _ ab)
      by_cases yb : y = b
      · subst y; rw [Equiv.swap_apply_right]; exact .rel _ _ ab
      rw [Equiv.swap_apply_of_ne_of_ne ya yb]
      exact .refl _
    have zero := ih (Equiv.swap a b y) (fun e => h (.trans _ _ _ e link))
    change (unitaryExp (selfAdj a b) t *ᵥ (fun i => V i x)) y = 0
    rw [pulse_vec]
    simp [edge_vec,ih y h,zero]

theorem universal_iff :
    (∀ p : Equiv.Perm X, Can links p) ↔ ∀ x y, Relation.EqvGen links x y := by
  constructor
  · intro all x y
    obtain ⟨U,c,r⟩ := all (Equiv.swap x y)
    by_contra miss
    exact (r x y).mpr (Equiv.swap_apply_left x y).symm (support c x y miss)
  · intro connected p
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact one
    | swap_mul p x y _ ih => exact join (linked (connected x y)) ih

theorem hub (center : X) (access : ∀ x, x ≠ center → links center x)
    (p : Equiv.Perm X) : Can links p := by
  have reach (x : X) : Relation.EqvGen links center x := by
    by_cases h : x = center
    · subst x; exact .refl _
    exact .rel _ _ (access x h)
  exact universal_iff.mpr (fun x y => .trans _ _ _ (.symm _ _ (reach x)) (reach y)) p

#print axioms support
#print axioms universal_iff
#print axioms hub


omit [Fintype β] [DecidableEq β] in
/-- The state of the two written cells covers the full two-cell space.
Connectivity is required for operations on that space, independently of
the heat accounting for writing the cells. -/
theorem cells_onto (init : β) : Function.Surjective (Program.cells init) := by
  intro m
  refine ⟨(m 0,m 1),?_⟩
  funext i
  fin_cases i <;> rfl

theorem recorder_iff (init : β) (wires : (Fin 2 → β) → (Fin 2 → β) → Prop) :
    (∃ act : Equiv.Perm (β × β) →* Equiv.Perm (Fin 2 → β), Function.Injective act ∧
      (∀ p x, act p (Program.cells init x) = Program.cells init (p x)) ∧
      ∀ p, Can wires (act p)) ↔ ∀ m n, Relation.EqvGen wires m n := by
  constructor
  · rintro ⟨act,_,comm,run⟩ m n
    obtain ⟨x,rfl⟩ := cells_onto init m
    obtain ⟨y,rfl⟩ := cells_onto init n
    obtain ⟨U,c,r⟩ := run (Equiv.swap x y)
    by_contra miss
    exact (r _ _).mpr (by rw [comm,Equiv.swap_apply_left]) (support c _ _ miss)
  · intro conn
    obtain ⟨act,inj,comm⟩ := Program.cells_program init
    exact ⟨act,inj,comm,fun p => universal_iff.mpr conn (act p)⟩

#print axioms cells_onto
#print axioms recorder_iff

end Control


namespace Address

omit [Nonempty β]
open Control

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A fixed interaction. The first register is read without changing it.
Its value selects the partner of the reference state in the second register. -/
def gate (o : X) (i : X × X) : X × X := (i.1,Equiv.swap o i.1 i.2)

omit [Fintype X] in
theorem twice (o : X) : Function.Involutive (gate o) := by
  intro i
  simp [gate]

def S (o : X) : Op (X × X) := Matrix.of fun i j => if gate o i = j then 1 else 0

theorem square (o : X) : S o * S o = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (gate o i)]
  · simp [S,twice o i,Matrix.one_apply]
  · intro j _ h
    simp [S,Ne.symm h]
  · simp

def coupling (o : X) (α g : ℝ) : Op (X × X) := (α : ℂ) • (1 : Op (X × X)) + (g : ℂ) • S o

omit [Fintype X] in
theorem herm (o : X) (α g : ℝ) : (coupling o α g).IsHermitian := by
  have self : (S o).IsHermitian := by
    ext i j
    have eq : gate o j = i ↔ gate o i = j := by
      constructor <;> intro e <;> rw [← e,twice o _]
    simp [S,Matrix.conjTranspose_apply,eq]
  unfold coupling
  apply Matrix.IsHermitian.add
  · exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  · exact self.smul (by simp [IsSelfAdjoint])

#print axioms twice
#print axioms square
#print axioms herm


def action (o : X) : Equiv.Perm (X × X) := (twice o).toPerm

theorem exact_pulse (o : X) (α g t : ℝ)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) :
    unitaryExp (herm o α g) t = phaseAt (α+g) t • S o := by
  rw [involution_flow (square o) (herm o α g) (α := α) (g := g) rfl,
    (opposite α g t).mpr hit,add_neg_cancel,zero_div,zero_smul,zero_add]
  congr 1
  ring

theorem routes_iff {o x : X} (ne : o ≠ x) (α g t : ℝ) :
    Routes (unitaryExp (herm o α g) t) (action o) ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  constructor
  · intro h
    have moved : (x,o) ≠ action o (x,o) := by
      change (x,o) ≠ gate o (x,o)
      simp [gate,ne]
    have zero := not_ne_iff.mp (mt (h (x,o) (x,o)).mp moved)
    rw [involution_flow (square o) (herm o α g) (α := α) (g := g) rfl] at zero
    rw [← opposite α]
    simp [S,gate,ne.symm,div_eq_zero_iff] at zero
    linear_combination zero
  · intro hit i j
    rw [exact_pulse o α g t hit]
    change _ ↔ j = gate o i
    have eq : gate o j = i ↔ j = gate o i := by
      constructor
      · intro e; rw [← e,twice o _]
      · intro e; rw [e,twice o _]
    simp [S,eq,phaseAt,Complex.exp_ne_zero]

#print axioms exact_pulse
#print axioms routes_iff


open ThermalSelection

theorem heat_iff [Nonempty β] (hH : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)
    {a b : β} (ne : a ≠ b) (mix : unitaryExp hH t (a,b) (b,a) ≠ 0)
    {o x : X} (different : o ≠ x) (slots : ℕ) :
    Feasible B (experiment ProbDist.uniform hH t) slots ↔
      Routes (unitaryExp (herm o α g) t) (action o) ∧ Fintype.card β ^ 2 ≤ slots := by
  rw [feasible_iff B hH t form ne mix slots,routes_iff different]

theorem accessible (hH : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)
    (x : β × β) :
    ν.prob x.1 * ν.prob x.2 ≤
      ((record (experiment ν hH t) B blank 2 2).toHistory.record 2).prob
        (Program.cells blank x) := by
  let G := experiment ν hH t
  let init := fun _ : Fin 2 => blank
  let w := word alternate 2 x
  have lower : ν.prob x.1 * ν.prob x.2 ≤ (G.seqDist 2).prob w := by
    unfold G
    rw [phase_blind ν hH (phase_unit (α+g) t) (exchange_flow hH form hit),law]
    exact le_pushDist_prob _ (ν.prod ν) x
  have le := le_pushDist_prob
    (fun z : (Fin 2 → β) × (Fin 2 → β) => cutMemAt (write 2 2) 2 z.1 z.2)
    ((ProbDist.pointMass init).prod (G.seqDist 2)) (init,w)
  rw [QuantumCutRecord.toHistory_record]
  refine le_trans ?_ le
  simpa [ProbDist.prod,ProbDist.pointMass] using lower

omit [Fintype X] in
theorem reply (o x : X) : gate o (x,o) = (x,x) := by simp [gate]

omit [Fintype β] in
theorem history_needed (init : β) (o : Fin 2 → β) {a b : β} (ne : a ≠ b) (c : β) :
    ¬ ∃ f : β → (Fin 2 → β), ∀ i : β,
      f c = (gate o (Program.cells init (i,c),o)).2 := by
  rintro ⟨f,h⟩
  have eq := (h a).symm.trans (h b)
  rw [reply,reply] at eq
  exact ne (congrFun eq 0)

#print axioms heat_iff
#print axioms accessible
#print axioms reply
#print axioms history_needed


/-- Each instruction receives a fresh classical address. The same joint
unitary acts each time. The list is in matrix product order, rightmost first. -/
def Runs (U : Op (X × X)) (μ : ProbDist X) (p : Equiv.Perm X) :=
  ∃ l : List X, (∀ a ∈ l, 0 < μ.prob a) ∧ ∃ f : X → Equiv.Perm X,
    (∀ a ∈ l, ∀ i j, U j (a,i) ≠ 0 ↔ j = (a,f a i)) ∧ (l.map f).prod = p

theorem compile (o : X) (U : Op (X × X)) (route : Routes U (action o))
    (μ : ProbDist X) (full : ∀ a, 0 < μ.prob a) (p : Equiv.Perm X) : Runs U μ p := by
  let f := fun a => Equiv.swap o a
  have gen : ∃ l : List X, (l.map f).prod = p := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact ⟨[],rfl⟩
    | swap_mul p x y ne ih =>
      obtain ⟨l,hl⟩ := ih
      by_cases h : x = o
      · subst x
        exact ⟨y::l,by simp [hl,f]⟩
      refine ⟨y::x::y::l,?_⟩
      simp only [List.map_cons,List.prod_cons,hl]
      unfold f
      rw [← mul_assoc,← mul_assoc,Equiv.swap_comm o x,
        Equiv.swap_mul_swap_mul_swap h ne,Equiv.swap_comm y x]
  obtain ⟨l,eq⟩ := gen
  exact ⟨l,fun a _ => full a,f,fun a _ i j => route (a,i) j,eq⟩

/-- Full support concerns possible instructions across fresh preparations.
One alternating history need not supply an arbitrary instruction stream. -/
theorem recorded_programs (hH : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)
    (pos : ∀ i, 0 < ν.prob i) {o x : Fin 2 → β} (ne : o ≠ x)
    (p : Equiv.Perm (Fin 2 → β)) :
    Runs (unitaryExp (herm o α g) t)
      ((record (experiment ν hH t) B blank 2 2).toHistory.record 2) p := by
  apply compile o _ ((routes_iff ne α g t).mpr hit)
  intro a
  obtain ⟨y,rfl⟩ := cells_onto blank a
  exact (mul_pos (pos _) (pos _)).trans_le (accessible B blank ν hH form hit y)

#print axioms compile
#print axioms recorded_programs


/-- Reusing one frozen record cannot provide arbitrary programs. -/
theorem frozen_iff (o a : X) (U : Op (X × X)) (route : Routes U (action o))
    (p : Equiv.Perm X) :
    Runs U (ProbDist.pointMass a) p ↔ p = 1 ∨ p = Equiv.swap o a := by
  constructor
  · rintro ⟨l,pos,f,step,rfl⟩
    induction l with
    | nil => exact Or.inl rfl
    | cons b l ih =>
      have eq : b = a := by
        by_contra miss
        have h := pos b (by simp)
        simp [ProbDist.pointMass,miss] at h
      subst b
      have op : f a = Equiv.swap o a := by
        ext i
        have h := (route (a,i) (a,f a i)).mp ((step a (by simp) i _).mpr rfl)
        exact congrArg Prod.snd h
      rw [List.map_cons,List.prod_cons,op]
      rcases ih (fun x hx => pos x (by simp [hx])) (fun x hx => step x (by simp [hx])) with e|e
      · right; rw [e,mul_one]
      · left; rw [e,Equiv.swap_mul_self]
  · rintro (rfl|rfl)
    · exact ⟨[],by simp,fun x => Equiv.swap o x,by simp,rfl⟩
    · refine ⟨[a],?_,fun x => Equiv.swap o x,fun x _ i j => route (x,i) j,?_⟩
      · simp [ProbDist.pointMass]
      · simp

#print axioms frozen_iff

end Address


namespace Loop

open Address Control
variable {X : Type*} [DecidableEq X]

/-- Rotate a stored instruction to the back after applying the addressed gate. -/
def tick (o : X) (s : List X × X) : List X × X :=
  (s.1.rotate 1, (gate o (s.1.headD o,s.2)).2)

theorem injective (o : X) : Function.Injective (tick o) := by
  rintro ⟨l,x⟩ ⟨r,y⟩ eq
  have e : l = r := List.rotate_injective 1 (congrArg Prod.fst eq)
  subst r
  exact Prod.ext rfl ((Equiv.swap o (l.headD o)).injective (congrArg Prod.snd eq))

/-- The suffix waits while the prefix executes in right-to-left product order. -/
theorem tour (o : X) (l rest : List X) (x : X) :
    (tick o)^[l.length] (l.reverse ++ rest,x) =
      (rest ++ l.reverse,(l.map (Equiv.swap o)).prod x) := by
  induction l generalizing rest with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Function.iterate_succ_apply',List.reverse_cons,List.append_assoc,
      ih]
    simp [tick,gate,List.rotate_cons_succ,List.append_assoc]

variable [Fintype X]

def step (o : X) (n : ℕ) (s : List.Vector X n × X) : List.Vector X n × X :=
  (⟨s.1.val.rotate 1,by simp [s.1.property]⟩,(gate o (s.1.val.headD o,s.2)).2)

def view {n : ℕ} (s : List.Vector X n × X) : List X × X := (s.1.val,s.2)

omit [Fintype X] [DecidableEq X] in
theorem view_injective {n : ℕ} : Function.Injective (view (X := X) (n := n)) := by
  intro s t e
  have h := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) h

def machine (o : X) (n : ℕ) : Equiv.Perm (List.Vector X n × X) :=
  Equiv.ofBijective (step o n) (Finite.injective_iff_bijective.mp fun s t e =>
    view_injective (injective o (show tick o (view s) = tick o (view t) from congrArg view e)))

theorem simulate (o : X) (n k : ℕ) (s : List.Vector X n × X) :
    view ((machine o n ^ k) s) = (tick o)^[k] (view s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Function.iterate_succ_apply',← ih]
    rfl

theorem execute (o : X) (n : ℕ) (l : List X) (len : l.length = n) (x : X) :
    let w : List.Vector X n := ⟨l.reverse,by simp [len]⟩
    (machine o n ^ n) (w,x) = (w,(l.map (Equiv.swap o)).prod x) := by
  subst n
  intro w
  apply view_injective
  rw [simulate]
  simpa only [view,w,List.append_nil,List.nil_append] using tour o l [] x

#print axioms injective
#print axioms tour
#print axioms view_injective
#print axioms simulate
#print axioms execute


/-- The instruction pair seen at every tick is routed by the same pulse. -/
theorem local_pulse (o : X) (U : Op (X × X)) (r : Routes U (action o))
    (n : ℕ) (s : List.Vector X n × X) (j : X × X) :
    let a := s.1.val.headD o
    U j (a,s.2) ≠ 0 ↔ j = (a,(machine o n s).2) := r _ _

theorem word_exists (o : X) (U : Op (X × X)) (r : Routes U (action o)) (p : Equiv.Perm X) :
    ∃ l : List X, (l.map (Equiv.swap o)).prod = p := by
  let : Nonempty X := ⟨o⟩
  have full (x : X) : 0 < (ProbDist.uniform (Ω := X)).prob x := by
    simp [ProbDist.uniform]
    positivity
  obtain ⟨l,_,f,h,eq⟩ := Address.compile o U r ProbDist.uniform full p
  refine ⟨l,?_⟩
  have same : l.map (Equiv.swap o) = l.map f := by
    apply List.map_congr_left
    intro a ha
    ext x
    have e := (r (a,x) (a,f a x)).mp ((h a ha x _).mpr rfl)
    exact (congrArg Prod.snd e).symm
  rw [same,eq]

def Executes (o : X) {n : ℕ} (load : Equiv.Perm X → List.Vector X n) :=
  ∀ p x, (machine o n ^ n) (load p,x) = (load p,p x)

theorem common_cycle (o : X) (U : Op (X × X)) (r : Routes U (action o)) :
    ∃ n : ℕ, 0 < n ∧ ∃ load : Equiv.Perm X → List.Vector X n, Executes o load := by
  choose l hl using word_exists o U r
  let n := Finset.univ.sup (fun p => (l p).length) + 1
  let w := fun p => l p ++ List.replicate (n - (l p).length) o
  have len (p : Equiv.Perm X) : (w p).length = n := by
    have le : (l p).length ≤ n :=
      Nat.le_succ_of_le (Finset.le_sup (f := fun q => (l q).length) (Finset.mem_univ p))
    simp [w,Nat.add_sub_of_le le]
  refine ⟨n,Nat.succ_pos _,fun p => ⟨(w p).reverse,by simp [len]⟩,?_⟩
  intro p x
  have eq : ((w p).map (Equiv.swap o)).prod = p := by
    simp [w,hl]
    exact one_pow _
  have h := execute o n (w p) (len p) x
  rw [eq] at h
  exact h

#print axioms local_pulse
#print axioms word_exists
#print axioms common_cycle


theorem load_injective (o : X) {n : ℕ} {load : Equiv.Perm X → List.Vector X n}
    (h : Executes o load) : Function.Injective load := by
  intro p q eq
  ext x
  have e := h p x
  rw [eq,h q x] at e
  exact (congrArg Prod.snd e).symm

theorem clear_cost (o : X) {n : ℕ} {load : Equiv.Perm X → List.Vector X n}
    (h : Executes o load) (μ : ProbDist (Equiv.Perm X)) (empty : List.Vector X n) :
    (tightProcess B (pushDist load μ) (ProbDist.pointMass empty)).heat =
      B.kT * shannonEntropy μ := by
  simp [tightProcess,shannonEntropy_push_of_injective (load_injective o h),shannonEntropy_pointMass]

theorem no_loss (o : X) (n : ℕ) {Y : Type*} (obs : List.Vector X n × X → Y) :
    ¬ HorizonCollapse.LostForever (machine o n) obs :=
  (HorizonCollapse.finite_whole_returns (machine o n).injective).2 obs

#print axioms load_injective
#print axioms clear_cost
#print axioms no_loss

end Loop


namespace Fanout

open Address Control
variable {X : Type*} [DecidableEq X]

abbrev State (X : Type*) := X × (ℤ → X)

/-- At the crossing, apply the addressed gate to the incoming cell. -/
def forward (o : X) (s : State X) : State X :=
  (s.1,fun i => if i = 0 then (gate o (s.1,s.2 (-1))).2 else s.2 (i-1))

def reflect (s : State X) : State X := (s.1,fun i => s.2 (-1-i))

omit [DecidableEq X] in
theorem mirror : Function.Involutive (reflect (X := X)) := by
  intro s
  refine Prod.ext rfl ?_
  funext i
  simp [reflect]

theorem reverse_step (o : X) (s : State X) :
    reflect (forward o (reflect (forward o s))) = s := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i = -1
  · subst i; simp [forward,reflect,gate]
  · have ne : -1-i ≠ 0 := by omega
    simp [forward,reflect,ne,show -1 - (-1 - i - 1) = i+1 by omega,
      show i+1 ≠ 0 by omega]

def evolution (o : X) : Equiv.Perm (State X) where
  toFun := forward o
  invFun := reflect ∘ forward o ∘ reflect
  left_inv := reverse_step o
  right_inv s := by
    have e := congrArg reflect (reverse_step o (reflect s))
    rw [mirror,mirror] at e
    exact e

def ready (o x : X) : State X := (x,fun _ => o)

theorem profile (o x : X) (n : ℕ) :
    (forward o)^[n] (ready o x) =
      (x,fun i : ℤ => if 0 ≤ i ∧ i < n then x else o) := by
  induction n with
  | zero =>
    refine Prod.ext rfl ?_
    funext i
    simp [ready]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    refine Prod.ext rfl ?_
    funext i
    simp only [forward,gate,Nat.cast_succ]
    by_cases h : i = 0
    · subst i; simp
    · rw [ite_eq_right h]
      split_ifs <;> first | rfl | omega

#print axioms mirror
#print axioms reverse_step
#print axioms profile


theorem past (o x : X) (n : ℕ) :
    ((evolution o).symm)^[n] (ready o x) = reflect ((forward o)^[n] (ready o x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    change reflect (forward o (reflect (reflect _))) = _
    rw [mirror]

def window (d : ℕ) (s : State X) : X × (Fin (d+1) → X) :=
  (s.1,fun i => s.2 i.val)


/-- The window loses the distinction between adjacent stages of the very
same growing record. The full tape still distinguishes them. -/
theorem front (o x : X) (ne : x ≠ o) (d : ℕ) :
    let s := (forward o)^[d] (ready o x)
    let t := forward o s
    window d s ≠ window d t ∧
    ∀ n : ℕ, 1 ≤ n → window d ((forward o)^[n] s) = window d ((forward o)^[n] t) ∧
      (forward o)^[n] s ≠ (forward o)^[n] t := by
  intro s t
  have te : t = (forward o)^[d+1] (ready o x) := (Function.iterate_succ_apply' (forward o) d (ready o x)).symm
  have diff : window d s ≠ window d t := by
    intro eq
    have e := congrFun (congrArg Prod.snd eq) (Fin.last d)
    rw [te] at e
    unfold s at e
    rw [profile,profile] at e
    simp [window,ne.symm] at e
  refine ⟨diff,fun n hn => ⟨?_,?_⟩⟩
  · rw [te]
    unfold s
    rw [← Function.iterate_add_apply (forward o) n d,
      ← Function.iterate_add_apply,profile,profile]
    refine Prod.ext rfl ?_
    funext i
    simp only [window,Nat.cast_add,Nat.cast_succ]
    split_ifs <;> first | rfl | omega
  · have inj : Function.Injective (forward o) := (evolution o).injective
    exact fun e => diff (congrArg (window d) (inj.iterate n e))

theorem lost (o x : X) (ne : x ≠ o) (d : ℕ) :
    HorizonCollapse.LostForever (forward o) (window d) :=
  ⟨_,_,(front o x ne d).1,fun n hn => ((front o x ne d).2 n hn).1⟩

/-- A homogeneous blank with no distinct source cannot initiate the process. -/
theorem blank_fixed (o : X) (n : ℕ) : (forward o)^[n] (ready o o) = ready o o := by
  rw [profile]
  simp [ready]

theorem copy_survives (o x : X) (n : ℕ) (i : ℕ) (hi : i < n) :
    ((forward o)^[n] (ready o x)).2 i = x := by
  rw [profile]
  simp [hi]

#print axioms past
#print axioms front
#print axioms lost
#print axioms blank_fixed
#print axioms copy_survives


variable [Fintype X]

omit [Fintype X] in
theorem crossing (o : X) (U : Op (X × X)) (r : Routes U (action o)) (s : State X)
    (j : X × X) :
    U j (s.1,s.2 (-1)) ≠ 0 ↔ j = ((forward o s).1,(forward o s).2 0) := by
  rw [r]
  simp [forward,action,gate,Function.Involutive.toPerm]

/-- Redundant witnesses retain the source information without multiplying it. -/
theorem witness_entropy (o : X) (μ : ProbDist X) (n : ℕ)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (observe : State X → Y) (decode : Y → X)
    (i : ℕ) (hi : i < n) (reads : ∀ s, decode (observe s) = s.2 i) :
    shannonEntropy (pushDist (fun x => observe ((forward o)^[n] (ready o x))) μ) =
      shannonEntropy μ := by
  apply shannonEntropy_push_of_injective
  intro x y eq
  have e := congrArg decode eq
  simpa only [reads,copy_survives o _ n i hi] using e

#print axioms crossing
#print axioms witness_entropy


omit [Fintype X] in
/-- A reflection-invariant reading cannot be strictly increasing through
the blank preparation if both adjacent steps are allowed. -/
theorem no_orientation (o x : X) (measure : State X → ℝ)
    (symmetry : ∀ s, measure (reflect s) = measure s) :
    ¬ (measure ((evolution o).symm (ready o x)) < measure (ready o x) ∧
       measure (ready o x) < measure (forward o (ready o x))) := by
  have eq : (evolution o).symm (ready o x) = reflect (forward o (ready o x)) := by rfl
  rw [eq,symmetry]
  exact fun h => (lt_asymm h.1 h.2)

#print axioms no_orientation

end Fanout


namespace Copies

open Fanout
variable {X : Type*} [Fintype X] [DecidableEq X] (o : X) (μ : ProbDist X)

/-- Read the outgoing cell of the reversible register after each crossing. -/
def outgoing (n : ℕ) (x : X) := ((forward o)^[n+1] (ready o x)).2 0

omit [Fintype X] in
theorem label (n : ℕ) (x : X) : outgoing o n x = x :=
  copy_survives o x (n+1) 0 (Nat.succ_pos n)

/-- A finite quantum history realizing the statistics of the classical
outgoing labels. The infinite shift itself is not a finite quantum channel. -/
def readings : QuantumHistory X X :=
  history μ (fun _ => 1) (fun _ => norm_one) (outgoing o)

theorem single (n : ℕ) :
    blockDist ((readings o μ).blk n) ((readings o μ).pre n) = μ := by
  rw [← QuantumHistory.seqDist_last,readings,sequence,pushDist_pushDist]
  change pushDist (fun x => outgoing o (Fin.last n).val x) μ = μ
  simp only [label,pushDist_id']

theorem joint (n : ℕ) {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y)
    (u : ℕ → Y → X → Y) :
    shannonEntropy ((readings o μ).recJoint (ProbDist.pointMass y) u n) =
      shannonEntropy μ := by
  rw [readings,joint_image]
  apply shannonEntropy_push_of_injective
  intro i j h
  have e := congrArg Prod.snd h
  simpa only [label] using e

theorem total (n : ℕ) (hn : 0 < n) :
    shannonEntropy ((readings o μ).seqDist n) = shannonEntropy μ := by
  rw [readings,sequence]
  apply shannonEntropy_push_of_injective
  intro i j h
  have e := congrFun h ⟨0,hn⟩
  simpa only [word,label] using e

theorem area {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) {n : ℕ} (hn : 0 < n) :
    areaIntegral (outcomeProfile (readings o μ)) k 0 n = 2 * shannonEntropy μ ∧
    areaIntegral (outcomeProfile (readings o μ)) k 1 n = 0 := by
  have a := outcomeProfile_area (readings o μ) hk unit (Nat.zero_le n)
  have b := outcomeProfile_area (readings o μ) hk unit (show 1 ≤ n from hn)
  rw [information,total o μ n hn,QuantumHistory.seqDist_eq_sum _ 0,
    Finset.range_zero,Finset.sum_empty] at a
  rw [information,total o μ n hn,total o μ 1 (by decide)] at b
  constructor <;> linarith

#print axioms label
#print axioms single
#print axioms joint
#print axioms total
#print axioms area


variable (erase : ℕ → Bool)

def policy (n : ℕ) (_ x : X) := if erase n then o else x

def scheduled : QuantumCutRecord B X X X where
  hist := readings o μ
  init := ProbDist.pointMass o
  u := policy o erase
  slot := o
  proc n := tightProcess B
    ((readings o μ).recJoint (ProbDist.pointMass o) (policy o erase) n)
    (((readings o μ).recLaw (ProbDist.pointMass o) (policy o erase) (n+1)).prod
      (ProbDist.pointMass o))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem retained (n : ℕ) :
    (scheduled B o μ erase).toHistory.record (n+1) =
      if erase n then ProbDist.pointMass o else μ := by
  rw [QuantumCutRecord.toHistory_record]
  let G := readings o μ
  change G.recLaw (ProbDist.pointMass o) (policy o erase) (n+1) = _
  rw [QuantumHistory.recLaw_succ]
  by_cases h : erase n = true
  · simp only [policy,h,ite_true,pushDist_const]
  · have eq : (fun p : X × X => policy o erase n p.1 p.2) = Prod.snd := by
      funext p
      simp [policy,h]
    rw [eq,ite_eq_right h]
    exact (G.sndDist_recJoint _ _ n).trans (single o μ n)

theorem step (n : ℕ) :
    ((scheduled B o μ erase).proc n).heat = if erase n then B.kT * shannonEntropy μ else 0 := by
  have eq := retained B o μ erase n
  rw [QuantumCutRecord.toHistory_record] at eq
  change (readings o μ).recLaw (ProbDist.pointMass o) (policy o erase) (n+1) = _ at eq
  simp only [scheduled,tightProcess,joint,eq,shannonEntropy_prod,shannonEntropy_pointMass]
  split <;> simp [shannonEntropy_pointMass]

def resets (n : ℕ) := (Finset.range n).filter (fun i => erase i = true)

theorem cost (n : ℕ) :
    (scheduled B o μ erase).toHistory.heat 0 n =
      ((resets erase n).card : ℝ) * (B.kT * shannonEntropy μ) := by
  rw [CorrRecordHistory.heat,Nat.Ico_zero_eq_range]
  simp only [QuantumCutRecord.toHistory,step,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,resets]

#print axioms retained
#print axioms step
#print axioms cost


variable {Y : Type*} [Fintype Y] [DecidableEq Y]

theorem memory_image (y : Y) (u : ℕ → Y → X → Y) (n : ℕ) :
    (readings o μ).recLaw (ProbDist.pointMass y) u n =
      pushDist (fun x => cutMemAt u n y (word (outgoing o) n x)) μ := by
  rw [← QuantumHistory.fstDist_recJoint,readings,joint_image,fstDist,pushDist_pushDist]
  rfl

variable (R : QuantumCutRecord B X X Y) (same : R.hist = readings o μ)
    {y : Y} (init : R.init = ProbDist.pointMass y)

include same init

theorem lower (n : ℕ) :
    B.kT * (shannonEntropy μ - shannonEntropy (R.toHistory.record (n+1))) ≤
      (R.proc n).heat := by
  have h := heat_ge_of_second_law (R.proc n)
  rw [R.initial_eq,R.final_eq,shannonEntropy_prod,shannonEntropy_pointMass,add_zero,
    same,init,joint] at h
  rw [QuantumCutRecord.toHistory_record,same,init]
  exact h

theorem record_le (n : ℕ) :
    shannonEntropy (R.toHistory.record n) ≤ shannonEntropy μ := by
  rw [QuantumCutRecord.toHistory_record,same,init,memory_image]
  exact shannonEntropy_push_le _ _

/-- Finite memory and a deterministic start give a finite set of possible
entropy deficits, even for a time-varying update. -/
theorem eventual_storage (bounded : ∃ C : ℝ, ∀ n : ℕ, R.toHistory.heat 0 n ≤ C) :
    ∀ᶠ n in atTop, shannonEntropy (R.toHistory.record (n+1)) = shannonEntropy μ := by
  let gap (n : ℕ) := B.kT * (shannonEntropy μ - shannonEntropy (R.toHistory.record (n+1)))
  obtain ⟨C,hC⟩ := bounded
  have summ : Summable gap := by
    apply summable_of_sum_range_le (c := C)
    · intro n
      exact mul_nonneg B.kT_pos.le (sub_nonneg.mpr (record_le B o μ R same init _))
    · intro n
      have h := hC n
      rw [CorrRecordHistory.heat,Nat.Ico_zero_eq_range] at h
      exact le_trans (Finset.sum_le_sum fun i _ => lower B o μ R same init i) h
  let f (g : X → Y) := B.kT * (shannonEntropy μ - shannonEntropy (pushDist g μ))
  have closed : IsClosed (Set.range f \ {0}) := (Set.finite_range f).sdiff.isClosed
  have avoid := summ.tendsto_atTop_zero.eventually
    (closed.isOpen_compl.mem_nhds (show (0 : ℝ) ∈ (Set.range f \ {0})ᶜ by simp))
  filter_upwards [avoid] with n hn
  have mem : gap n ∈ Set.range f := by
    unfold gap
    rw [QuantumCutRecord.toHistory_record,same,init,memory_image]
    exact ⟨_,rfl⟩
  have z : gap n = 0 := by
    by_contra ne
    exact hn ⟨mem,ne⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left B.kT_pos.ne')).symm

#print axioms memory_image
#print axioms lower
#print axioms record_le
#print axioms eventual_storage


omit same init [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem trajectory (y : Y) (u : Y → X → Y) (n : ℕ) (x : X) :
    cutMemAt (fun _ => u) n y (word (outgoing o) n x) = (fun z => u z x)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutMemAt_succ,Function.iterate_succ_apply']
    change u (cutMemAt (fun _ => u) n y (word (outgoing o) n x))
      (outgoing o (Fin.last n).val x) = _
    rw [ih,label]

/-- A fixed update returning all seeds to the initial blank after a positive
number of reads necessarily repeats that loss. -/
theorem recurrent_reset (u : Y → X → Y) (fixed : R.u = fun _ => u)
    {d : ℕ} (period : 0 < d) (resetsAll : ∀ x, (fun z => u z x)^[d] y = y)
    (pos : 0 < shannonEntropy μ) :
    Tendsto (fun n => R.toHistory.heat 0 n) atTop atTop := by
  have mono : Monotone (fun n => R.toHistory.heat 0 n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [CorrRecordHistory.heat,CorrRecordHistory.heat,Finset.sum_Ico_succ_top (Nat.zero_le n)]
    exact le_add_of_nonneg_right ((mul_nonneg B.kT_pos.le
      (sub_nonneg.mpr (record_le B o μ R same init _))).trans (lower B o μ R same init n))
  rw [tendsto_atTop]
  intro C
  by_cases bc : ∃ n, C ≤ R.toHistory.heat 0 n
  · obtain ⟨n,h⟩ := bc
    exact eventually_atTop.2 ⟨n,fun m hm => h.trans (mono hm)⟩
  push Not at bc
  exfalso
  have ev := eventual_storage B o μ R same init ⟨C,fun n => (bc n).le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  have le : N+1 ≤ d * (N+1) := Nat.le_mul_of_pos_left _ period
  have e := hN (d * (N+1) - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega),QuantumCutRecord.toHistory_record,same,init,
    fixed,memory_image] at e
  have eq : (fun x => cutMemAt (fun _ => u) (d * (N+1)) y
      (word (outgoing o) (d * (N+1)) x)) = fun _ => y := by
    funext x
    rw [trajectory,Function.iterate_mul,Function.iterate_fixed (resetsAll x)]
  rw [eq,pushDist_const,shannonEntropy_pointMass] at e
  exact pos.ne e

#print axioms trajectory
#print axioms recurrent_reset


omit same init

/-- The state itself decides whether to store or clear. -/
def toggle : Option X → X → Option X
  | none, x => some x
  | some _, _ => none

def alternatingReset : QuantumCutRecord B X X (Option X) where
  hist := readings o μ
  init := ProbDist.pointMass none
  u _ := toggle
  slot := o
  proc n := tightProcess B
    ((readings o μ).recJoint (ProbDist.pointMass none) (fun _ => toggle) n)
    (((readings o μ).recLaw (ProbDist.pointMass none) (fun _ => toggle) (n+1)).prod
      (ProbDist.pointMass o))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem separation (pos : 0 < shannonEntropy μ) {k : Vec 4}
    (hk : IsNull k) (unit : k 0 = 1) :
    Tendsto (fun n => (alternatingReset B o μ).toHistory.heat 0 n) atTop atTop ∧
    (∀ n, (scheduled B o μ (fun _ => false)).toHistory.heat 0 n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → areaIntegral (outcomeProfile (readings o μ)) k 1 n = 0) := by
  refine ⟨recurrent_reset B o μ (alternatingReset B o μ) rfl (y := none) rfl
    toggle rfl (d := 2) (by decide) (fun _ => rfl) pos,?_,fun _ hn => (area o μ hk unit hn).2⟩
  intro n
  simp [cost,resets]

#print axioms separation

end Copies


namespace Ledger

/-- On a plateau the inverse scale velocity is constant even between
samples, by null convergence. -/
theorem plateau (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (conv : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k))
    (flat : ∀ n : ℕ, 1 ≤ n → areaIntegral f k 1 n = 0)
    {t : ℝ} (ht : 2 ≤ t) :
    (inverseScale f).d1.1 t = (inverseScale f).d1.1 2 := by
  have mono := speed_monotone f hk unit conv
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have le : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have e := flat n le
  rw [endpoints f hk unit,speed_eq,speed_eq] at e
  norm_num at e
  exact le_antisymm ((mono (show t ≤ (n : ℝ)+1 by linarith)).trans (by linarith)) (mono ht)

/-- A plateau forces the vacuum Einstein form in the orthonormal frame
throughout the open late region. The initial slope is left free. -/
theorem vacuum (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (conv : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k))
    (flat : ∀ n : ℕ, 1 ≤ n → areaIntegral f k 1 n = 0)
    (x : Vec 4) (hx : 2 < x 0) :
    Rhat f x = (3 * ((inverseScale f).d1.1 2)^2) • minkowskiMatrix 4 := by
  have localEq : (inverseScale f).d1.1 =ᶠ[𝓝 (x 0)] fun _ => (inverseScale f).d1.1 2 := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact plateau f hk unit conv flat ht.le
  have acc : (inverseScale f).d1.d1.1 (x 0) = 0 := by
    change deriv (inverseScale f).d1.1 (x 0) = 0
    rw [localEq.deriv_eq,deriv_const]
  rw [inverse_acc] at acc
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp acc).resolve_left (Real.exp_pos _).ne')
  have vel : (inverseScale f).d1.1 (x 0) = Real.exp (-f.1 (x 0)) * (-f.d1.1 (x 0)) :=
    (f.differentiable _).hasDerivAt.neg.exp.deriv
  rw [Rhat_eq,← eq,← plateau f hk unit conv flat hx.le,vel,
    show -2 * f.1 (x 0) = -f.1 (x 0) + -f.1 (x 0) by ring,Real.exp_add]
  norm_num
  congr 1
  ring

#print axioms plateau
#print axioms vacuum


variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (R : QuantumCutRecord B X Y Z)

theorem nonneg (n : ℕ) : 0 ≤ budget R n (n+1) := by
  refine le_trans ?_ (required R.hist B R rfl (Nat.le_succ n))
  rw [information,QuantumHistory.seqDist_succ,add_sub_cancel_left]
  exact condEntropy_nonneg _

theorem telescope {m n : ℕ} (mn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, budget R i (i+1) = budget R m n := by
  induction n, mn using Nat.le_induction with
  | base => simp [budget,CorrRecordHistory.heat]
  | succ n le ih =>
    rw [Finset.sum_Ico_succ_top le,ih]
    simp only [budget,CorrRecordHistory.heat,Finset.sum_Ico_succ_top le,
      Finset.sum_Ico_succ_top (le_refl n),Finset.Ico_self,Finset.sum_empty]
    ring

/-- An alternative source postulate. Use the actual heat plus memory
entropy change of a specified recorder in place of the minimum budget. -/
def Matches (f : Profile) (k : Vec 4) :=
  ∀ m n : ℕ, m ≤ n → areaIntegral f k m n = 2 * budget R m n

def Admissible (f : Profile) (k : Vec 4) :=
  Matches B R f k ∧ ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem realizes {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Admissible B R (response (nonneg B R)) k := by
  refine ⟨?_,fun _ => convergence _ (by decide) _ hk⟩
  intro m n mn
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk m n mn,telescope B R mn,unit]
  norm_num

theorem endpoint {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (f : Profile) (h : Admissible B R f k)
    (grows : Tendsto (fun n => R.toHistory.heat 0 n) atTop atTop) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  apply forced_endpoint f hk unit (budget R 0) (fun n => h.1 0 n (Nat.zero_le n)) _ h.2
  have large := grows.atTop_mul_const (inv_pos.mpr B.kT_pos)
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _
    (-shannonEntropy (R.toHistory.record 0)) large)
  rw [budget,div_eq_mul_inv]
  linarith [shannonEntropy_nonneg (R.toHistory.record n)]

#print axioms nonneg
#print axioms telescope
#print axioms realizes
#print axioms endpoint


/-- Exact late Einstein equation, with the cosmological term determined
by the inverse scale velocity at the end of the first payment. -/
theorem late_equation (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (conv : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k))
    (flat : ∀ n : ℕ, 1 ≤ n → areaIntegral f k 1 n = 0)
    (x : Vec 4) (hx : 2 < x 0) :
    einsteinL f (3 * ((inverseScale f).d1.1 2)^2) x = 0 := by
  let c := 3 * ((inverseScale f).d1.1 2)^2
  have tr : minkowskiTrace (c • minkowskiMatrix 4) = c * 4 := by
    simpa using minkowskiTrace_comb (d := 4) c 0
  rw [einsteinL,vacuum f hk unit conv flat x hx,tr]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,c]
  ring

theorem no_flux (f : Profile) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    {Λ : ℝ} (empty : ∀ x : Vec 4, 2 < x 0 → einsteinL f Λ x = 0)
    (n : ℕ) (hn : 1 ≤ n) : areaIntegral f k 1 n = 0 := by
  rcases hn.eq_or_lt with h|h
  · subst n; simp [areaIntegral]
  have lt : 2 < (n : ℝ)+1 := by
    have : (1 : ℝ) < n := by exact_mod_cast h
    linarith
  have diff := (inverseScale f).d1.differentiable
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope _ lt diff.continuous.continuousOn diff.differentiableOn
  have e := empty (ray k t) (by rw [ray_time unit]; exact ht.1)
  have z := congrArg (fun M => k ⬝ᵥ (M *ᵥ k)) e
  rw [einsteinL,einstein_eq] at z
  rw [quad_comb,hk.1,unit,ray_time unit,Matrix.zero_mulVec,dotProduct_zero] at z
  norm_num at z
  have acc : deriv (inverseScale f).d1.1 t = 0 := by
    change (inverseScale f).d1.d1.1 t = 0
    rw [inverse_acc]
    have zero : f.d1.1 t ^ 2 - f.d1.d1.1 t = 0 := by
      exact z
    rw [zero,mul_zero]
  rw [acc,eq_comm,div_eq_zero_iff] at eq
  have speedEq := sub_eq_zero.mp (eq.resolve_right (sub_pos.mpr lt).ne')
  rw [endpoints f hk unit,speed_eq,speed_eq,speedEq]
  norm_num

#print axioms late_equation
#print axioms no_flux


theorem vacuum_iff {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (f : Profile) (h : Admissible B R f k) :
    (∃ Λ : ℝ, ∀ x : Vec 4, 2 < x 0 → einsteinL f Λ x = 0) ↔
      ∀ n : ℕ, 1 ≤ n → budget R 1 n = 0 := by
  constructor
  · rintro ⟨Λ,empty⟩ n hn
    have e := no_flux f hk unit empty n hn
    rw [h.1 1 n hn] at e
    linarith
  · intro zero
    exact ⟨_,late_equation f hk unit h.2 (fun n hn => by rw [h.1 1 n hn,zero n hn,mul_zero])⟩

open Copies

variable (o : X) (μ : ProbDist X) (erase : ℕ → Bool)

/-- Erasing the current copy reopens a full information deficit on the
following read, independent of the next reset decision. -/
theorem next_charge (n : ℕ) :
    budget (scheduled B o μ erase) (n+1) (n+2) =
      if erase n then shannonEntropy μ else 0 := by
  rw [budget,CorrRecordHistory.heat,Finset.sum_Ico_succ_top (le_refl (n+1)),
    Finset.Ico_self,Finset.sum_empty,zero_add,retained,retained]
  change ((scheduled B o μ erase).proc (n+1)).heat / B.kT + _ = _
  rw [step]
  split_ifs <;> simp [shannonEntropy_pointMass,B.kT_pos.ne']

#print axioms vacuum_iff
#print axioms next_charge


theorem scheduled_vacuum_iff {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (pos : 0 < shannonEntropy μ) (f : Profile)
    (h : Admissible B (scheduled B o μ erase) f k) :
    (∃ Λ : ℝ, ∀ x : Vec 4, 2 < x 0 → einsteinL f Λ x = 0) ↔
      ∀ n, erase n = false := by
  rw [vacuum_iff B _ hk unit f h]
  constructor
  · intro all n
    by_contra! on
    have eq := all (n+2) (by omega)
    rw [← telescope B _ (show 1 ≤ n+2 by omega),
      Finset.sum_Ico_succ_top (show 1 ≤ n+1 by omega),
      telescope B _ (show 1 ≤ n+1 by omega),all _ (by omega),
      next_charge,ite_eq_left (show erase n = true by simp [on])] at eq
    linarith
  · intro off n hn
    rw [← telescope B _ hn]
    apply Finset.sum_eq_zero
    intro i hi
    have ge := (Finset.mem_Ico.mp hi).1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [next_charge,off]
    simp

/-- Two consistent sources with the same repeated outcomes. Only the
recorder changes. Both conclusions hold for every admissible interpolation. -/
theorem contrast {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (pos : 0 < shannonEntropy μ) (f g : Profile)
    (keep : Admissible B (scheduled B o μ (fun _ => false)) f k)
    (reset : Admissible B (alternatingReset B o μ) g k) :
    (∃ Λ : ℝ, ∀ x : Vec 4, 2 < x 0 → einsteinL f Λ x = 0) ∧
    (∃ L, Tendsto (affineClock g) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare g (ray k t)) atTop atTop := by
  exact ⟨(scheduled_vacuum_iff B o μ _ hk unit pos f keep).mpr (fun _ => rfl),
    endpoint B _ hk unit g reset (Copies.separation B o μ pos hk unit).1⟩

#print axioms scheduled_vacuum_iff
#print axioms contrast


/-- No function of the quantum history alone matches both recorders even
on the second interval. This obstruction does not require null convergence. -/
theorem no_history_rule (pos : 0 < shannonEntropy μ) (k : Vec 4)
    (choose : QuantumHistory X X → Profile) :
    ¬ ∀ e : ℕ → Bool, Matches B (scheduled B o μ e)
      (choose (scheduled B o μ e).hist) k := by
  intro all
  have h (e : ℕ → Bool) : areaIntegral (choose (readings o μ)) k 1 2 =
      2 * (if e 0 then shannonEntropy μ else 0) := by
    rw [← next_charge B o μ e 0]
    exact all e 1 2 (by decide)
  have a := h (fun _ => false)
  have b := h (fun _ => true)
  norm_num at a b
  linarith

#print axioms no_history_rule

end Ledger


namespace Source

open Ledger
variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (R : QuantumCutRecord B X Y Z)

/-- Same observed evolution, initial law, memory algorithm and cleared slot.
Only the thermodynamic implementations may differ. -/
def Same (P : QuantumCutRecord B X Y Z) :=
  P.hist = R.hist ∧ P.init = R.init ∧ P.u = R.u ∧ P.slot = R.slot

def floorCost (n : ℕ) := condEntropy (R.hist.recJoint R.init R.u n)

theorem invariant {P : QuantumCutRecord B X Y Z} (h : Same B R P) :
    floorCost B P = floorCost B R ∧
    (∀ n, P.toHistory.record n = R.toHistory.record n) ∧
    (∀ n, (P.proc n).initial = (R.proc n).initial ∧ (P.proc n).final = (R.proc n).final) := by
  obtain ⟨hh,hi,hu,hs⟩ := h
  constructor
  · funext i; simp only [floorCost,hh,hi,hu]
  simp only [QuantumCutRecord.toHistory_record,P.initial_eq,R.initial_eq,
    P.final_eq,R.final_eq,hh,hi,hu,hs,and_self,forall_const]

theorem bound (n : ℕ) : floorCost B R n ≤ budget R n (n+1) := by
  have h := R.toHistory.heat_ge (Nat.le_succ n)
  rw [CorrRecordHistory.condInfo,Finset.sum_Ico_succ_top (le_refl n),
    Finset.Ico_self,Finset.sum_empty,zero_add] at h
  rw [budget,← sub_le_iff_le_add,le_div_iff₀' B.kT_pos]
  exact h

theorem drop (n : ℕ) :
    shannonEntropy (R.proc n).initial - shannonEntropy (R.proc n).final =
      floorCost B R n - (shannonEntropy (R.toHistory.record (n+1)) -
        shannonEntropy (R.toHistory.record n)) := by
  rw [R.initial_eq,R.final_eq,shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_eq_add_condEntropy,QuantumHistory.fstDist_recJoint,
    QuantumCutRecord.toHistory_record,QuantumCutRecord.toHistory_record,floorCost]
  ring

variable (q : ℕ → ℝ) (above : ∀ i, floorCost B R i ≤ q i)

/-- The abstract second-law process interface admits every excess above
the floor. This is a statement about that interface, without a microscopic
realization of the heat source. -/
def implement (ok : ∀ i, floorCost B R i ≤ q i) : QuantumCutRecord B X Y Z where
  hist := R.hist
  init := R.init
  u := R.u
  slot := R.slot
  proc n := {
    initial := (R.proc n).initial
    final := (R.proc n).final
    heat := B.kT * (q n - (shannonEntropy (R.toHistory.record (n+1)) -
      shannonEntropy (R.toHistory.record n)))
    second_law := second_law_of_heat_ge_entropy_drop _ _ (by
      rw [drop]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (ok n) le_rfl) B.kT_pos.le) }
  initial_eq := R.initial_eq
  final_eq := R.final_eq

#print axioms invariant
#print axioms bound
#print axioms drop


theorem same_implementation : Same B R (implement B R q above) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem exact_budget (n : ℕ) : budget (implement B R q above) n (n+1) = q n := by
  have eq := (invariant B R (same_implementation B R q above)).2.1
  rw [budget,eq,eq,CorrRecordHistory.heat,Finset.sum_Ico_succ_top (le_refl n),
    Finset.Ico_self,Finset.sum_empty,zero_add]
  change B.kT * (q n - _) / B.kT + _ = _
  rw [mul_div_cancel_left₀ _ B.kT_pos.ne',sub_add_cancel]

theorem budget_iff :
    (∃ P, Same B R P ∧ ∀ n, budget P n (n+1) = q n) ↔
      ∀ n, floorCost B R n ≤ q n := by
  constructor
  · rintro ⟨P,same,eq⟩ n
    rw [← eq,← (invariant B R same).1]
    exact bound B P n
  · intro h
    exact ⟨_,same_implementation B R q h,exact_budget B R q h⟩

/-- An admissible profile exists for exactly the proposed local charges
above the conditional entropy of the next outcome given the current memory. -/
theorem area_iff {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∃ P f, Same B R P ∧ Admissible B P f k ∧
      ∀ n, areaIntegral f k n (n+1) = 2 * q n) ↔
      ∀ n, floorCost B R n ≤ q n := by
  rw [← budget_iff]
  constructor
  · rintro ⟨P,f,same,ok,eq⟩
    refine ⟨P,same,fun n => ?_⟩
    have e := eq n
    rw [ok.1 n (n+1) (Nat.le_succ n)] at e
    linarith
  · rintro ⟨P,same,eq⟩
    have ok := realizes B P hk unit
    exact ⟨P,_,same,ok,fun n => by rw [ok.1 n (n+1) (Nat.le_succ n),eq]⟩

#print axioms same_implementation
#print axioms exact_budget
#print axioms budget_iff
#print axioms area_iff


theorem floor_nonneg (n : ℕ) : 0 ≤ floorCost B R n := condEntropy_nonneg _

theorem minimal {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Admissible B (implement B R _ (fun n => le_refl (floorCost B R n)))
      (response (floor_nonneg B R)) k := by
  refine ⟨?_,fun _ => convergence _ (by decide) _ hk⟩
  intro m n mn
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk m n mn,
    ← telescope B _ mn,unit]
  simp only [exact_budget]
  norm_num

theorem response_square {w : ℕ → ℝ} (pos : ∀ i, 0 ≤ w i) {k : Vec 4} (unit : k 0 = 1) (n : ℕ) :
    ricciSquare (response pos) (ray k (n+1)) =
      36 * (∑ i ∈ Finset.range n, w i)^4 := by
  let f := response pos
  let t := (n : ℝ) + 1
  have rest : (inverseScale f).d1.d1.1 t = 0 := by
    change deriv (deriv (inverseScale (response pos)).1) t = 0
    rw [inverse,show deriv (scale w) = rate w from
      funext fun s => (velocity _ s).deriv]
    exact rate_rest _ n
  rw [inverse_acc] at rest
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp rest).resolve_left (Real.exp_pos _).ne')
  have vel : Real.exp (-f.1 t) * (-f.d1.1 t) = ∑ i ∈ Finset.range n, w i := by
    have h : (inverseScale f).d1.1 t = Real.exp (-f.1 t) * (-f.d1.1 t) :=
      (f.differentiable t).hasDerivAt.neg.exp.deriv
    rw [← h]
    change deriv (inverseScale (response pos)).1 t = _
    rw [inverse,(velocity _ t).deriv]
    exact tick _ n
  change ricciSquare f _ = _
  rw [ricciSquare,Rhat_eq,mixed_trace,ray_time unit,← vel,
    show (n : ℝ)+1 = t from rfl,← eq,
    show -2 * f.1 t = -f.1 t + -f.1 t by ring,Real.exp_add]
  norm_num
  ring

#print axioms response_square

theorem sample_square {k : Vec 4} (unit : k 0 = 1) (n : ℕ) :
    ricciSquare (response (floor_nonneg B R)) (ray k (n+1)) =
      36 * (∑ i ∈ Finset.range n, floorCost B R i)^4 :=
  response_square (floor_nonneg B R) unit n

theorem cumulative_lower {P : QuantumCutRecord B X Y Z} (h : Same B R P) (n : ℕ) :
    ∑ i ∈ Finset.range n, floorCost B R i ≤ budget P 0 n := by
  rw [← telescope B P (Nat.zero_le n),Nat.Ico_zero_eq_range,← (invariant B R h).1]
  exact Finset.sum_le_sum (fun i _ => bound B P i)

#print axioms floor_nonneg
#print axioms minimal
#print axioms sample_square
#print axioms cumulative_lower


theorem growth_of_samples (v : ℝ → ℝ) (u : ℕ → ℝ)
    (nn : ∀ n, 0 ≤ u n) (eq : ∀ n : ℕ, v (n+1) = 36 * (u n)^4)
    (big : Tendsto v atTop atTop) : Tendsto u atTop atTop := by
  have samples := big.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
    tendsto_natCast_atTop_atTop)
  apply tendsto_atTop.2
  intro b
  filter_upwards [samples.eventually (eventually_gt_atTop (36 * (max b 0)^4))] with n hn
  change 36 * (max b 0)^4 < v ((n : ℝ)+1) at hn
  rw [eq] at hn
  apply le_of_not_gt
  intro below
  exact hn.not_ge (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nn n) (below.le.trans (le_max_left b 0)) 4) (by norm_num))

#print axioms growth_of_samples

/-- Under the actual-budget area law, divergence for every implementation
and every null-convergent interpolation is equivalent to unbounded cumulative
conditional entropy. A large optional heat excess cannot force this invariant. -/
theorem forced_iff {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ P f, Same B R P → Admissible B P f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
    Tendsto (fun n => ∑ i ∈ Finset.range n, floorCost B R i) atTop atTop := by
  constructor
  · intro all
    have big := (all _ _ (same_implementation B R _ (fun n => le_refl (floorCost B R n)))
      (minimal B R hk unit)).2
    exact growth_of_samples (fun t => ricciSquare (response (floor_nonneg B R)) (ray k t))
      (fun n => ∑ i ∈ Finset.range n, floorCost B R i)
      (fun _ => Finset.sum_nonneg fun i _ => floor_nonneg B R i)
      (sample_square B R unit) big
  · intro grows P f same ok
    apply forced_endpoint f hk unit (budget P 0) (fun n => ok.1 _ _ (Nat.zero_le n)) _ ok.2
    exact tendsto_atTop_mono (cumulative_lower B R same) grows

#print axioms forced_iff


/-- Even if the least cost is zero, the formal process interface allows
an extra nat of production per step with the same boundary distributions. -/
theorem optional_divergence {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    ∃ P f, Same B R P ∧ Admissible B P f k ∧
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  let q := fun i => floorCost B R i + 1
  have above : ∀ i, floorCost B R i ≤ q i := fun i => le_add_of_nonneg_right zero_le_one
  let P := implement B R q above
  have h := realizes B P hk unit
  refine ⟨P,_,same_implementation B R q above,h,?_⟩
  apply forced_endpoint _ hk unit (budget P 0) (fun n => h.1 _ _ (Nat.zero_le n)) _ h.2
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  rw [← telescope B P (Nat.zero_le n),Nat.Ico_zero_eq_range]
  calc
    (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [show budget P i (i+1) = q i from exact_budget B R q above i]
      exact le_add_of_nonneg_left (floor_nonneg B R i)

#print axioms optional_divergence

end Source


namespace Reservoir

open Control
variable (bath : ProbDist β) (U : Op (β × β))

/-- Here the register starts maximally mixed and independent of a diagonal
bath of the same size. This is a separate preparation from experiment. -/
def input : Op (β × β) :=
  Matrix.diagonal fun i => (((ProbDist.uniform.prod bath).prob i : ℝ) : ℂ)

def population (i : β × β) := ((U * input bath * Uᴴ) i i).re

def success (a : β) := ∑ b, population bath U (a,b)

theorem born (i : β × β) :
    population bath U i =
      (∑ j, ‖U i j‖ ^ 2 * bath.prob j.2) / (Fintype.card β : ℝ) := by
  rw [population,Matrix.mul_apply,Complex.re_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [input,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.sq_norm]
  simp only [ProbDist.prod,ProbDist.uniform]
  ring

omit [Nonempty β] in
theorem row (unit : U * Uᴴ = 1) (i : β × β) : ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have e := congrArg (fun A : Op (β × β) => (A i i).re) unit
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.sq_norm,Matrix.one_apply_eq,Complex.one_re] using e

theorem gap (unit : U * Uᴴ = 1) (a : β) :
    bath.prob a - success bath U a =
      (∑ b, ∑ j, ‖U (a,b) j‖ ^ 2 * (bath.prob a - bath.prob j.2)) /
        (Fintype.card β : ℝ) := by
  simp only [success,born,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,row U unit,
    one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_div]
  rw [sub_div,mul_div_cancel_left₀ _ (by positivity : (Fintype.card β : ℝ) ≠ 0)]

theorem ceiling (unit : U * Uᴴ = 1) {a : β} (top : ∀ i, bath.prob i ≤ bath.prob a) :
    success bath U a ≤ bath.prob a := by
  rw [← sub_nonneg,gap bath U unit]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (top j.2))) (by positivity)

#print axioms born
#print axioms row
#print axioms gap
#print axioms ceiling


variable (hH : H.IsHermitian) {α g : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)

def stay (α g t : ℝ) :=
  ‖(phaseAt (α+g) t + phaseAt (α-g) t)/2‖ ^ 2

include form

theorem distribution (t : ℝ) (i : β × β) :
    population bath (unitaryExp hH t) i =
      (stay α g t * bath.prob i.2 + (1 - stay α g t) * bath.prob i.1) /
        (Fintype.card β : ℝ) := by
  let V := unitaryExp hH t
  have eq : ∑ j, ‖V i j‖ ^ 2 * (bath.prob j.2 - bath.prob i.1) =
      stay α g t * (bath.prob i.2 - bath.prob i.1) := by
    rw [Finset.sum_eq_single i]
    · by_cases same : i.swap = i
      · have d : i.2 = i.1 := congrArg Prod.fst same
        simp [d]
      · simp [V,split_flow hH form,flipOp,same,stay]
    · intro j _ diff
      by_cases e : i.swap = j
      · subst j; simp
      · simp [V,split_flow hH form,flipOp,e,diff.symm]
    · simp
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,row V (unitaryExp_isUnitary hH t).1,
    one_mul] at eq
  rw [born]
  congr 1
  unfold V at eq
  linarith

theorem success_eq (t : ℝ) (a : β) :
    success bath (unitaryExp hH t) a =
      stay α g t / (Fintype.card β : ℝ) + (1 - stay α g t) * bath.prob a := by
  simp only [success,distribution bath hH form,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.mul_sum,bath.sum_eq_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem optimal_iff {a : β} (above : (Fintype.card β : ℝ)⁻¹ < bath.prob a) (t : ℝ) :
    success bath (unitaryExp hH t) a = bath.prob a ↔
      ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi := by
  rw [success_eq bath hH form,← opposite α]
  have zero : stay α g t = 0 ↔ phaseAt (α-g) t = -phaseAt (α+g) t := by
    simp [stay,div_eq_zero_iff,eq_neg_iff_add_eq_zero,add_comm]
  rw [← zero,div_eq_mul_inv]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show stay α g t * (bath.prob a - (Fintype.card β : ℝ)⁻¹) = 0
      by linarith)).resolve_right (sub_pos.mpr above).ne'
  · intro e; rw [e]; ring

#print axioms distribution
#print axioms success_eq
#print axioms optimal_iff


omit form

open FoldThermo
variable (E : β → ℝ) (r : ℝ)

def thermal : ProbDist β where
  prob := FoldThermo.prob E r
  nonneg i := (prob_pos E r i).le
  sum_eq_one := sum_prob E r

theorem ground {a b : β} (hr : 0 < r) (low : ∀ i, E a ≤ E i) (gapE : E a < E b) :
    (∀ i, (thermal E r).prob i ≤ (thermal E r).prob a) ∧
    (Fintype.card β : ℝ)⁻¹ < (thermal E r).prob a ∧ (thermal E r).prob a < 1 := by
  have top (i : β) : (thermal E r).prob i ≤ (thermal E r).prob a := by
    unfold thermal FoldThermo.prob weight
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (low i) (by linarith))) (partition_pos E r).le
  have ne : a ≠ b := fun h => gapE.ne (congrArg E h)
  have strict : (thermal E r).prob b < (thermal E r).prob a :=
    lt_of_le_of_ne (top b) (prob_ne E hr.ne' gapE.ne')
  refine ⟨top,?_,?_⟩
  · have h := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => top i)
      ⟨b,Finset.mem_univ _,strict⟩
    rw [ProbDist.sum_eq_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    rw [← one_div,div_lt_iff₀' (by positivity)]
    exact h
  · have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a,b} : Finset β)) (fun i _ _ => (thermal E r).nonneg i)
    rw [ProbDist.sum_eq_one,Finset.sum_pair ne] at h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (prob_pos E r b)) h

theorem imperfect (unit : U * Uᴴ = 1) {a b : β} (hr : 0 < r)
    (low : ∀ i, E a ≤ E i) (gapE : E a < E b) :
    success (thermal E r) U a < 1 := by
  obtain ⟨top,_,lt⟩ := ground E r hr low gapE
  exact (ceiling _ U unit top).trans_lt lt

include form in
theorem reset_iff_bounded {a b : β} (hr : 0 < r) (low : ∀ i, E a ≤ E i)
    (gapE : E a < E b) (t : ℝ) (mix : unitaryExp hH t (a,b) (b,a) ≠ 0) :
    success (thermal E r) (unitaryExp hH t) a = (thermal E r).prob a ↔
      ThermalSelection.Feasible B (experiment ProbDist.uniform hH t) (Fintype.card β ^ 2) := by
  have ne : a ≠ b := fun h => gapE.ne (congrArg E h)
  rw [optimal_iff _ hH form (ground E r hr low gapE).2.1,
    ThermalSelection.feasible_iff B hH t form ne mix, and_iff_left le_rfl]

#print axioms ground
#print axioms imperfect
#print axioms reset_iff_bounded


open EntropyFirstLaw

def gain (V : Op (β × β)) :=
  (∑ j, (∑ i, population (thermal E r) V (i,j)) * E j) - meanE E r

include form

theorem marginal (t : ℝ) (j : β) :
    ∑ i, population bath (unitaryExp hH t) (i,j) =
      stay α g t * bath.prob j + (1 - stay α g t) / (Fintype.card β : ℝ) := by
  simp only [distribution bath hH form,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.mul_sum,bath.sum_eq_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem conservation (t : ℝ) :
    gain E r (unitaryExp hH t) +
      ((∑ i, success (thermal E r) (unitaryExp hH t) i * E i) - meanE E 0) = 0 := by
  have eq (i : β) : FoldThermo.prob E 0 i = (Fintype.card β : ℝ)⁻¹ := by
    simp [FoldThermo.prob,weight,partition]
  rw [gain,meanE,meanE]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [marginal _ hH form,success_eq _ hH form,eq]
  simp only [thermal,div_eq_mul_inv]
  ring

theorem gain_eq (t : ℝ) :
    gain E r (unitaryExp hH t) = (1 - stay α g t) * locked E (gibbs E r) := by
  have eq (i : β) : FoldThermo.prob E 0 i = (Fintype.card β : ℝ)⁻¹ := by
    simp [FoldThermo.prob,weight,partition]
  rw [gain,locked,unfolded,energy_gibbs,energy_gibbs,meanE,meanE,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [marginal _ hH form,eq]
  simp only [thermal,div_eq_mul_inv]
  ring

theorem exchange_gain {t : ℝ} (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) :
    r * gain E r (unitaryExp hH t) =
      info E (gibbs E r) + quantumRelEnt (unfolded E) (gibbs E r) := by
  rw [gain_eq hH form,stay,(opposite α g t).mpr hit,info_eq_locked]
  simp

theorem strict_gain {t : ℝ} (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi)
    {a b : β} (hr : 0 < r) (diff : E a ≠ E b) :
    info E (gibbs E r) < r * gain E r (unitaryExp hH t) := by
  rw [exchange_gain hH form E r hit]
  apply lt_add_of_pos_right
  have pos := quantumRelEnt_nonneg_and_eq_zero_iff
    (ker_of_faithful (gibbs_faithful E r) (unfolded E))
  apply pos.1.lt_of_ne
  intro eq
  have same := (gibbs_eq_unfolded_iff E r).mp (pos.2.mp eq.symm).symm
  exact diff ((same.resolve_left hr.ne') a b)

#print axioms marginal
#print axioms conservation
#print axioms gain_eq
#print axioms exchange_gain
#print axioms strict_gain


omit form in
theorem initial_product :
    input (thermal E r) = (unfolded E).mat ⊗ₖ (gibbs E r).mat := by
  have eq (i : β) : FoldThermo.prob E 0 i = (Fintype.card β : ℝ)⁻¹ := by
    simp [FoldThermo.prob,weight,partition]
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : i = k <;> by_cases b : j = l <;>
    simp [input,thermal,ProbDist.prod,ProbDist.uniform,Matrix.kroneckerMap_apply,
      unfolded,gibbs,a,b,eq]

theorem final_product {t : ℝ} (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) :
    let V := unitaryExp hH t
    V * input (thermal E r) * Vᴴ = (gibbs E r).mat ⊗ₖ (unfolded E).mat := by
  intro V
  have e : V = phaseAt (α+g) t • flipOp β := exchange_flow hH form hit
  rw [e,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit,one_pow,
    Complex.ofReal_one,one_smul,initial_product]
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single j.swap]
  · have h : flipOp β j j.swap = 1 := by simp [flipOp]
    rw [Matrix.conjTranspose_apply,h,star_one,mul_one,Matrix.mul_apply,Finset.sum_eq_single i.swap]
    · simp [flipOp,Matrix.kroneckerMap_apply,mul_comm]
    · intro z _ hz
      simp [flipOp,hz.symm]
    · simp
  · intro z _ hz
    simp [Matrix.conjTranspose_apply,flipOp,hz.symm]
  · simp

#print axioms initial_product
#print axioms final_product


/-- The selected exchange is optimal even among arbitrary joint unitaries.
At this optimum the bath receives strictly more energy than kT times the
register entropy drop. No pure blank is attained at finite temperature. -/
theorem optimal_price {a b : β} (low : ∀ i, E a ≤ E i) (gapE : E a < E b)
    {t : ℝ} (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) :
    let V := unitaryExp hH t
    let p := thermal E B.kT⁻¹
    IsGreatest {s : ℝ | ∃ W : Op (β × β), W * Wᴴ = 1 ∧ s = success p W a}
      (success p V a) ∧ success p V a < 1 ∧
    B.kT * (vonNeumannEntropy (unfolded E) - vonNeumannEntropy (gibbs E B.kT⁻¹)) <
      gain E B.kT⁻¹ V := by
  intro V p
  have hr := inv_pos.mpr B.kT_pos
  obtain ⟨top,above,lt⟩ := ground E _ hr low gapE
  have eq : success p V a = p.prob a := (optimal_iff p hH form above t).mpr hit
  refine ⟨⟨⟨V,(unitaryExp_isUnitary hH t).1,rfl⟩,?_⟩,eq.trans_lt lt,?_⟩
  · rintro _ ⟨W,unit,rfl⟩
    exact (ceiling _ W unit top).trans_eq eq.symm
  · have h := strict_gain hH form E _ hit hr gapE.ne
    rw [inv_mul_eq_div] at h
    exact (lt_div_iff₀' B.kT_pos).mp h

#print axioms optimal_price

end Reservoir


namespace Reuse

open Reservoir Control FoldThermo
variable (p : ProbDist β) (α g : ℝ)

theorem interval (t : ℝ) : 0 ≤ stay α g t ∧ stay α g t ≤ 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have eq := Partial.weights _ _ (phase_unit (α+g) t) (phase_unit (α-g) t)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) eq.le

/-- The used cell, after tracing out one independently prepared uniform register. -/
def after (t : ℝ) : ProbDist β where
  prob i := stay α g t * p.prob i + (1 - stay α g t) * (ProbDist.uniform.prob i)
  nonneg i := add_nonneg (mul_nonneg (interval α g t).1 (p.nonneg i))
    (mul_nonneg (sub_nonneg.mpr (interval α g t).2) (ProbDist.uniform.nonneg i))
  sum_eq_one := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      p.sum_eq_one,ProbDist.sum_eq_one]
    ring

variable (hH : H.IsHermitian)
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)

theorem diagonal_real (V : Op (β × β)) (i : β × β) :
    (V * input p * Vᴴ) i i = (population p V i : ℂ) := by
  rw [population,Matrix.mul_apply,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [input,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

include form

omit [Nonempty β] in
theorem support (t : ℝ) (i j : β × β) (nz : unitaryExp hH t i j ≠ 0) :
    j = i ∨ j = i.swap := by
  by_contra! h
  simp [split_flow hH form,flipOp,h.1.symm,h.2.symm] at nz

theorem reduced (t : ℝ) :
    let V := unitaryExp hH t
    trSys (V * input p * Vᴴ) = Matrix.diagonal fun j => ((after p α g t).prob j : ℂ) := by
  intro V
  ext j l
  by_cases same : j = l
  · subst l
    rw [Matrix.diagonal_apply_eq]
    change (∑ i, (V * input p * Vᴴ) (i,j) (i,j)) = _
    simp only [diagonal_real,← Complex.ofReal_sum]
    rw [marginal p hH form]
    simp [after,ProbDist.uniform,div_eq_mul_inv]
  · rw [Matrix.diagonal_apply_ne _ same]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [input,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    by_cases h : V (i,j) k = 0
    · simp [h]
    by_cases e : V (i,l) k = 0
    · simp [e]
    have a := support α g hH form t (i,j) k h
    have b := support α g hH form t (i,l) k e
    simp only [Prod.swap_prod_mk] at a b
    grind

#print axioms interval
#print axioms diagonal_real
#print axioms support
#print axioms reduced


omit form

variable (time : ℕ → ℝ)

def cell : ℕ → ProbDist β
  | 0 => p
  | n+1 => after (cell n) α g (time n)

def remaining (n : ℕ) := ∏ i ∈ Finset.range n, stay α g (time i)

theorem fraction (n : ℕ) :
    0 ≤ remaining α g time n ∧ remaining α g time n ≤ 1 := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [remaining,Finset.prod_range_succ]
    exact ⟨mul_nonneg ih.1 (interval _ _ _).1,
      (mul_le_of_le_one_left (interval _ _ _).1 ih.2).trans (interval _ _ _).2⟩

omit [DecidableEq β] in
theorem law (n : ℕ) (a : β) :
    (cell p α g time n).prob a - (Fintype.card β : ℝ)⁻¹ =
      remaining α g time n * (p.prob a - (Fintype.card β : ℝ)⁻¹) := by
  induction n with
  | zero => simp [cell,remaining]
  | succ n ih =>
    rw [cell,remaining,Finset.prod_range_succ]
    simp only [after,ProbDist.uniform]
    unfold remaining at ih
    linear_combination stay α g (time n) * ih

include form in
theorem physical_step (n : ℕ) :
    let V := unitaryExp hH (time n)
    trSys (V * input (cell p α g time n) * Vᴴ) =
      Matrix.diagonal fun j => ((cell p α g time (n+1)).prob j : ℂ) :=
  reduced _ α g hH form _

def advantage (a : β) (n : ℕ) :=
  success (cell p α g time n) (unitaryExp hH (time n)) a - (Fintype.card β : ℝ)⁻¹

include form in
theorem total_advantage (a : β) (n : ℕ) :
    ∑ i ∈ Finset.range n, advantage p α g hH time a i =
      (1 - remaining α g time n) * (p.prob a - (Fintype.card β : ℝ)⁻¹) := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,advantage,success_eq _ hH form,
      div_eq_mul_inv]
    have eq := law p α g time n a
    unfold remaining at eq ⊢
    rw [Finset.prod_range_succ]
    linear_combination (1 - stay α g (time n)) * eq

variable (E : β → ℝ) (r : ℝ)

def energyAt (n : ℕ) := ∑ i, (cell (thermal E r) α g time n).prob i * E i

theorem deposited (n : ℕ) :
    energyAt α g time E r n - meanE E r =
      (1 - remaining α g time n) * locked E (gibbs E r) := by
  rw [energyAt,locked,unfolded,energy_gibbs,energy_gibbs,meanE,meanE,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq := law (thermal E r) α g time n i
  have unif : FoldThermo.prob E 0 i = (Fintype.card β : ℝ)⁻¹ := by
    simp [FoldThermo.prob,weight,partition]
  rw [unif]
  change (_ - _ = _ * (FoldThermo.prob E r i - _)) at eq
  linear_combination E i * eq

#print axioms fraction
#print axioms law
#print axioms physical_step
#print axioms total_advantage
#print axioms deposited


include form

theorem finite_supply (a : β) (top : (Fintype.card β : ℝ)⁻¹ ≤ p.prob a) :
    Summable (advantage p α g hH time a) := by
  apply summable_of_sum_range_le (c := p.prob a - (Fintype.card β : ℝ)⁻¹)
  · intro n
    rw [advantage,success_eq _ hH form,div_eq_mul_inv]
    have h := (law p α g time n a).symm ▸
      mul_nonneg (fraction α g time n).1 (sub_nonneg.mpr top)
    linarith [mul_nonneg (sub_nonneg.mpr (interval α g (time n)).2) h]
  · intro n
    rw [total_advantage p α g hH form]
    exact mul_le_of_le_one_left (sub_nonneg.mpr top) (sub_le_self _ (fraction _ _ _ n).1)

theorem fades (a : β) (top : (Fintype.card β : ℝ)⁻¹ ≤ p.prob a) :
    Tendsto (fun n => success (cell p α g time n) (unitaryExp hH (time n)) a)
      atTop (𝓝 (Fintype.card β : ℝ)⁻¹) := by
  simpa [advantage] using (finite_supply p α g hH form time a top).tendsto_atTop_zero.add_const
    (Fintype.card β : ℝ)⁻¹

theorem exhausted {m : ℕ} (hit : ∃ z : ℤ, g*time m = Real.pi / 2 + z * Real.pi)
    {n : ℕ} (later : m < n) (a : β) :
    success (cell p α g time n) (unitaryExp hH (time n)) a = (Fintype.card β : ℝ)⁻¹ := by
  have zero : remaining α g time n = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr later)
    simp [stay,(opposite α g _).mpr hit]
  have e := law p α g time n a
  rw [zero,zero_mul,sub_eq_zero] at e
  rw [success_eq _ hH form,e,div_eq_mul_inv]
  ring

#print axioms finite_supply
#print axioms fades
#print axioms exhausted


omit form

/- Each batch starts with one fresh cell. The clock counts completed
batches, each of which can contain many exchanges with that same cell. -/
variable (times : ℕ → ℕ → ℝ) (uses : ℕ → ℕ)

def spent (j : ℕ) := 1 - remaining α g (times j) (uses j)

def output (a : β) (j : ℕ) :=
  ∑ i ∈ Finset.range (uses j), advantage p α g hH (times j) a i

def deposit (j : ℕ) :=
  energyAt α g (times j) E r (uses j) - meanE E r

theorem spent_bounds (j : ℕ) : 0 ≤ spent α g times uses j ∧ spent α g times uses j ≤ 1 :=
  ⟨sub_nonneg.mpr (fraction _ _ _ _).2,sub_le_self _ (fraction _ _ _ _).1⟩

include form in
theorem output_eq (a : β) (n : ℕ) :
    ∑ j ∈ Finset.range n, output p α g hH times uses a j =
      (∑ j ∈ Finset.range n, spent α g times uses j) *
        (p.prob a - (Fintype.card β : ℝ)⁻¹) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => total_advantage p α g hH form (times j) a (uses j)

theorem deposits_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, deposit α g E r times uses j =
      (∑ j ∈ Finset.range n, spent α g times uses j) * locked E (gibbs E r) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => deposited α g (times j) E r (uses j)

theorem locked_pos {a b : β} (hr : 0 < r) (diff : E a ≠ E b) :
    0 < locked E (gibbs E r) := by
  have pos : 0 < info E (gibbs E r) := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [info_eq_relEnt]
      exact EntropyFirstLaw.relEnt_nonneg (gibbs_faithful E 0) _
    · intro h
      exact diff (((info_eq_zero_iff E r).mp h.symm).resolve_left hr.ne' a b)
  exact pos_of_mul_pos_right (pos.trans_le (info_le_locked E r)) hr.le

include form in
theorem sustained_iff {a b : β} (hr : 0 < r) (low : ∀ i, E a ≤ E i) (gapE : E a < E b) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, output (thermal E r) α g hH times uses a j)
        atTop atTop ↔
      Tendsto (fun n => ∑ j ∈ Finset.range n, deposit α g E r times uses j) atTop atTop := by
  have d := sub_pos.mpr (ground E r hr low gapE).2.1
  have e := locked_pos E r hr gapE.ne
  simp_rw [output_eq _ α g hH form,deposits_eq]
  constructor
  · intro h
    simpa only [← mul_assoc, mul_inv_cancel_right₀ d.ne',mul_one] using
      (h.atTop_mul_const (inv_pos.mpr d)).atTop_mul_const e
  · intro h
    simpa only [← mul_assoc, mul_inv_cancel_right₀ e.ne',mul_one] using
      (h.atTop_mul_const (inv_pos.mpr e)).atTop_mul_const d

#print axioms spent_bounds
#print axioms output_eq
#print axioms deposits_eq
#print axioms locked_pos
#print axioms sustained_iff


def share (n : ℕ) := remaining α g time n * (1 - stay α g (time n))

theorem share_bounds (n : ℕ) : 0 ≤ share α g time n ∧ share α g time n ≤ 1 := by
  have x := fraction α g time n
  have y := interval α g (time n)
  exact ⟨mul_nonneg x.1 (sub_nonneg.mpr y.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr y.2) x.2).trans (sub_le_self _ y.1)⟩

theorem shares (n : ℕ) :
    ∑ i ∈ Finset.range n, share α g time i = 1 - remaining α g time n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,share]
    unfold remaining
    rw [Finset.prod_range_succ]
    ring

def outgoing (n : ℕ) : ProbDist β where
  prob i := share α g time n * p.prob i + (1 - share α g time n) * ProbDist.uniform.prob i
  nonneg i := add_nonneg (mul_nonneg (share_bounds _ _ _ n).1 (p.nonneg i))
    (mul_nonneg (sub_nonneg.mpr (share_bounds _ _ _ n).2) (ProbDist.uniform.nonneg i))
  sum_eq_one := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      p.sum_eq_one,ProbDist.sum_eq_one]
    ring

include form in
theorem output_law (n : ℕ) (a : β) :
    (outgoing p α g time n).prob a =
      success (cell p α g time n) (unitaryExp hH (time n)) a := by
  rw [success_eq _ hH form,div_eq_mul_inv]
  simp only [outgoing,ProbDist.uniform,share]
  linear_combination (stay α g (time n) - 1) * law p α g time n a

omit [DecidableEq β] in
theorem entropy_floor (n : ℕ) :
    share α g time n * shannonEntropy p +
      (1 - share α g time n) * Real.log (Fintype.card β : ℝ) ≤
        shannonEntropy (outgoing p α g time n) := by
  rw [← shannonEntropy_uniform (Ω := β)]
  unfold shannonEntropy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (p.nonneg i))
    (Set.mem_Ici.mpr (ProbDist.uniform.nonneg i)) (share_bounds α g time n).1
    (sub_nonneg.mpr (share_bounds α g time n).2) (by ring)

theorem thermal_info :
    Real.log (Fintype.card β : ℝ) - shannonEntropy (thermal E r) = info E (gibbs E r) := by
  have eq : shannonEntropy (thermal E r) = r * meanE E r + Real.log (partition E r) := by
    rw [shannonEntropy,meanE,← one_mul (Real.log _),← sum_prob E r,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.negMulLog,thermal,log_prob]
    ring
  rw [eq,info,unfolded,entropy_gibbs,entropy_gibbs]
  simp [partition,weight]

#print axioms share_bounds
#print axioms shares
#print axioms output_law
#print axioms entropy_floor
#print axioms thermal_info


/-- Separate output registers, charged by their marginal entropy changes.
No joint uncomputation or reuse of the discarded registers is included. -/
def charge (j : ℕ) :=
  r * deposit α g E r times uses j +
    ∑ i ∈ Finset.range (uses j),
      (shannonEntropy (outgoing (thermal E r) α g (times j) i) -
        Real.log (Fintype.card β : ℝ))

theorem charge_bounds (j : ℕ) :
    spent α g times uses j * quantumRelEnt (unfolded E) (gibbs E r) ≤
      charge α g E r times uses j ∧
    charge α g E r times uses j ≤ spent α g times uses j * (r * locked E (gibbs E r)) := by
  rw [charge,deposit,deposited,spent]
  let L := Real.log (Fintype.card β : ℝ)
  let d := fun i => shannonEntropy (outgoing (thermal E r) α g (times j) i) - L
  have lower : (∑ i ∈ Finset.range (uses j), share α g (times j) i) *
      (-info E (gibbs E r)) ≤ ∑ i ∈ Finset.range (uses j), d i := by
    rw [Finset.sum_mul,← thermal_info]
    apply Finset.sum_le_sum
    intro i _
    unfold d L
    linarith [entropy_floor (thermal E r) α g (times j) i]
  have upper : (∑ i ∈ Finset.range (uses j), d i) ≤ 0 :=
    Finset.sum_nonpos fun _ _ => sub_nonpos.mpr (shannonEntropy_le_log_card _)
  rw [shares,info_eq_locked] at lower
  unfold d L at lower upper
  constructor <;> linarith

theorem excess_pos {a b : β} (hr : 0 < r) (diff : E a ≠ E b) :
    0 < quantumRelEnt (unfolded E) (gibbs E r) := by
  have pos := quantumRelEnt_nonneg_and_eq_zero_iff
    (EntropyFirstLaw.ker_of_faithful (gibbs_faithful E r) (unfolded E))
  apply pos.1.lt_of_ne
  intro eq
  have same := (gibbs_eq_unfolded_iff E r).mp (pos.2.mp eq.symm).symm
  exact diff ((same.resolve_left hr.ne') a b)

theorem charge_iff {a b : β} (hr : 0 < r) (diff : E a ≠ E b) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, charge α g E r times uses j) atTop atTop ↔
      Tendsto (fun n => ∑ j ∈ Finset.range n, deposit α g E r times uses j) atTop atTop := by
  have d := excess_pos E r hr diff
  have e := locked_pos E r hr diff
  constructor
  · intro h
    have le (n : ℕ) : ∑ j ∈ Finset.range n, charge α g E r times uses j ≤
        (∑ j ∈ Finset.range n, deposit α g E r times uses j) * r := by
      rw [deposits_eq, mul_assoc,mul_comm (locked _ _),Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (charge_bounds α g E r times uses i).2
    simpa only [mul_inv_cancel_right₀ hr.ne'] using
      (tendsto_atTop_mono le h).atTop_mul_const (inv_pos.mpr hr)
  · intro h
    simp_rw [deposits_eq] at h
    have large := (h.atTop_mul_const (inv_pos.mpr e)).atTop_mul_const d
    simp only [mul_inv_cancel_right₀ e.ne'] at large
    refine tendsto_atTop_mono (fun n => ?_) large
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (charge_bounds α g E r times uses i).1

#print axioms charge_bounds
#print axioms excess_pos
#print axioms charge_iff


/-- The area postulate is separate from the microscopic exchange calculation.
One geometric interval represents a completed batch. -/
def MatchesCells (f : Profile) (k : Vec 4) :=
  (∀ n, areaIntegral f k 0 n = 2 * ∑ j ∈ Finset.range n, charge α g E r times uses j) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem charge_nn (j : ℕ) : 0 ≤ charge α g E r times uses j :=
  le_trans (mul_nonneg (spent_bounds α g times uses j).1
    (EntropyFirstLaw.relEnt_nonneg (gibbs_faithful E r) _)) (charge_bounds _ _ _ _ _ _ j).1

theorem realizes {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    MatchesCells α g E r times uses (response (charge_nn α g E r times uses)) k := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

include form in
theorem geometric_iff {a b : β} (hr : 0 < r) (low : ∀ i, E a ≤ E i) (gapE : E a < E b)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, MatchesCells α g E r times uses f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
    Tendsto (fun n => ∑ j ∈ Finset.range n, output (thermal E r) α g hH times uses a j)
      atTop atTop := by
  rw [sustained_iff α g hH form E r times uses hr low gapE,
    ← charge_iff α g E r times uses hr gapE.ne]
  constructor
  · intro all
    have big := (all _ (realizes α g E r times uses hk unit)).2
    exact Source.growth_of_samples
      (fun t => ricciSquare (response (charge_nn α g E r times uses)) (ray k t))
      (fun n => ∑ j ∈ Finset.range n, charge α g E r times uses j)
      (fun _ => Finset.sum_nonneg fun j _ => charge_nn α g E r times uses j)
      (Source.response_square (charge_nn α g E r times uses) unit) big
  · intro grows f fits
    exact forced_endpoint f hk unit _ fits.1 grows fits.2

#print axioms charge_nn
#print axioms realizes
#print axioms geometric_iff


include form

theorem finite_cells (a : β) (top : (Fintype.card β : ℝ)⁻¹ ≤ p.prob a) (n : ℕ) :
    ∑ j ∈ Finset.range n, output p α g hH times uses a j ≤
      (n : ℝ) * (p.prob a - (Fintype.card β : ℝ)⁻¹) := by
  rw [output_eq _ _ _ _ form]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr top)
  simpa using (Finset.sum_le_sum (s := Finset.range n)
    (fun j _ => (spent_bounds α g times uses j).2))

theorem fresh_resonance {t : ℝ} (hit : ∃ z : ℤ, g*t = Real.pi / 2 + z * Real.pi)
    (a : β) (n : ℕ) :
    ∑ j ∈ Finset.range n, output p α g hH (fun _ _ => t) (fun _ => 1) a j =
      (n : ℝ) * (p.prob a - (Fintype.card β : ℝ)⁻¹) := by
  rw [output_eq _ _ _ _ form]
  simp [spent,remaining,stay,(opposite α g t).mpr hit]

/-- With fixed resonant timing on the fresh cells, a stream of fresh cells saturates
the bound while the cumulative benefit of a reused cell stays bounded. -/
theorem supply_contrast {t : ℝ} (hit : ∃ z : ℤ, g*t = Real.pi / 2 + z * Real.pi)
    {a : β} (top : (Fintype.card β : ℝ)⁻¹ < p.prob a) :
    Tendsto (fun n => ∑ j ∈ Finset.range n,
      output p α g hH (fun _ _ => t) (fun _ => 1) a j) atTop atTop ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range n, advantage p α g hH time a i ≤
      p.prob a - (Fintype.card β : ℝ)⁻¹ := by
  constructor
  · simp_rw [fresh_resonance p α g hH form hit]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr top)
  · intro n
    rw [total_advantage p α g hH form]
    exact mul_le_of_le_one_left (sub_nonneg.mpr top.le) (sub_le_self _ (fraction _ _ _ n).1)

#print axioms finite_cells
#print axioms fresh_resonance
#print axioms supply_contrast

end Reuse


namespace Current

open Reservoir FoldThermo Reuse

/-- Two slots per site. The bond layer pairs the first slot at i with
the second at i+1. Both layers use the same local swap. -/
abbrev Line (X : Type*) := ℤ → X × X

variable {X : Type*}

def bond (s : Line X) : Line X := fun i => ((s (i+1)).2,(s (i-1)).1)
def onsite (s : Line X) : Line X := fun i => (s i).swap

theorem bond_twice : Function.Involutive (bond (X := X)) := by
  intro s
  funext i
  simp [bond]

theorem onsite_twice : Function.Involutive (onsite (X := X)) := by
  intro s
  funext i
  simp [onsite]

def move : Equiv.Perm (Line X) := bond_twice.toPerm.trans onsite_twice.toPerm

theorem transports (s : Line X) (n : ℕ) (i : ℤ) :
    (move ^ n) s i = ((s (i-n)).1,(s (i+n)).2) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change (((move ^ n) s (i-1)).1,((move ^ n) s (i+1)).2) = _
    rw [ih,ih]
    simp only [Nat.cast_succ]
    rw [show i - 1 - n = i - (n+1 : ℤ) by omega,show i + 1 + n = i + (n+1 : ℤ) by omega]

theorem reversed (s : Line X) : onsite (move (onsite s)) = move.symm s :=
  onsite_twice (bond (onsite s))

def crossing (s : Line X) (n : ℕ) : X × X :=
  (((move ^ n) s (-1)).1,((move ^ n) s 0).2)

theorem origins (s : Line X) (n : ℕ) :
    crossing s n = ((s (-1-n)).1,(s n).2) := by
  simp [crossing,transports]

theorem crosses (s : Line X) (n : ℕ) :
    (((move ^ (n+1)) s (-1)).2, ((move ^ (n+1)) s 0).1) = (crossing s n).swap := by
  rw [origins,transports,transports]
  simp only [show (-1 : ℤ) + (↑(n+1) : ℤ) = n by omega,
    show (0 : ℤ) - (↑(n+1) : ℤ) = -1-n by omega,Prod.swap_prod_mk]

def interface (l r : X) : Line X := fun i => if i < 0 then (l,l) else (r,r)

theorem fresh (l r : X) (n : ℕ) : crossing (interface l r) n = (l,r) := by
  rw [origins]
  simp [interface,show (-1 : ℤ)-n < 0 by omega,show ¬ (n : ℤ) < 0 by omega]

#print axioms bond_twice
#print axioms onsite_twice
#print axioms transports
#print axioms reversed
#print axioms origins
#print axioms crosses
#print axioms fresh


theorem front (l r : X) (n : ℕ) (i : ℤ) :
    (move ^ n) (interface l r) i =
      if i < - (n : ℤ) then (l,l) else if i < n then (l,r) else (r,r) := by
  rw [transports]
  unfold interface
  split_ifs <;> first | rfl | omega

theorem mirrored (l r : X) (n : ℕ) :
    (move.symm ^ n) (interface l r) = onsite ((move ^ n) (interface l r)) := by
  induction n with
  | zero =>
    funext i
    simp [onsite,interface]
    split <;> rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,
      ← reversed,onsite_twice _]

/-- Difference of total local observables on the right half. No subtraction
of two infinite totals is needed, since sites beyond the front are unchanged. -/
def rightChange (v : X → ℝ) (s : Line X) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (v (((move ^ n) s i).1) + v (((move ^ n) s i).2) -
    (v (s i).1 + v (s i).2))

theorem transfer (v : X → ℝ) (l r : X) (n : ℕ) :
    rightChange v (interface l r) n = (n : ℝ) * (v l - v r) := by
  unfold rightChange
  calc
    _ = ∑ _i ∈ Finset.range n, (v l - v r) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [front,ite_eq_right (by omega),ite_eq_left (by omega)]
      simp [interface,show ¬ (i : ℤ) < 0 by omega]
    _ = _ := by simp [mul_sub]

open Control

omit [Nonempty β] in
theorem local_swap (hH : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) (P Q : Op β) :
    let V := unitaryExp hH t
    V * (P ⊗ₖ Q) * Vᴴ = Q ⊗ₖ P := by
  intro V
  have e : V = phaseAt (α+g) t • flipOp β := exchange_flow hH form hit
  rw [e,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit,one_pow,
    Complex.ofReal_one,one_smul]
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single j.swap]
  · have h : flipOp β j j.swap = 1 := by simp [flipOp]
    rw [Matrix.conjTranspose_apply,h,star_one,mul_one,Matrix.mul_apply,Finset.sum_eq_single i.swap]
    · simp [flipOp,Matrix.kroneckerMap_apply,mul_comm]
    · intro z _ hz
      simp [flipOp,hz.symm]
    · simp
  · intro z _ hz
    simp [Matrix.conjTranspose_apply,flipOp,hz.symm]
  · simp

#print axioms front
#print axioms mirrored
#print axioms transfer
#print axioms local_swap


variable (E : β → ℝ) (temp : ℕ → ℝ)

/-- The right half has a specified inverse-temperature profile. The left
half is maximally mixed. Site labels denote factors of a product preparation. -/
def prepare : Line (DensityMatrix β) := fun i =>
  let ρ := if i < 0 then unfolded E else gibbs E (temp i.toNat)
  (ρ,ρ)

theorem arrival (n : ℕ) :
    crossing (prepare E temp) n = (unfolded E,gibbs E (temp n)) := by
  rw [origins]
  simp [prepare,show (-1 : ℤ)-n < 0 by omega,show ¬ (n : ℤ) < 0 by omega]

theorem pulse (hH : H.IsHermitian) {α g t : ℝ}
    (form : H = (α : ℂ) • (1 : Op (β × β)) + (g : ℂ) • flipOp β)
    (hit : ∃ n : ℤ, g*t = Real.pi / 2 + n * Real.pi) (n : ℕ) :
    let s := prepare E temp
    let V := unitaryExp hH t
    let pair := crossing s n
    V * (pair.1.mat ⊗ₖ pair.2.mat) * Vᴴ =
      (((move ^ (n+1)) s (-1)).2.mat ⊗ₖ ((move ^ (n+1)) s 0).1.mat) := by
  intro s V pair
  have eq := crosses s n
  exact (local_swap hH form hit pair.1.mat pair.2.mat).trans
    (congrArg (fun z : DensityMatrix β × DensityMatrix β => z.1.mat ⊗ₖ z.2.mat) eq.symm)

/-- Energy acquired by the right side, multiplied by the incoming inverse
temperature, plus the entropy change of the outgoing left register. -/
def source (n : ℕ) :=
  let s := prepare E temp
  let pair := crossing s n
  temp n * (energy E ((move ^ (n+1)) s 0).1 - energy E pair.2) +
    (vonNeumannEntropy ((move ^ (n+1)) s (-1)).2 - vonNeumannEntropy pair.1)

theorem source_eq (n : ℕ) :
    source E temp n = quantumRelEnt (unfolded E) (gibbs E (temp n)) := by
  have eq := crosses (prepare E temp) n
  rw [arrival] at eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [Prod.swap_prod_mk] at a b
  simp only [source,arrival,a,b]
  have h := info_eq_locked E (temp n)
  unfold info locked at h
  linarith

theorem positive (n : ℕ) : 0 ≤ source E temp n := by
  rw [source_eq]
  exact EntropyFirstLaw.relEnt_nonneg (gibbs_faithful _ _) _

theorem homogeneous (r : ℝ) (n : ℕ) :
    let s := interface (unfolded E) (gibbs E r)
    ∑ i ∈ Finset.range n, source E (fun _ => r) i =
      r * rightChange (energy E) s n - rightChange vonNeumannEntropy s n := by
  intro s
  unfold s
  simp only [source_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,transfer]
  have h := info_eq_locked E r
  unfold info locked at h
  linear_combination (n : ℝ) * h

#print axioms arrival
#print axioms pulse
#print axioms source_eq
#print axioms positive
#print axioms homogeneous


def deficit (b : ℝ) := quantumRelEnt (unfolded E) (gibbs E b)

theorem slope (b : ℝ) : HasDerivAt (deficit E) (locked E (gibbs E b)) b := by
  have eq : deficit E = fun z => z * locked E (gibbs E z) - info E (gibbs E z) := by
    funext z
    rw [deficit,info_eq_locked]
    ring
  rw [eq]
  obtain ⟨hl,hi⟩ := hasDerivAt_info_locked E b
  convert ((hasDerivAt_id' b).mul hl).sub hi using 1
  ring

theorem origin : deficit E 0 = 0 := by
  have h := info_eq_locked E 0
  unfold deficit
  simp [info,unfolded] at h ⊢
  linarith

theorem quadratic {b : ℝ} (hb : 0 ≤ b) :
    ∃ d ∈ Set.Icc 0 b, deficit E b = varE E d / 2 * b^2 := by
  rcases hb.eq_or_lt with h|h
  · subst b
    exact ⟨0,⟨le_rfl,le_rfl⟩,by simp [origin]⟩
  have dc : Continuous (deficit E) := continuous_iff_continuousAt.mpr fun x =>
    (slope E x).continuousAt
  have ds (x : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  obtain ⟨c,hc,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (deficit E)
    (fun z => locked E (gibbs E z)) h dc.continuousOn (fun x _ => slope E x)
    (fun z => z^2) (fun z => 2*z) (by fun_prop) (fun x _ => ds x)
  let L := fun z => locked E (gibbs E z)
  have lc : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_info_locked E x).1.continuousAt
  obtain ⟨d,hd,ed⟩ := exists_hasDerivAt_eq_slope L (varE E) hc.1 lc.continuousOn
    (fun x _ => (hasDerivAt_info_locked E x).1)
  refine ⟨d,⟨hd.1.le,hd.2.le.trans hc.2.le⟩,?_⟩
  have z : L 0 = 0 := sub_self _
  rw [z,sub_zero,sub_zero,eq_div_iff hc.1.ne'] at ed
  change varE E d * c = locked E (gibbs E c) at ed
  rw [origin,sub_zero,← ed] at e
  apply mul_left_cancel₀ hc.1.ne'
  linear_combination -e / 2

#print axioms slope
#print axioms origin
#print axioms quadratic


theorem variance_pos {a b : β} (diff : E a ≠ E b) (z : ℝ) : 0 < varE E z := by
  rw [varE_eq]
  have h : ∃ i, E i ≠ meanE E z := by
    by_contra! same
    exact diff ((same a).trans (same b).symm)
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (prob_pos E z j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (prob_pos E z i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

theorem variance_cont : Continuous (varE E) := by
  have hp (i : β) : Continuous (fun z => FoldThermo.prob E z i) :=
    (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_weight E z i).continuousAt).div
      (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_partition E z).continuousAt)
      (fun z => (partition_pos E z).ne')
  have hm : Continuous (meanE E) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_meanE E z).continuousAt
  rw [show varE E = fun z => ∑ i, FoldThermo.prob E z i * (E i - meanE E z)^2 by
    funext z; exact varE_eq E z]
  exact continuous_finsetSum _ fun i _ =>
    (hp i).mul ((continuous_const.sub hm).pow 2)

theorem summable_iff {a b : β} (diff : E a ≠ E b) {M : ℝ}
    (bounds : ∀ i, temp i ∈ Set.Icc 0 M) :
    Summable (source E temp) ↔ Summable (fun i => (temp i)^2) := by
  have nonempty : (Set.Icc 0 M).Nonempty := ⟨_,bounds 0⟩
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn nonempty (variance_cont E).continuousOn
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn nonempty (variance_cont E).continuousOn
  constructor
  · intro hs
    have pos := half_pos (variance_pos E diff l)
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ (hs.div_const (varE E l / 2))
    intro i
    obtain ⟨d,hd,eq⟩ := quadratic E (bounds i).1
    rw [le_div_iff₀ pos,source_eq]
    change _ ≤ deficit E (temp i)
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hl (show d ∈ Set.Icc 0 M from ⟨hd.1,hd.2.trans (bounds i).2⟩))
        (by norm_num)) (sq_nonneg _)
  · intro hs
    refine Summable.of_nonneg_of_le (positive E temp) ?_ (hs.mul_left (varE E u / 2))
    intro i
    obtain ⟨d,hd,eq⟩ := quadratic E (bounds i).1
    rw [source_eq]
    change deficit E (temp i) ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hu (show d ∈ Set.Icc 0 M from ⟨hd.1,hd.2.trans (bounds i).2⟩))
        (by norm_num)) (sq_nonneg _)

#print axioms variance_pos
#print axioms variance_cont
#print axioms summable_iff


/-- The area postulate applied at a fixed bond, one interval per crossing. -/
def Matches (f : Profile) (k : Vec 4) :=
  (∀ n, areaIntegral f k 0 n = 2 * ∑ i ∈ Finset.range n, source E temp i) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem realizes {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Matches E temp (response (positive E temp)) k := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

theorem criterion {a b : β} (diff : E a ≠ E b) {M : ℝ}
    (bounds : ∀ i, temp i ∈ Set.Icc 0 M) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Matches E temp f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
      ¬ Summable (fun i => (temp i)^2) := by
  rw [← summable_iff E temp diff bounds,not_summable_iff_tendsto_nat_atTop_of_nonneg
    (positive E temp)]
  constructor
  · intro all
    have big := (all _ (realizes E temp hk unit)).2
    exact Source.growth_of_samples
      (fun t => ricciSquare (response (positive E temp)) (ray k t))
      (fun n => ∑ i ∈ Finset.range n, source E temp i)
      (fun _ => Finset.sum_nonneg fun i _ => positive E temp i)
      (Source.response_square (positive E temp) unit) big
  · intro grows f fits
    exact forced_endpoint f hk unit _ fits.1 grows fits.2

#print axioms realizes
#print axioms criterion


/-- A power-law approach to the maximally mixed state. -/
def tailTemp (p : ℝ) (i : ℕ) := 1 / ((i : ℝ)+1)^p

theorem power_threshold {p : ℝ} (hp : 0 ≤ p) {a b : β} (diff : E a ≠ E b)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Matches E (tailTemp p) f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔ p ≤ 1/2 := by
  have bounds (i : ℕ) : tailTemp p i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold tailTemp
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (Real.one_le_rpow (by simp) hp) |>.trans (by norm_num)⟩
  have law : (fun i => (tailTemp p i)^2) =
      fun i : ℕ => 1 / ((↑(i+1) : ℝ) ^ (p*2)) := by
    funext i
    rw [tailTemp,div_pow,one_pow,Nat.cast_add,Nat.cast_one,
      Real.rpow_mul (by positivity : 0 ≤ (i : ℝ)+1),Real.rpow_two]
  rw [criterion E _ diff bounds hk unit,law,
    summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^(p*2)) 1,
    Real.summable_one_div_nat_rpow,not_lt]
  constructor <;> intro h <;> linarith

theorem finite_preparation {N : ℕ} (stop : ∀ i ≥ N, temp i = 0)
    {a b : β} (diff : E a ≠ E b) {M : ℝ} (bounds : ∀ i, temp i ∈ Set.Icc 0 M)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    ∃ f, Matches E temp f k ∧ ¬ ((∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) := by
  have finite : Summable (fun i => (temp i)^2) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro i hi
    simp [stop i (by simpa using hi)]
  have h := mt (criterion E temp diff bounds hk unit).mp (not_not.mpr finite)
  obtain ⟨f,hf⟩ := not_forall.mp h
  exact ⟨f,Classical.not_imp.mp hf⟩

#print axioms power_threshold
#print axioms finite_preparation

end Current


namespace PhaseFlow

open Control
abbrev Pair := Bool × Bool
abbrev U := Three.bits.U 0
abbrev keepAmp := (1 - Complex.I)/2
abbrev D := (1 + Complex.I)/2

theorem pulse_unit : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
  unitaryExp_isUnitary hermitian (Real.pi/4)

theorem entries (ρ : Op Pair) (i j : Pair) :
    unitaryConj U ρ i j =
      (keepAmp * ρ i j + D * ρ i.swap j) * D +
      (keepAmp * ρ i j.swap + D * ρ i.swap j.swap) * keepAmp := by
  have left (M : Op Pair) (x y : Pair) :
      (U * M) x y = keepAmp * M x y + D * M x.swap y := by
    rw [U,Three.quarter,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
    simp [Matrix.mul_apply,flipOp,ite_mul,keepAmp,D]
  have right (M : Op Pair) : (M * Uᴴ) i j = M i j * D + M i j.swap * keepAmp := by
    have e := left Mᴴ j i
    have h := congrArg star e
    rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
    simpa [Matrix.conjTranspose_apply,keepAmp,D,Complex.star_def,mul_comm,sub_eq_add_neg] using h
  rw [unitaryConj,right,left,left]

theorem interference (ρ : Op Pair) (h : ρ.IsHermitian) (i : Pair) :
    (unitaryConj U ρ i i).re =
      ((ρ i i).re + (ρ i.swap i.swap).re)/2 + (ρ i i.swap).im := by
  have e : ρ i.swap i = star (ρ i i.swap) := by
    rw [← Matrix.conjTranspose_apply,h.eq]
  rw [entries,e]
  simp [keepAmp,D,Complex.mul_re,Complex.mul_im]
  ring

def leftEnergy (ρ : Op Pair) := (trMem ρ true true).re
def rightEnergy (ρ : Op Pair) := (trSys ρ true true).re
def directed (ρ : Op Pair) := (ρ (true,false) (false,true)).im

theorem left_flow (ρ : Op Pair) (h : ρ.IsHermitian) :
    leftEnergy (unitaryConj U ρ) =
      (leftEnergy ρ + rightEnergy ρ)/2 + directed ρ := by
  have e : (ρ (true,true) (true,true)).im = 0 := by
    have z := congrArg Complex.im (h.apply (true,true) (true,true))
    simp at z
    linarith
  simp only [leftEnergy,rightEnergy,trSys,trMem,Fintype.sum_bool,Complex.add_re,
    interference ρ h,Prod.swap_prod_mk,e,directed]
  ring

#print axioms pulse_unit
#print axioms entries
#print axioms interference
#print axioms left_flow

theorem right_flow (ρ : Op Pair) (h : ρ.IsHermitian) :
    rightEnergy (unitaryConj U ρ) =
      (leftEnergy ρ + rightEnergy ρ)/2 - directed ρ := by
  have e : (ρ (true,true) (true,true)).im = 0 := by
    have z := congrArg Complex.im (h.apply (true,true) (true,true))
    simp at z
    linarith
  have neg : (ρ (false,true) (true,false)).im = -(ρ (true,false) (false,true)).im := by
    rw [← Complex.conj_im,← Complex.star_def,← Matrix.conjTranspose_apply,h.eq]
  simp only [leftEnergy,rightEnergy,trSys,trMem,Fintype.sum_bool,Complex.add_re,
    interference ρ h,Prod.swap_prod_mk,e,directed,neg]
  ring

def seed (b : Bool) : DensityMatrix Pair :=
  unitaryConjDensity pulse_unit.2 (basisState (b,!b))

theorem seed_entry (b : Bool) (i j : Pair) :
    (seed b).mat i j = U i (b,!b) * star (U j (b,!b)) := by
  change unitaryConj U (basisStateMat (b,!b)) i j = _
  rw [unitaryConj,basisStateMat,Matrix.mul_apply,Finset.sum_eq_single (b,!b)]
  · simp [Matrix.conjTranspose_apply]
  · intro z _ h
    simp [h]
  · simp

theorem signal (b : Bool) : directed (seed b).mat = if b then -(1/2 : ℝ) else 1/2 := by
  rw [directed,seed_entry,U,Three.quarter]
  cases b <;> norm_num [flipOp,Matrix.one_apply,Complex.star_def,Complex.mul_im]

#print axioms right_flow
#print axioms seed_entry
#print axioms signal

theorem indistinguishable (b : Bool) :
    trMem (seed b).mat = (1/2 : ℂ) • (1 : Op Bool) ∧
    trSys (seed b).mat = (1/2 : ℂ) • (1 : Op Bool) := by
  constructor <;> ext i j <;> simp only [trMem,trSys,Fintype.sum_bool,seed_entry,U,Three.quarter]
  all_goals
    cases b <;> cases i <;> cases j <;>
      norm_num [flipOp,Matrix.one_apply,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring <;> norm_num [Complex.I_sq]

theorem balanced (b : Bool) :
    leftEnergy (seed b).mat = 1/2 ∧ rightEnergy (seed b).mat = 1/2 := by
  rw [leftEnergy,rightEnergy,(indistinguishable b).1,(indistinguishable b).2]
  norm_num

theorem opposite_flows (b : Bool) :
    leftEnergy (unitaryConj U (seed b).mat) = (if b then 0 else 1) ∧
    rightEnergy (unitaryConj U (seed b).mat) = (if b then 1 else 0) := by
  rw [left_flow _ (seed b).isHermitian,right_flow _ (seed b).isHermitian,
    (balanced b).1,(balanced b).2,signal]
  cases b <;> norm_num

def phase (i : Pair) : ℂ := if i.1 then -1 else 1

theorem dephase (ρ : Op Pair) :
    average phase 2 ρ = pinch Prod.fst ρ := by
  apply average_eq _ (by decide)
  · intro i; simp [phase]; split <;> simp
  · intro i; unfold phase; split <;> norm_num
  · intro i j
    unfold phase
    cases i.1 <;> cases j.1 <;> norm_num

theorem erased_flow (ρ : Op Pair) (h : ρ.IsHermitian) :
    leftEnergy (unitaryConj U (average phase 2 ρ)) = (leftEnergy ρ + rightEnergy ρ)/2 ∧
    rightEnergy (unitaryConj U (average phase 2 ρ)) = (leftEnergy ρ + rightEnergy ρ)/2 := by
  rw [dephase,left_flow _ (pinch_isHermitian _ h),right_flow _ (pinch_isHermitian _ h)]
  simp [directed,leftEnergy,rightEnergy,trMem,trSys,pinch_apply]

theorem entropy_price (b : Bool) :
    vonNeumannEntropy (seed b) < vonNeumannEntropy (pinchDensity Prod.fst (seed b)) := by
  apply (vonNeumann_pinch_gt_iff _ _).mpr
  refine ⟨(true,false),(false,true),by decide,?_⟩
  intro zero
  have e := signal b
  rw [directed,zero] at e
  cases b <;> norm_num at e

#print axioms indistinguishable
#print axioms balanced
#print axioms opposite_flows
#print axioms dephase
#print axioms erased_flow
#print axioms entropy_price

theorem conjugate (i j : Pair) : (seed false).mat i j = star ((seed true).mat i j) := by
  have amp (x : Pair) : U x (false,true) = star (U x (true,false)) := by
    rcases x with ⟨a,b⟩
    rw [U,Three.quarter]
    cases a <;> cases b <;> norm_num [flipOp,Matrix.one_apply,Complex.star_def]
    ring
  simp only [seed_entry,Bool.not_false,Bool.not_true,amp,star_mul,star_star,mul_comm]

theorem unbiased : directed ((1/2 : ℂ) • ((seed false).mat + (seed true).mat)) = 0 := by
  simp [directed,conjugate,Complex.mul_im]

theorem entropy_of_transfer (ρ : DensityMatrix Pair)
    (equal : leftEnergy ρ.mat = rightEnergy ρ.mat)
    (moves : leftEnergy (unitaryConj U ρ.mat) ≠ leftEnergy ρ.mat) :
    vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity Prod.fst ρ) := by
  apply (vonNeumann_pinch_gt_iff _ _).mpr
  refine ⟨(true,false),(false,true),by decide,?_⟩
  intro zero
  apply moves
  rw [left_flow _ ρ.isHermitian,directed,zero,equal]
  simp

#print axioms conjugate
#print axioms unbiased
#print axioms entropy_of_transfer


/-- An ideal threshold readout supplies the address for the reversible copier.
The empty tape and the choice of forward iteration are inputs. -/
noncomputable def readLeft (ρ : Op Pair) : Option Bool := by
  classical
  exact if leftEnergy ρ > 1/2 then some true else some false

theorem records (b : Bool) (n i : ℕ) (hi : i < n) :
    ((Fanout.forward none)^[n]
      (Fanout.ready none (readLeft (unitaryConj U (seed b).mat)))).2 i = some (!b) := by
  rw [Fanout.copy_survives _ _ _ _ hi,readLeft,(opposite_flows b).1]
  cases b <;> norm_num

#print axioms records


namespace Feedback

abbrev TapeState := ℤ → Option Bool

/-- The previous bit chooses the sign of the exchange pulse. -/
def drive (b : Bool) : Op Pair := if b then U else Uᴴ

theorem drive_unit (b : Bool) :
    drive b * (drive b)ᴴ = 1 ∧ (drive b)ᴴ * drive b = 1 := by
  cases b
  · simpa [drive] using And.intro pulse_unit.2 pulse_unit.1
  · exact pulse_unit

def probe := (seed false).mat

theorem restore (b : Bool) (ρ : Op Pair) :
    unitaryConj (drive b)ᴴ (unitaryConj (drive b) ρ) = ρ :=
  (unitaryConj_invertible (drive_unit b).1 (drive_unit b).2 ρ).1

theorem response (b : Bool) :
    leftEnergy (unitaryConj (drive b) probe) = if b then 1 else 0 := by
  cases b
  · change leftEnergy (unitaryConj Uᴴ (unitaryConj U (basisStateMat (false,true)))) = 0
    rw [(unitaryConj_invertible pulse_unit.1 pulse_unit.2 _).1]
    simp [leftEnergy,trMem,basisStateMat]
  · exact (opposite_flows false).1

def sense (ρ : Op Pair) : Option Bool → Option Bool
  | none => none
  | some b => readLeft (unitaryConj (drive b) ρ)

theorem echo (c : Option Bool) : sense probe c = c := by
  cases c with
  | none => rfl
  | some b =>
    rw [sense,readLeft,response]
    cases b <;> norm_num

def step (ρ : Op Pair) (s : TapeState) : TapeState :=
  fun i => if i = 0 then Equiv.swap none (sense ρ (s 0)) (s (-1)) else s (i-1)

def back (ρ : Op Pair) (s : TapeState) : TapeState :=
  fun i => if i = -1 then Equiv.swap none (sense ρ (s 1)) (s 0) else s (i+1)

def evolution (ρ : Op Pair) : Equiv.Perm TapeState where
  toFun := step ρ
  invFun := back ρ
  left_inv s := by
    funext i
    by_cases h : i = -1
    · subst i; simp [back,step]
    · simp [back,step,h,show i + 1 ≠ 0 by omega]
  right_inv s := by
    funext i
    by_cases h : i = 0
    · subst i; simp [back,step]
    · simp [back,step,h,show i - 1 ≠ -1 by omega]

def block (c : Option Bool) (n : ℕ) : TapeState :=
  fun i => if 0 ≤ i ∧ i ≤ n then c else none

theorem growth (c : Option Bool) (n : ℕ) :
    (step probe)^[n] (block c 0) = block c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    by_cases h : i = 0
    · subst i; simp [step,block,echo]; omega
    · unfold step
      simp only [h,↓reduceIte]
      unfold block
      split_ifs <;> first | rfl | omega

#print axioms drive_unit
#print axioms restore
#print axioms response
#print axioms echo
#print axioms growth

theorem incoming (s : TapeState) (n : ℕ) (i : ℤ) (hi : i < 0) :
    (step probe)^[n] s i = s (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hi)),ih _ (by omega)]
    congr 1
    omega

theorem renewal (s : TapeState) (n : ℕ) :
    (step probe)^[n+1] s 0 = (step probe)^[n] s 0 ↔ s (-1 - n) = none := by
  rw [Function.iterate_succ_apply',step,ite_eq_left_of_eq_true _ _ (eq_true rfl),echo,incoming s n (-1) (by decide)]
  generalize (step probe)^[n] s 0 = c
  constructor
  · intro h
    apply (Equiv.swap none c).injective
    simpa using h
  · intro h
    simp [h]

theorem sustained (s : TapeState) (n : ℕ) :
    (∀ k ≤ n, (step probe)^[k] s 0 = s 0) ↔ ∀ k < n, s (-1 - (k : ℕ)) = none := by
  constructor
  · intro h k hk
    exact (renewal s k).mp ((h _ hk).trans (h k hk.le).symm)
  · intro h k hk
    induction k with
    | zero => rfl
    | succ k ih => exact ((renewal s k).mpr (h k hk)).trans (ih (by omega))

#print axioms incoming
#print axioms renewal
#print axioms sustained

/-- Classical control and ideal readout of the density matrix are supplied.
The inverse pulse uses the old control, which shifts to cell one. -/
def cycle (p : Op Pair × TapeState) : Op Pair × TapeState :=
  let t := step p.1 p.2
  (match t 1 with
    | none => p.1
    | some b => unitaryConj (drive b)ᴴ (unitaryConj (drive b) p.1), t)

theorem cycle_eq (ρ : Op Pair) (s : TapeState) :
    cycle (ρ,s) = (ρ, evolution ρ s) := by
  unfold cycle
  refine Prod.ext ?_ rfl
  change (match step ρ s 1 with
    | none => ρ
    | some b => unitaryConj (drive b)ᴴ (unitaryConj (drive b) ρ)) = ρ
  split
  · rfl
  · exact restore _ _

theorem repeated (s : TapeState) (n : ℕ) :
    cycle^[n] (probe,s) = (probe,(step probe)^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,cycle_eq,Function.iterate_succ_apply']
    rfl

theorem seeded (b : Bool) (n : ℕ) :
    cycle^[n] (probe,block (readLeft (unitaryConj U (seed b).mat)) 0) =
      (probe,block (some (!b)) n) := by
  rw [repeated,growth,readLeft,(opposite_flows b).1]
  cases b <;> norm_num

theorem unseeded (n : ℕ) :
    cycle^[n] (probe,fun _ => none) = (probe,fun _ => none) := by
  have h (k : ℕ) : block none k = fun _ => none := by
    funext i
    simp [block]
  simpa only [h] using (repeated (block none 0) n).trans
    (congrArg (fun s => (probe,s)) (growth none n))

#print axioms cycle_eq
#print axioms repeated
#print axioms seeded
#print axioms unseeded

theorem cycle_bijective : Function.Bijective cycle := by
  constructor
  · rintro ⟨ρ,s⟩ ⟨σ,t⟩ h
    rw [cycle_eq,cycle_eq] at h
    have e : ρ = σ := congrArg Prod.fst h
    subst σ
    exact Prod.ext rfl ((evolution ρ).injective (congrArg Prod.snd h))
  · rintro ⟨ρ,s⟩
    exact ⟨(ρ,(evolution ρ).symm s), by rw [cycle_eq,Equiv.apply_symm_apply]⟩

#print axioms cycle_bijective

end Feedback


namespace Pointer

open Feedback
open scoped Kronecker

abbrev Cell := Option Bool
abbrev Joint := Pair × Cell

def route (x : Joint) : Joint :=
  (x.1,Equiv.swap none (some x.1.1) x.2)

theorem twice : Function.Involutive route := by
  intro x
  simp [route]

def V : Op Joint := Matrix.of fun x y => if route x = y then 1 else 0

theorem action (ρ : Op Joint) (i j : Joint) :
    unitaryConj V ρ i j = ρ (route i) (route j) := by
  simp [unitaryConj,V,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

theorem pointer_unit : V * Vᴴ = 1 ∧ Vᴴ * V = 1 := by
  have h : V * Vᴴ = 1 := by
    have e := action 1
    ext i j
    simpa [unitaryConj,Matrix.one_apply,twice.injective.eq_iff] using e i j
  have adj : Vᴴ = V := by
    ext i j
    have e : route j = i ↔ route i = j := by
      constructor <;> intro h <;> rw [← h,twice]
    simp [V,Matrix.conjTranspose_apply,e]
  exact ⟨h,by rw [adj] at h ⊢; exact h⟩

theorem routed (i : Pair) (a c : Cell) :
    c = Equiv.swap none (some i.1) a ↔ a = Equiv.swap none (some i.1) c := by
  constructor <;> intro h <;> rw [h] <;> simp

theorem entry (ρ : Op Pair) (c : Cell) (i j : Pair) (a b : Cell) :
    unitaryConj V (ρ ⊗ₖ basisStateMat c) (i,a) (j,b) =
      if a = Equiv.swap none (some i.1) c ∧ b = Equiv.swap none (some j.1) c
      then ρ i j else 0 := by
  rw [action]
  simp [route,Matrix.kroneckerMap_apply,basisStateMat,Matrix.single_apply,routed,mul_ite]

theorem reduced (ρ : Op Pair) :
    trMem (unitaryConj V (ρ ⊗ₖ basisStateMat (none : Cell))) = average phase 2 ρ := by
  rw [dephase]
  ext i j
  simp [trMem,entry,pinch_apply,ite_and]

theorem pulse_twice : U * U = flipOp Bool := by
  change unitaryExp hermitian (Real.pi/4) * unitaryExp hermitian (Real.pi/4) = _
  rw [← unitaryExp_add,show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring,half_period]

theorem definite (b : Bool) :
    unitaryConj (drive b) probe = basisStateMat (b,!b) := by
  cases b
  · exact (unitaryConj_invertible pulse_unit.1 pulse_unit.2 (basisStateMat (false,true))).1
  · change unitaryConj U (unitaryConj U (basisStateMat (false,true))) = _
    have comp (A : Op Pair) : unitaryConj U (unitaryConj U A) = unitaryConj (U * U) A := by
      simp only [unitaryConj,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [comp,pulse_twice]
    have swap (A : Op Pair) (x y : Pair) :
        unitaryConj (flipOp Bool) A x y = A x.swap y.swap := by
      simp [unitaryConj,Matrix.mul_apply,flipOp,Matrix.conjTranspose_apply,ite_mul,mul_ite]
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [swap]
    simp [basisStateMat,Matrix.single_apply,and_comm,and_assoc]

#print axioms twice
#print axioms action
#print axioms pointer_unit
#print axioms routed
#print axioms entry
#print axioms reduced
#print axioms pulse_twice
#print axioms definite

theorem write (x : Pair) (c : Cell) :
    unitaryConj V (basisStateMat x ⊗ₖ basisStateMat c) =
      basisStateMat x ⊗ₖ basisStateMat (Equiv.swap none (some x.1) c) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [entry]
  by_cases hi : x = i
  · subst i
    by_cases hj : x = j
    · subst j
      simp [basisStateMat,Matrix.single_apply,Matrix.kroneckerMap_apply,eq_comm]
    · simp [basisStateMat,Matrix.single_apply,Matrix.kroneckerMap_apply,hj]
  · simp [basisStateMat,Matrix.single_apply,Matrix.kroneckerMap_apply,hi]

theorem local_action (W ρ : Op Pair) (σ : Op Cell) :
    unitaryConj (W ⊗ₖ (1 : Op Cell)) (ρ ⊗ₖ σ) = unitaryConj W ρ ⊗ₖ σ := by
  simp only [unitaryConj,conjTranspose_kronecker,conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

def run (b : Bool) (ρ : Op Joint) : Op Joint :=
  unitaryConj ((drive b)ᴴ ⊗ₖ (1 : Op Cell))
    (unitaryConj V (unitaryConj (drive b ⊗ₖ (1 : Op Cell)) ρ))

theorem feedback (b : Bool) (c : Cell) :
    run b (probe ⊗ₖ basisStateMat c) =
      probe ⊗ₖ basisStateMat (Equiv.swap none (some b) c) := by
  rw [run,local_action,definite,write,local_action,← definite,restore]

#print axioms write
#print axioms local_action
#print axioms feedback

theorem generator_hermitian : (1 - V).IsHermitian := by
  apply Matrix.isHermitian_one.sub
  ext i j
  have e : route j = i ↔ route i = j := by
    constructor <;> intro h <;> rw [← h,twice]
  simp [V,Matrix.conjTranspose_apply,e]

theorem vec (v : Joint → ℂ) (i : Joint) : (V *ᵥ v) i = v (route i) := by
  simp [V,Matrix.mulVec,dotProduct,ite_mul]

theorem pulse_vec (v : Joint → ℂ) (t : ℝ) :
    let u := V *ᵥ v
    unitaryExp generator_hermitian t *ᵥ v =
      (2 : ℂ)⁻¹ • ((v+u) + phaseAt 2 t • (v-u)) := by
  intro u
  have plus : (1 - V) *ᵥ (v + u) = 0 := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,vec,twice i,add_comm]
  have minus : (1 - V) *ᵥ (v - u) = ((2 : ℝ) : ℂ) • (v - u) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    ext i
    simp [u,vec,twice i]
    ring
  have hp := unitaryExp_mulVec_of_zero generator_hermitian plus t
  have hm := unitaryExp_mulVec_of_eigen generator_hermitian minus t
  rw [Matrix.mulVec_add] at hp
  rw [Matrix.mulVec_sub] at hm
  funext i
  have p := congrFun hp i
  have m := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,phaseAt] at p m ⊢
  linear_combination (p + m) / 2

theorem realization : unitaryExp generator_hermitian (Real.pi/2) = V := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [pulse_vec]
  have phase : phaseAt 2 (Real.pi/2) = -1 := by
    rw [phaseAt,show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  funext i
  simp only [phase,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring

#print axioms generator_hermitian
#print axioms vec
#print axioms pulse_vec
#print axioms realization

/-- The measured degree of freedom is the first bit of the pair.
Only the reduction discards the pointer. -/
def observe (ρ : Op Pair) :=
  trMem (unitaryConj (unitaryExp generator_hermitian (Real.pi/2))
    (ρ ⊗ₖ basisStateMat (none : Cell)))

theorem observe_eq (ρ : Op Pair) : observe ρ = average phase 2 ρ := by
  rw [observe,realization,reduced]

theorem before (b : Bool) :
    leftEnergy (unitaryConj U (observe (seed b).mat)) = 1/2 ∧
    vonNeumannEntropy (seed b) < vonNeumannEntropy (pinchDensity Prod.fst (seed b)) := by
  refine ⟨?_,entropy_price b⟩
  rw [observe_eq,(erased_flow _ (seed b).isHermitian).1,(balanced b).1,(balanced b).2]
  norm_num

theorem after_drive (b : Bool) :
    observe (unitaryConj (drive b) probe) = unitaryConj (drive b) probe := by
  rw [definite,observe_eq,dephase]
  exact pinch_basisState _ _

/-- On either classical control branch the oscillator circuit realizes
the tape update for every incoming basis label, including occupied cells. -/
theorem implements (s : TapeState) (b : Bool) (ctrl : s 0 = some b) :
    run b (probe ⊗ₖ basisStateMat (s (-1))) =
      probe ⊗ₖ basisStateMat (Feedback.step probe s 0) := by
  rw [feedback]
  simp [Feedback.step,echo,ctrl]

#print axioms observe_eq
#print axioms before
#print axioms after_drive
#print axioms implements

end Pointer


namespace Pointer

open scoped Kronecker

def stay (t : ℝ) : ℂ := (1 + phaseAt 2 t)/2
def move (t : ℝ) : ℂ := (1 - phaseAt 2 t)/2
def residual (t : ℝ) : ℝ := Complex.normSq (stay t)
abbrev pulse (t : ℝ) := unitaryExp generator_hermitian t

theorem split_pulse (t : ℝ) :
    pulse t = stay t • (1 : Control.Op Joint) + move t • V := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [pulse,pulse_vec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,stay,move]
  ring

theorem selected (t : ℝ) :
    residual t = 0 ↔ ∃ n : ℤ, t = Real.pi / 2 + n * Real.pi := by
  have e := opposite 1 1 t
  rw [show (1:ℝ)-1 = 0 by ring,show (1:ℝ)+1 = 2 by ring,one_mul,
    show phaseAt 0 t = 1 by simp [phaseAt]] at e
  rw [← e,residual,Complex.normSq_eq_zero,stay,div_eq_zero_iff]
  norm_num
  constructor <;> intro h <;> linear_combination h

theorem weights (t : ℝ) : Complex.normSq (move t) = 1 - residual t := by
  have h : Complex.normSq (phaseAt 2 t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,phase_unit,one_pow]
  simp [residual,move,stay,Complex.normSq_apply] at h ⊢
  nlinarith

def inputCell (ρ : Control.Op Pair) := ρ ⊗ₖ basisStateMat (none : Cell)
def channel (t : ℝ) (ρ : Control.Op Pair) :=
  trMem (unitaryConj (pulse t) (inputCell ρ))

theorem diagonal_cell (t : ℝ) (ρ : Control.Op Pair) (i j : Pair) (a : Cell) :
    unitaryConj (pulse t) (inputCell ρ) (i,a) (j,a) =
      (residual t : ℂ) * inputCell ρ (i,a) (j,a) +
      (1 - (residual t : ℂ)) * unitaryConj V (inputCell ρ) (i,a) (j,a) := by
  have left (M : Control.Op Joint) (x y : Joint) :
      (V * M) x y = M (route x) y := by
    simp [V,Matrix.mul_apply,ite_mul]
  have right (M : Control.Op Joint) (x y : Joint) :
      (M * Vᴴ) x y = M x (route y) := by
    simp [V,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite]
  have cross (x y : Pair) :
      inputCell ρ (route (x,a)) (y,a) = 0 ∧ inputCell ρ (x,a) (route (y,a)) = 0 := by
    cases a <;> simp [inputCell,route,Matrix.kroneckerMap_apply,basisStateMat]
  have coeff : 1 - (residual t : ℂ) = move t * star (move t) := by
    rw [Complex.star_def,Complex.mul_conj,weights]
    push_cast
    rfl
  rw [action,split_pulse,unitaryConj,coeff,residual,← Complex.mul_conj,← Complex.star_def]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,right,left,(cross i j).1,(cross i j).2]
  ring

#print axioms split_pulse
#print axioms selected
#print axioms weights
#print axioms diagonal_cell

theorem response_law (t : ℝ) (ρ : Control.Op Pair) :
    channel t ρ = (residual t : ℂ) • ρ + (1 - (residual t : ℂ)) • average phase 2 ρ := by
  rw [← reduced]
  ext i j
  simp only [channel,trMem,diagonal_cell,Finset.sum_add_distrib,← Finset.mul_sum,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp [inputCell,Matrix.kroneckerMap_apply,basisStateMat]

theorem survives (t : ℝ) (ρ : Control.Op Pair) :
    directed (channel t ρ) = residual t * directed ρ := by
  rw [response_law,dephase]
  simp [directed,pinch_apply,Complex.mul_im]

def written (t : ℝ) (x : Pair) : ℝ :=
  (unitaryConj (pulse t) (inputCell (basisStateMat x))
    (x,some x.1) (x,some x.1)).re

theorem success (t : ℝ) (x : Pair) : written t x = 1 - residual t := by
  rw [written,diagonal_cell,inputCell,entry]
  simp [basisStateMat,Matrix.kroneckerMap_apply]

theorem faithful (t : ℝ) (x : Pair) :
    written t x = 1 ↔ ∃ n : ℤ, t = Real.pi / 2 + n * Real.pi := by
  rw [success,← selected]
  constructor <;> intro h <;> linarith

theorem cut_iff (t : ℝ) (x : Pair) :
    (∀ ρ : DensityMatrix Pair, channel t ρ.mat = average phase 2 ρ.mat) ↔ written t x = 1 := by
  rw [faithful,← selected]
  constructor
  · intro h
    have e := survives t (seed false).mat
    rw [h,dephase,signal] at e
    simp [directed,pinch_apply] at e
    exact e
  · intro h ρ
    rw [response_law,h]
    simp

/-- Each application uses a fresh blank pointer. -/
def stream : List ℝ → Control.Op Pair → Control.Op Pair
  | [], ρ => ρ
  | t :: ts, ρ => stream ts (channel t ρ)

theorem attenuation (ts : List ℝ) (ρ : Control.Op Pair) :
    directed (stream ts ρ) = (ts.map residual).prod * directed ρ := by
  induction ts generalizing ρ with
  | nil => simp [stream]
  | cons t ts ih =>
    rw [stream,ih,survives,List.map_cons,List.prod_cons]
    ring

theorem finite_cut (ts : List ℝ) (ρ : Control.Op Pair) (nz : directed ρ ≠ 0) :
    directed (stream ts ρ) = 0 ↔ ∃ t ∈ ts, ∃ n : ℤ, t = Real.pi / 2 + n * Real.pi := by
  rw [attenuation,mul_eq_zero,or_iff_left nz,List.prod_eq_zero_iff,List.mem_map]
  simp only [selected]

#print axioms response_law
#print axioms survives
#print axioms success
#print axioms faithful
#print axioms cut_iff
#print axioms attenuation
#print axioms finite_cut

open Filter Topology

theorem entry_law (t : ℝ) (ρ : Control.Op Pair) (i j : Pair) :
    channel t ρ i j = if i.1 = j.1 then ρ i j else (residual t : ℂ) * ρ i j := by
  rw [response_law,dephase]
  by_cases h : i.1 = j.1 <;> simp [pinch_apply,h]
  ring

theorem repeated_entry (t : ℝ) (ρ : Control.Op Pair) (i j : Pair) (n : ℕ) :
    (channel t)^[n] ρ i j =
      if i.1 = j.1 then ρ i j else ((residual t ^ n : ℝ) : ℂ) * ρ i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',entry_law,ih,pow_succ]
    split <;> simp
    ring

theorem limit_cut (t : ℝ) (q : residual t < 1)
    (ρ : Control.Op Pair) (i j : Pair) :
    Tendsto (fun n : ℕ => (channel t)^[n] ρ i j) atTop (𝓝 (average phase 2 ρ i j)) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ residual t from Complex.normSq_nonneg _) q
  simp only [repeated_entry,dephase,pinch_apply]
  by_cases e : i.1 = j.1
  · simp only [e,↓reduceIte]
    exact tendsto_const_nhds
  · simpa [e] using (Complex.continuous_ofReal.continuousAt.tendsto.comp p).mul_const (ρ i j)

theorem no_finite_cut (t : ℝ) (hp : 0 < residual t)
    (ρ : Control.Op Pair) (nz : directed ρ ≠ 0) (n : ℕ) :
    (channel t)^[n] ρ ≠ average phase 2 ρ := by
  intro eq
  have e := repeated_entry t ρ (true,false) (false,true) n
  rw [eq,dephase] at e
  have ne : ρ (true,false) (false,true) ≠ 0 := by
    intro z
    apply nz
    simp [directed,z]
  simp [pinch_apply,ne,hp.ne'] at e

#print axioms entry_law
#print axioms repeated_entry
#print axioms limit_cut
#print axioms no_finite_cut

end Pointer


namespace Pointer

open Filter Topology

/-- The measured first bit is uniform. Both preparations have one excitation. -/
def outcome (t : ℝ) (b : Bool) (a : Cell) :=
  (unitaryConj (pulse t) (inputCell (basisStateMat (b,!b)))
    ((b,!b),a) ((b,!b),a)).re

theorem law (t : ℝ) (b : Bool) (a : Cell) :
    outcome t b a = if a = none then residual t
      else if a = some b then 1 - residual t else 0 := by
  rw [outcome,diagonal_cell,inputCell,entry]
  cases a with
  | none => simp [basisStateMat,Matrix.kroneckerMap_apply]
  | some c =>
    by_cases h : c = b <;> simp [basisStateMat,Matrix.kroneckerMap_apply,h]

theorem normalized (t : ℝ) (b : Bool) : ∑ a, outcome t b a = 1 := by
  simp [law,Fintype.sum_option]

def joint (t : ℝ) : ProbDist (Cell × Bool) where
  prob x := outcome t x.2 x.1 / 2
  nonneg x := by
    have q : 0 ≤ residual t := Complex.normSq_nonneg _
    have p : 0 ≤ 1 - residual t := by rw [← weights]; exact Complex.normSq_nonneg _
    rw [law]
    split_ifs <;> positivity
  sum_eq_one := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [← Finset.sum_div,normalized,Fintype.sum_bool]
    norm_num

theorem prior (t : ℝ) : sndDist (joint t) = ProbDist.uniformBit := by
  ext b
  simp only [sndDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,joint]
  cases b <;> simp [law,ProbDist.uniformBit,ProbDist.uniform] <;> ring

theorem marginal (t : ℝ) (a : Cell) :
    (fstDist (joint t)).prob a = if a = none then residual t else (1 - residual t)/2 := by
  simp only [fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,joint]
  have e (x : Cell) : (∑ b : Bool, if x = a then outcome t b x / 2 else 0) =
      if x = a then ∑ b : Bool, outcome t b x / 2 else 0 := by
    by_cases h : x = a <;> simp [h]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  cases a with
  | none => simp [law]; ring
  | some c => cases c <;> simp [law]

def posterior : Cell → ProbDist Bool
  | none => ProbDist.uniformBit
  | some b => ProbDist.pointMass b

theorem posterior_law (t : ℝ) (a : Cell) (b : Bool) :
    (joint t).prob (a,b) = (fstDist (joint t)).prob a * (posterior a).prob b := by
  rw [marginal]
  cases a with
  | none =>
    simp [joint,law,posterior,ProbDist.uniformBit,ProbDist.uniform]
    ring
  | some c =>
    cases c <;> cases b <;> simp [joint,law,posterior,ProbDist.pointMass]

theorem information (t : ℝ) :
    mutualInfo (joint t) = (1 - residual t) * Real.log 2 := by
  rw [mutualInfo,prior,shannonEntropy_uniformBit,
    condEntropy_eq_sum_of_cond _ posterior (posterior_law t),Fintype.sum_option]
  simp [posterior,marginal,shannonEntropy_pointMass,shannonEntropy_uniformBit]
  ring

#print axioms law
#print axioms normalized
#print axioms prior
#print axioms marginal
#print axioms posterior_law
#print axioms information

variable (times : ℕ → ℝ)

def gained (i : ℕ) := mutualInfo (joint (times i))

theorem positive (i : ℕ) : 0 ≤ gained times i := mutualInfo_nonneg _

theorem summable_gain (x : Pair) :
    Summable (gained times) ↔ Summable (fun i => written (times i) x) := by
  have e : gained times = fun i => written (times i) x * Real.log 2 := by
    funext i
    rw [gained,information,success]
  rw [e]
  constructor
  · intro hs
    have ne := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    simpa only [mul_div_cancel_right₀ _ ne] using hs.div_const (Real.log 2)
  · intro hs
    exact hs.mul_right _

/-- Each interval is charged the mutual information of a fresh uniform
input and its own blank pointer. Area matching and null convergence are
additional hypotheses on a temporal conformal profile. -/
def Matches (f : Profile) (k : Vec 4) :=
  (∀ n, areaIntegral f k 0 n = 2 * ∑ i ∈ Finset.range n, gained times i) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem realizes {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Matches times (response (positive times)) k := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

theorem criterion (x : Pair) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Matches times f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
      ¬ Summable (fun i => written (times i) x) := by
  rw [← summable_gain times x,not_summable_iff_tendsto_nat_atTop_of_nonneg (positive times)]
  constructor
  · intro all
    have big := (all _ (realizes times hk unit)).2
    exact Source.growth_of_samples
      (fun t => ricciSquare (response (positive times)) (ray k t))
      (fun n => ∑ i ∈ Finset.range n, gained times i)
      (fun _ => Finset.sum_nonneg fun i _ => positive times i)
      (Source.response_square (positive times) unit) big
  · intro grows f fits
    exact forced_endpoint f hk unit _ fits.1 grows fits.2

#print axioms positive
#print axioms summable_gain
#print axioms realizes
#print axioms criterion

/-- Start a probe at any offset and pass it through n fresh cells. -/
def window (m n : ℕ) := (List.range n).map (fun i => times (i+m))
def factor (m n : ℕ) := ((window times m n).map residual).prod

theorem next_factor (m n : ℕ) :
    factor times m (n+1) = factor times m n * residual (times (n+m)) := by
  simp [factor,window,List.range_succ]

theorem bounds (x : Pair) (m n : ℕ) :
    let S := ∑ i ∈ Finset.range n, written (times (i+m)) x
    0 ≤ factor times m n ∧ 1 - S ≤ factor times m n ∧
      factor times m n ≤ Real.exp (-S) := by
  dsimp only
  induction n with
  | zero => simp [factor,window]
  | succ n ih =>
    rw [next_factor,Finset.sum_range_succ,neg_add,Real.exp_add]
    have q : 0 ≤ residual (times (n+m)) := Complex.normSq_nonneg _
    have p : 0 ≤ written (times (n+m)) x := by
      rw [success,← weights]; exact Complex.normSq_nonneg _
    have e : residual (times (n+m)) = 1 - written (times (n+m)) x := by
      rw [success]; ring
    have s := Finset.sum_nonneg (s := Finset.range n)
      (f := fun i => written (times (i+m)) x) (fun i _ => by
        rw [success,← weights]; exact Complex.normSq_nonneg _)
    refine ⟨mul_nonneg ih.1 q,?_,mul_le_mul ih.2.2 ?_ q (Real.exp_pos _).le⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.2.1 q)
      rw [e]
      nlinarith [mul_nonneg s p]
    · rw [e,sub_eq_neg_add]
      exact Real.add_one_le_exp _

theorem all_tails (x : Pair) :
    (∀ m, Tendsto (factor times m) atTop (𝓝 0)) ↔
      ¬ Summable (fun i => written (times i) x) := by
  let w := fun i => written (times i) x
  have pos (i : ℕ) : 0 ≤ w i := by
    unfold w
    rw [success,← weights]
    exact Complex.normSq_nonneg _
  constructor
  · intro fades hs
    obtain ⟨m,hm⟩ := ((tendsto_sum_nat_add w).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
    obtain ⟨n,hn⟩ := ((fades m).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
    have le := ((summable_nat_add_iff (f := w) m).mpr hs).sum_le_tsum
      (Finset.range n) (fun i _ => pos (i+m))
    have low : 1 - (∑ i ∈ Finset.range n, w (i+m)) ≤ factor times m n :=
      (bounds times x m n).2.1
    change (∑' i, w (i+m)) < 1/2 at hm
    change factor times m n < 1/2 at hn
    linarith
  · intro h m
    have d := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => pos (i+m))).mp
      (mt (summable_nat_add_iff (f := w) m).mp h)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp d))
      (fun n => (bounds times x m n).1) (fun n => (bounds times x m n).2.2)

theorem signal_endpoint {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Matches times f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
    ∀ m, Tendsto (fun n => directed (stream (window times m n) (seed false).mat)) atTop (𝓝 0) := by
  rw [criterion times (false,true) hk unit,← all_tails times (false,true)]
  simp only [attenuation,signal,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro h m
    simpa [factor] using (h m).mul_const (1/2:ℝ)
  · intro h m
    unfold factor
    simpa [mul_assoc] using (h m).mul_const (2:ℝ)

#print axioms next_factor
#print axioms bounds
#print axioms all_tails
#print axioms signal_endpoint

end Pointer

namespace Pointer.Reset

open Filter Topology

variable (bath : ThermalBath)

/-- Reset after reading a classical pointer. The two processes use different
system boundaries. The second keeps the input bit available and unchanged
in distribution. These are minima in the second-law interface. -/
def alone (t : ℝ) :=
  tightProcess bath (fstDist (joint t)) (ProbDist.pointMass none)

def retained (t : ℝ) :=
  tightProcess bath (joint t) ((ProbDist.pointMass (none : Cell)).prod (sndDist (joint t)))

theorem least {X : Type*} [Fintype X] (p q : ProbDist X)
    (P : ThermodynamicProcess (Ω := X) bath) (start : P.initial = p) (finish : P.final = q) :
    (tightProcess bath p q).heat ≤ P.heat := by
  simpa only [tightProcess,start,finish] using heat_ge_of_second_law P

def saving (t : ℝ) := ((alone bath t).heat - (retained bath t).heat) / bath.kT

theorem saving_eq (t : ℝ) : saving bath t = mutualInfo (joint t) := by
  rw [saving,div_eq_iff bath.kT_pos.ne']
  simp only [alone,retained,tightProcess,shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_eq_add_condEntropy (joint t),mutualInfo]
  ring

def flag (t : ℝ) := Real.negMulLog (residual t) + Real.negMulLog (1 - residual t)

theorem pointer_entropy (t : ℝ) :
    shannonEntropy (fstDist (joint t)) = flag t + mutualInfo (joint t) := by
  rw [information,shannonEntropy,Fintype.sum_option]
  simp [marginal,flag]
  rw [div_eq_mul_inv,Real.negMulLog_mul]
  have h : Real.negMulLog (2:ℝ)⁻¹ = Real.log 2 / 2 := by
    rw [Real.negMulLog,Real.log_inv]
    ring
  rw [h]
  ring

theorem alone_eq (t : ℝ) :
    (alone bath t).heat = bath.kT * (flag t + mutualInfo (joint t)) := by
  simp [alone,tightProcess,shannonEntropy_pointMass,pointer_entropy]

theorem retained_eq (t : ℝ) : (retained bath t).heat = bath.kT * flag t := by
  have e := (div_eq_iff bath.kT_pos.ne').mp (saving_eq bath t)
  rw [alone_eq] at e
  linarith

theorem flag_pos (t : ℝ) (h : 0 < residual t) (u : residual t < 1) :
    0 < flag t := by
  apply add_pos_of_pos_of_nonneg
  · rw [Real.negMulLog]
    have hn := Real.log_neg h u
    nlinarith
  · exact Real.negMulLog_nonneg (by linarith) (by linarith)

#print axioms least
#print axioms saving_eq
#print axioms pointer_entropy
#print axioms alone_eq
#print axioms retained_eq
#print axioms flag_pos

theorem flag_nonneg (t : ℝ) : 0 ≤ flag t := by
  have h : 0 ≤ residual t := Complex.normSq_nonneg _
  have u : 0 ≤ 1 - residual t := by rw [← weights]; exact Complex.normSq_nonneg _
  exact add_nonneg (Real.negMulLog_nonneg h (by linarith))
    (Real.negMulLog_nonneg u (by linarith))

theorem flag_zero (t : ℝ) : flag t = 0 ↔ residual t = 0 ∨ residual t = 1 := by
  constructor
  · intro e
    by_contra! h
    have q : 0 ≤ residual t := Complex.normSq_nonneg _
    have p : 0 ≤ 1 - residual t := by rw [← weights]; exact Complex.normSq_nonneg _
    have lo : 0 < residual t := lt_of_le_of_ne q (Ne.symm h.1)
    have hi : residual t < 1 := lt_of_le_of_ne (sub_nonneg.mp p) h.2
    exact (flag_pos t lo hi).ne' e
  · rintro (e|e) <;> simp [flag,e,Real.negMulLog]

/-- Every cycle starts from a measured marginal. There is no input
register in this reset boundary. Extra dissipation is permitted. -/
structure Clearing (times : ℕ → ℝ) where
  proc : ℕ → ThermodynamicProcess (Ω := Cell) bath
  start : ∀ i, (proc i).initial = fstDist (joint (times i))
  finish : ∀ i, (proc i).final = ProbDist.pointMass none

variable {bath} {times : ℕ → ℝ} (C : Clearing bath times)

def cost (i : ℕ) := (C.proc i).heat / bath.kT

theorem floor (i : ℕ) : flag (times i) + gained times i ≤ cost C i := by
  have h : (alone bath (times i)).heat ≤ (C.proc i).heat :=
    least bath _ _ _ (C.start i) (C.finish i)
  rw [alone_eq,mul_comm] at h
  exact (le_div_iff₀ bath.kT_pos).mpr h

theorem saturates (i : ℕ) :
    cost C i = gained times i ↔
      (C.proc i).heat = (alone bath (times i)).heat ∧
        (residual (times i) = 0 ∨ residual (times i) = 1) := by
  rw [← flag_zero,alone_eq]
  constructor
  · intro e
    have z : flag (times i) = 0 := by linarith [floor C i,flag_nonneg (times i)]
    refine ⟨?_,z⟩
    rw [z,zero_add,mul_comm]
    exact (div_eq_iff bath.kT_pos.ne').mp e
  · rintro ⟨h,z⟩
    rw [cost,h,z,zero_add,mul_comm,mul_div_cancel_right₀ _ bath.kT_pos.ne']
    rfl

def HeatArea (f : Profile) (k : Vec 4) :=
  ∀ n, areaIntegral f k 0 n = 2 * ∑ i ∈ Finset.range n, cost C i

theorem compatible {f : Profile} {k : Vec 4} (h : Matches times f k) :
    HeatArea C f k ↔ ∀ i, (C.proc i).heat = (alone bath (times i)).heat ∧
      (residual (times i) = 0 ∨ residual (times i) = 1) := by
  simp only [← saturates C]
  constructor
  · intro eq i
    have a := eq (i+1)
    rw [h.1,Finset.sum_range_succ,Finset.sum_range_succ] at a
    have b := eq i
    rw [h.1] at b
    linarith
  · intro eq n
    rw [h.1]
    simp only [eq]

theorem calibrated {f : Profile} {k : Vec 4} (h : Matches times f k) (n : ℕ) :
    areaIntegral f k 0 n =
      2 * ∑ i ∈ Finset.range n, saving bath (times i) := by
  rw [h.1]
  simp only [saving_eq,gained]

#print axioms flag_nonneg
#print axioms flag_zero
#print axioms floor
#print axioms saturates
#print axioms compatible
#print axioms calibrated

theorem divergence (fades : ∀ m, Tendsto (factor times m) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, cost C i) atTop atTop := by
  have h := (all_tails times (false,true)).mp fades
  rw [← summable_gain times (false,true),
    not_summable_iff_tendsto_nat_atTop_of_nonneg (positive times)] at h
  refine tendsto_atTop_mono (fun n => Finset.sum_le_sum fun i _ => ?_) h
  exact le_trans (le_add_of_nonneg_left (flag_nonneg _)) (floor C i)

theorem heat_endpoint (fades : ∀ m, Tendsto (factor times m) atTop (𝓝 0))
    {f : Profile} {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    (matchesHeat : HeatArea C f k) (converges : ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop :=
  forced_endpoint f hk unit _ matchesHeat (divergence C fades) converges

#print axioms divergence
#print axioms heat_endpoint

def minimal (B : ThermalBath) (τ : ℕ → ℝ) : Clearing B τ where
  proc i := alone B (τ i)
  start _ := rfl
  finish _ := rfl

theorem cost_nonneg (i : ℕ) : 0 ≤ cost C i :=
  le_trans (add_nonneg (flag_nonneg _) (positive times i)) (floor C i)

theorem heat_realized {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    HeatArea C (response (cost_nonneg C)) k ∧
    ∀ t, 0 ≤ k ⬝ᵥ (Rhat (response (cost_nonneg C)) (ray k t) *ᵥ k) := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

theorem different {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1)
    {i : ℕ} (lo : 0 < residual (times i)) (hi : residual (times i) < 1) :
    response (cost_nonneg C) ≠ response (positive times) := by
  intro eq
  have fit := (heat_realized C hk unit).1
  rw [eq] at fit
  have h := ((compatible C (realizes times hk unit)).mp fit i).2
  exact h.elim lo.ne' hi.ne

#print axioms cost_nonneg
#print axioms heat_realized
#print axioms different

end Pointer.Reset


namespace Pointer.FiniteBath

open Control Filter Topology

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

abbrev Gate (Y : Type*) := Op (Cell × Y)

def capture (W : Gate Y) (j : Cell × Y) :=
  ∑ y, ‖W (none,y) j‖ ^ 2

def blankProb (μ : ProbDist Cell) (ν : ProbDist Y) (W : Gate Y) :=
  ∑ j, ((μ.prod ν).prob j) * capture W j

theorem born (μ : ProbDist Cell) (ν : ProbDist Y) (W : Gate Y) :
    blankProb μ ν W =
      ∑ y, (unitaryConj W (Matrix.diagonal fun j => (((μ.prod ν).prob j : ℝ) : ℂ))
        (none,y) (none,y)).re := by
  simp only [blankProb,capture,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [unitaryConj,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.sq_norm,mul_comm]

theorem row (W : Gate Y) (h : W * Wᴴ = 1) (i : Cell × Y) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have e := congrArg (fun A : Gate Y => (A i i).re) h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.sq_norm,Matrix.one_apply_eq,Complex.one_re] using e

theorem capacity (W : Gate Y) (h : W * Wᴴ = 1) :
    ∑ j, capture W j = Fintype.card Y := by
  unfold capture
  rw [Finset.sum_comm]
  simp [row W h]

theorem capture_le (W : Gate Y) (h : Wᴴ * W = 1) (j : Cell × Y) :
    capture W j ≤ 1 := by
  have e := row Wᴴ (by simpa using h) j
  simp only [Matrix.conjTranspose_apply,norm_star,Fintype.sum_prod_type] at e
  rw [← e]
  exact Finset.single_le_sum (f := fun c : Cell => ∑ y, ‖W (c,y) j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ none)

/-- Split off a uniform component of the bath. The remaining mass
can contribute at most its full weight to the blank outcome. -/
theorem error_floor (μ : ProbDist Cell) (ν : ProbDist Y) (W : Gate Y)
    (h : W * Wᴴ = 1) (k : Wᴴ * W = 1)
    {d M : ℝ} (hd : 0 ≤ d) (low : ∀ y, d ≤ ν.prob y) (top : ∀ a, μ.prob a ≤ M) :
    d * Fintype.card Y * (1 - M) ≤ 1 - blankProb μ ν W := by
  have point (j : Cell × Y) :
      (μ.prod ν).prob j * capture W j ≤
        d * M * capture W j + ((μ.prod ν).prob j - d * μ.prob j.1) := by
    have nonneg : 0 ≤ capture W j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (top j.1) hd) nonneg
    have b := mul_le_of_le_one_right
      (mul_nonneg (μ.nonneg j.1) (sub_nonneg.mpr (low j.2))) (capture_le W k j)
    simp only [ProbDist.prod]
    nlinarith
  have e := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  have s : ∑ j : Cell × Y, μ.prob j.1 = Fintype.card Y := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum,μ.sum_eq_one]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    capacity W h,ProbDist.sum_eq_one,s] at e
  unfold blankProb
  linarith

#print axioms born
#print axioms row
#print axioms capacity
#print axioms capture_le
#print axioms error_floor

def error (ν : ProbDist Y) (W : Gate Y) (t : ℝ) :=
  1 - blankProb (fstDist (joint t)) ν W

theorem pointer_floor (ν : ProbDist Y) (W : Gate Y)
    (h : W * Wᴴ = 1) (k : Wᴴ * W = 1)
    {d : ℝ} (hd : 0 ≤ d) (low : ∀ y, d ≤ ν.prob y) (t : ℝ) (x : Pair) :
    (d * Fintype.card Y / 2) * written t x ≤ error ν W t := by
  have top (a : Cell) : (fstDist (joint t)).prob a ≤ 1 - written t x / 2 := by
    have q : 0 ≤ residual t := Complex.normSq_nonneg _
    have p : 0 ≤ 1 - residual t := by rw [← weights]; exact Complex.normSq_nonneg _
    rw [marginal,success]
    split <;> linarith
  unfold error
  refine le_trans ?_ (error_floor _ ν W h k hd low top)
  exact le_of_eq (by ring)

theorem idle (ν : ProbDist Y) (t : ℝ) (x : Pair) :
    error ν 1 t = written t x := by
  rw [error,born,success]
  have e : ∑ y, ((fstDist (joint t)).prod ν).prob (none,y) = residual t := by
    simp only [ProbDist.prod,← Finset.mul_sum,ν.sum_eq_one,mul_one,marginal,↓reduceIte]
  simp [unitaryConj,e]

variable [Nonempty Y]

theorem obstruction (ν : ProbDist Y) (full : ∀ y, 0 < ν.prob y) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Gate Y), W * Wᴴ = 1 → Wᴴ * W = 1 →
      ∀ t x, c * written t x ≤ error ν W t := by
  obtain ⟨y,_,least⟩ := Finset.exists_min_image Finset.univ ν.prob Finset.univ_nonempty
  refine ⟨ν.prob y * Fintype.card Y / 2,?_,fun W h k =>
    pointer_floor ν W h k (full y).le (fun z => least z (Finset.mem_univ _))⟩
  have := full y
  positivity

theorem exact_clear (ν : ProbDist Y) (full : ∀ y, 0 < ν.prob y) (t : ℝ) (x : Pair) :
    (∃ W : Gate Y, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ error ν W t = 0) ↔ written t x = 0 := by
  constructor
  · rintro ⟨W,h,k,e⟩
    obtain ⟨c,hc,le⟩ := obstruction ν full
    have bound := le W h k t x
    rw [e] at bound
    have nn : 0 ≤ written t x := by rw [success,← weights]; exact Complex.normSq_nonneg _
    exact le_antisymm (nonpos_of_mul_nonpos_right bound hc) nn
  · intro z
    exact ⟨1,by simp,by simp,(idle ν t x).trans z⟩

/-- Each attempt starts with a fresh independent copy of the same bath.
The sum counts expected failures. No independence across attempts is needed
for this expectation. -/
def Unavoidable (ν : ProbDist Y) (times : ℕ → ℝ) :=
  ∀ W : ℕ → Gate Y, (∀ i, W i * (W i)ᴴ = 1) → (∀ i, (W i)ᴴ * W i = 1) →
    Tendsto (fun n => ∑ i ∈ Finset.range n, error ν (W i) (times i)) atTop atTop

theorem unavoidable_iff (ν : ProbDist Y) (full : ∀ y, 0 < ν.prob y)
    (times : ℕ → ℝ) (x : Pair) :
    Unavoidable ν times ↔ ¬ Summable (fun i => written (times i) x) := by
  have nn (i : ℕ) : 0 ≤ written (times i) x := by
    rw [success,← weights]; exact Complex.normSq_nonneg _
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg nn]
  constructor
  · intro h
    simpa only [fun t => idle ν t x] using h (fun _ => 1) (by simp) (by simp)
  · intro h W l r
    obtain ⟨c,hc,le⟩ := obstruction ν full
    refine tendsto_atTop_mono (fun n => ?_) (h.const_mul_atTop hc)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le _ (l i) (r i) _ _

theorem thermal_endpoint (E : Y → ℝ) (r : ℝ) (times : ℕ → ℝ)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Unavoidable (Reservoir.thermal E r) times ↔
    ∀ f, Matches times f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  rw [criterion times (false,true) hk unit]
  exact unavoidable_iff _ (fun y => FoldThermo.prob_pos E r y) times _

#print axioms pointer_floor
#print axioms idle
#print axioms obstruction
#print axioms exact_clear
#print axioms unavoidable_iff
#print axioms thermal_endpoint

def gapEnergy : Cell → ℝ
  | none => 0
  | some _ => 1

abbrev supply (r : ℝ) := Reservoir.thermal gapEnergy r

theorem partition (r : ℝ) :
    FoldThermo.partition gapEnergy r = 1 + 2 * Real.exp (-r) := by
  simp [FoldThermo.partition,FoldThermo.weight,gapEnergy,two_mul]

theorem low_weight {r : ℝ} (hr : 0 ≤ r) (y : Cell) :
    Real.exp (-r) / 3 ≤ (supply r).prob y := by
  have le : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change _ ≤ FoldThermo.prob gapEnergy r y
  rw [FoldThermo.prob,partition]
  refine div_le_div₀ (FoldThermo.weight_pos _ _ _).le ?_ (by positivity) (by linarith)
  cases y <;> simp [FoldThermo.weight,gapEnergy,le]

theorem swapped (ν : ProbDist Cell) (t : ℝ) :
    error ν (flipOp Cell) t = 1 - ν.prob none := by
  rw [error,born]
  have e (y : Cell) : (unitaryConj (flipOp Cell)
      (Matrix.diagonal fun j => ((((fstDist (joint t)).prod ν).prob j : ℝ) : ℂ))
      (none,y) (none,y)).re = (fstDist (joint t)).prob y * ν.prob none := by
    simp [unitaryConj,Matrix.mul_apply,Matrix.conjTranspose_apply,flipOp,
      ite_mul,mul_ite,ProbDist.prod]
  simp only [e,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

theorem achievable (r t : ℝ) :
    error (supply r) (flipOp Cell) t ≤ 2 * Real.exp (-r) := by
  rw [swapped]
  change 1 - FoldThermo.prob gapEnergy r none ≤ _
  rw [FoldThermo.prob,partition]
  simp only [FoldThermo.weight,gapEnergy,mul_zero,Real.exp_zero]
  have p := Real.exp_pos (-r)
  field_simp
  nlinarith [sq_nonneg (Real.exp (-r))]

def Feasible (r times : ℕ → ℝ) :=
  ∃ W : ℕ → Gate Cell, (∀ i, W i * (W i)ᴴ = 1) ∧ (∀ i, (W i)ᴴ * W i = 1) ∧
    Summable (fun i => error (supply (r i)) (W i) (times i))

theorem cooling (r times : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    {p : ℝ} (hp : 0 < p) (active : ∀ i, p ≤ written (times i) (false,true)) :
    Feasible r times ↔ Summable (fun i => Real.exp (-r i)) := by
  constructor
  · rintro ⟨W,l,k,h⟩
    refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) ?_ (h.div_const (p/2))
    intro i
    rw [le_div_iff₀ (half_pos hp)]
    have b := pointer_floor (supply (r i)) _ (l i) (k i) (by positivity)
      (low_weight (hr i)) (times i) (false,true)
    norm_num [Cell] at b
    refine le_trans ?_ b
    nlinarith [mul_le_mul_of_nonneg_left (active i) (Real.exp_pos (-r i)).le]
  · intro h
    have u := unitaryExp_isUnitary (hermitian (β := Cell)) (Real.pi/2)
    rw [half_period] at u
    refine ⟨fun _ => flipOp Cell,fun _ => u.1,fun _ => u.2,?_⟩
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => achievable (r i) (times i)) (h.mul_left 2)
    rw [swapped]
    exact sub_nonneg.mpr (ProbDist.prob_le_one _ _)

theorem log_threshold (times : ℕ → ℝ) {p : ℝ} (hp : 0 < p)
    (active : ∀ i, p ≤ written (times i) (false,true)) {a : ℝ} (ha : 0 ≤ a) :
    Feasible (fun i => a * Real.log (i+1)) times ↔ 1 < a := by
  have nn (i : ℕ) : 0 ≤ a * Real.log (i+1) :=
    mul_nonneg ha (Real.log_nonneg (by simp))
  rw [cooling _ _ nn hp active]
  have e : (fun i : ℕ => Real.exp (-(a * Real.log (i+1)))) =
      fun i : ℕ => 1 / ((↑(i+1) : ℝ) ^ a) := by
    funext i
    rw [Real.exp_neg,one_div,Nat.cast_add,Nat.cast_one,Real.rpow_def_of_pos (by positivity),mul_comm]
  rw [e,summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^a) 1,
    Real.summable_one_div_nat_rpow]

#print axioms partition
#print axioms low_weight
#print axioms swapped
#print axioms achievable
#print axioms cooling
#print axioms log_threshold

end Pointer.FiniteBath


namespace Pointer.Mixed

open scoped Kronecker
open Filter Topology Control FiniteBath

def diagCell (ν : ProbDist Cell) : Op Cell :=
  Matrix.diagonal fun a => ((ν.prob a : ℝ) : ℂ)

def gate (b : Bool) : Equiv.Perm Cell := Equiv.swap none (some b)

theorem disjoint (a : Cell) {b c : Bool} (h : b ≠ c) :
    gate b a ≠ gate c a := by
  cases b <;> cases c <;> try contradiction
  all_goals
    cases a with
    | none => decide
    | some d => cases d <;> decide

theorem reduced_mixed (ν : ProbDist Cell) (ρ : Op Pair) :
    trMem (unitaryConj V (ρ ⊗ₖ diagCell ν)) = average phase 2 ρ := by
  rw [dephase]
  ext i j
  simp only [trMem,action,route,Matrix.kroneckerMap_apply,pinch_apply]
  by_cases e : i.1 = j.1
  · have s : ∑ a, (ν.prob (gate j.1 a) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum,Equiv.sum_comp (gate j.1) ν.prob,ν.sum_eq_one,Complex.ofReal_one]
    simp only [e,↓reduceIte,diagCell,Matrix.diagonal_apply_eq,← Finset.mul_sum]
    rw [show ∑ a, (ν.prob ((Equiv.swap none (some j.1)) a) : ℂ) = 1 from s,mul_one]
  · simp only [e,↓reduceIte]
    apply Finset.sum_eq_zero
    intro a _
    have ne := disjoint a e
    unfold gate at ne
    rw [diagCell,Matrix.diagonal_apply_ne _ ne,mul_zero]

theorem pointer_state (ν : ProbDist Cell) (x : Pair) (a c : Cell) :
    trSys (unitaryConj V (basisStateMat x ⊗ₖ diagCell ν)) a c =
      diagCell ν (gate x.1 a) (gate x.1 c) := by
  simp [trSys,action,route,Matrix.kroneckerMap_apply,basisStateMat,Matrix.single_apply,ite_mul,gate]

theorem uniform_output (x : Pair) :
    trSys (unitaryConj V (basisStateMat x ⊗ₖ diagCell ProbDist.uniform)) =
      diagCell ProbDist.uniform := by
  ext a c
  rw [pointer_state]
  simp [diagCell,Matrix.diagonal_apply,(gate x.1).injective.eq_iff,ProbDist.uniform]

def law (ν : ProbDist Cell) : ProbDist (Bool × Cell) where
  prob x := ν.prob (gate x.1 x.2) / 2
  nonneg x := div_nonneg (ν.nonneg _) (by norm_num)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div,Equiv.sum_comp,ν.sum_eq_one,Fintype.sum_bool]
    norm_num

theorem from_pulse (ν : ProbDist Cell) (b : Bool) (a : Cell) :
    (law ν).prob (b,a) =
      (trSys (unitaryConj V (basisStateMat (b,!b) ⊗ₖ diagCell ν)) a a).re / 2 := by
  rw [pointer_state]
  simp [diagCell,law]

theorem first (ν : ProbDist Cell) : fstDist (law ν) = ProbDist.uniformBit := by
  ext b
  simp only [fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,law]
  have e (x : Bool) : (∑ a, if x = b then ν.prob (gate x a) / 2 else 0) =
      if x = b then (1:ℝ)/2 else 0 := by
    by_cases h : x = b
    · simp only [h,↓reduceIte,← Finset.sum_div,Equiv.sum_comp,ν.sum_eq_one]
    · simp [h]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp [ProbDist.uniformBit,ProbDist.uniform]

#print axioms disjoint
#print axioms reduced_mixed
#print axioms pointer_state
#print axioms uniform_output
#print axioms from_pulse
#print axioms first

theorem erased_iff (ν : ProbDist Cell) :
    mutualInfo (law ν) = 0 ↔ ν = ProbDist.uniform := by
  constructor
  · intro h
    have ind := indep_of_condEntropy_eq (sub_eq_zero.mp h).symm
    rw [first] at ind
    have same (a : Cell) : ν.prob (gate false a) = ν.prob (gate true a) := by
      have l := congrArg (fun p : ProbDist (Bool × Cell) => p.prob (false,a)) ind
      have r := congrArg (fun p : ProbDist (Bool × Cell) => p.prob (true,a)) ind
      simp only [law,ProbDist.prod,ProbDist.uniformBit,ProbDist.uniform] at l r
      linarith
    have a := same none
    have b := same (some false)
    have c := ν.sum_eq_one
    simp [Cell,gate] at a b c
    rw [show Equiv.swap (none : Cell) (some true) (some false) = some false by decide] at b
    ext x
    norm_num [Cell,ProbDist.uniform]
    cases x with
    | none => linarith
    | some y => cases y <;> linarith
  · rintro rfl
    have h : law ProbDist.uniform = ProbDist.uniformBit.prod ProbDist.uniform := by
      ext x
      simp [law,ProbDist.uniformBit,ProbDist.prod,ProbDist.uniform]
      ring
    rw [mutualInfo,h,sndDist_prod,condEntropy_prod,sub_self]

theorem supply_uniform (r : ℝ) :
    supply r = ProbDist.uniform ↔ r = 0 := by
  constructor
  · intro e
    have p : (supply r).prob none = (supply r).prob (some true) := by
      rw [e]; rfl
    change FoldThermo.prob gapEnergy r none = FoldThermo.prob gapEnergy r (some true) at p
    rw [FoldThermo.prob,FoldThermo.prob,div_left_inj₀ (FoldThermo.partition_pos _ _).ne'] at p
    simp [FoldThermo.weight,gapEnergy] at p
    have e := congrArg Real.log p
    simpa [eq_comm] using e
  · rintro rfl
    ext a
    change FoldThermo.prob gapEnergy 0 a = _
    rw [FoldThermo.prob,FiniteBath.partition]
    norm_num [Cell,ProbDist.uniform,FoldThermo.weight]

theorem supplied_info (r : ℝ) : mutualInfo (law (supply r)) = 0 ↔ r = 0 :=
  (erased_iff _).trans (supply_uniform r)

#print axioms erased_iff
#print axioms supply_uniform
#print axioms supplied_info

theorem refill (μ ν : ProbDist Cell) :
    trMem (unitaryConj (unitaryExp (hermitian (β := Cell)) (Real.pi/2))
      (diagCell μ ⊗ₖ diagCell ν)) = diagCell ν := by
  rw [half_period]
  have e (A : Op (Cell × Cell)) (i j : Cell × Cell) :
      unitaryConj (flipOp Cell) A i j = A i.swap j.swap := by
    simp [unitaryConj,Matrix.mul_apply,flipOp,Matrix.conjTranspose_apply,ite_mul,mul_ite]
  ext i j
  simp only [trMem,e,Prod.swap_prod_mk,Matrix.kroneckerMap_apply,← Finset.sum_mul]
  simp [diagCell,← Complex.ofReal_sum,μ.sum_eq_one]

/-- An independent bath copy is swapped in before each pulse.
The reduced probe map is independent of the bath temperature. -/
theorem reuse (μ : ProbDist Cell) (r : ℝ) (ρ : Op Pair) :
    let fresh := trMem (unitaryConj (unitaryExp (hermitian (β := Cell)) (Real.pi/2))
      (diagCell μ ⊗ₖ diagCell (supply r)))
    trMem (unitaryConj (pulse (Real.pi/2)) (ρ ⊗ₖ fresh)) = average phase 2 ρ := by
  dsimp only
  rw [refill,pulse,realization,reduced_mixed]

def gain (ν : ProbDist Cell) (_ : ℕ) := mutualInfo (law ν)

theorem nonneg (ν : ProbDist Cell) (n : ℕ) : 0 ≤ gain ν n := mutualInfo_nonneg _

def matched (ν : ProbDist Cell) (f : Profile) (k : Vec 4) :=
  (∀ n, areaIntegral f k 0 n = 2 * ∑ i ∈ Finset.range n, gain ν i) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem exists_match (ν : ProbDist Cell) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    matched ν (response (nonneg ν)) k := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

theorem uniform_clock (t : ℝ) :
    affineClock (response (nonneg ProbDist.uniform)) t = t := by
  have z := (erased_iff ProbDist.uniform).mpr rfl
  simp [affineClock,response,scale,rate,gain,z]

theorem endpoint_iff (ν : ProbDist Cell) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, matched ν f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔ ν ≠ ProbDist.uniform := by
  constructor
  · intro all eq
    subst ν
    obtain ⟨L,h⟩ := (all _ (exists_match ProbDist.uniform hk unit)).1
    have e : affineClock (response (nonneg ProbDist.uniform)) = id := funext uniform_clock
    rw [e] at h
    exact not_tendsto_atTop_of_tendsto_nhds h tendsto_id
  · intro ne f h
    have p : 0 < mutualInfo (law ν) :=
      lt_of_le_of_ne (mutualInfo_nonneg _) (Ne.symm (mt (erased_iff ν).mp ne))
    apply forced_endpoint f hk unit _ h.1 _ h.2
    simpa [gain] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const p

#print axioms refill
#print axioms reuse
#print axioms nonneg
#print axioms exists_match
#print axioms uniform_clock
#print axioms endpoint_iff

/-- Access to the label before coupling changes what can be recovered. -/
def decode (initial final : Cell) : Bool :=
  if gate true initial = final then true else false

theorem recover (a : Cell) (b : Bool) : decode a (gate b a) = b := by
  cases b
  · simp [decode,disjoint a (show true ≠ false by decide)]
  · simp [decode]

theorem uniform_marginal (ρ : DensityMatrix Pair) :
    trSys (unitaryConj V (ρ.mat ⊗ₖ diagCell ProbDist.uniform)) =
      diagCell ProbDist.uniform := by
  ext a c
  have inv (i : Pair) : diagCell ProbDist.uniform (gate i.1 a) (gate i.1 c) =
      diagCell ProbDist.uniform a c := by
    simp [diagCell,Matrix.diagonal_apply,(gate i.1).injective.eq_iff,ProbDist.uniform]
  have tr : ∑ i, ρ.mat i i = 1 := ρ.trace_eq_one
  simp only [trSys,action,route,Matrix.kroneckerMap_apply]
  unfold gate at inv
  simp only [inv,← Finset.sum_mul,tr,one_mul]

theorem thermal_criterion (r : ℝ) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, matched (supply r) f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔ r ≠ 0 := by
  rw [endpoint_iff _ hk unit,ne_eq,supply_uniform]

#print axioms recover
#print axioms uniform_marginal
#print axioms thermal_criterion

end Pointer.Mixed


namespace Pointer.Mixed

open Filter Topology FiniteBath FoldThermo

def branch (ν : ProbDist Cell) (b : Bool) : ProbDist Cell where
  prob a := ν.prob (gate b a)
  nonneg a := ν.nonneg (gate b a)
  sum_eq_one := (Equiv.sum_comp (gate b) ν.prob).trans ν.sum_eq_one

theorem gain_eq (ν : ProbDist Cell) :
    mutualInfo (law ν) = shannonEntropy (sndDist (law ν)) - shannonEntropy ν := by
  have h (b : Bool) (a : Cell) :
      (law ν).prob (b,a) = (fstDist (law ν)).prob b * (branch ν b).prob a := by
    rw [first]
    simp [law,branch,ProbDist.uniformBit,ProbDist.uniform]
    ring
  have e (b : Bool) : shannonEntropy (branch ν b) = shannonEntropy ν :=
    Equiv.sum_comp (gate b) (fun a => Real.negMulLog (ν.prob a))
  rw [mutualInfo,condEntropy_eq_sum_of_cond _ _ h]
  simp only [e,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

theorem output (ν : ProbDist Cell) (a : Cell) :
    (sndDist (law ν)).prob a =
      ν.prob (gate true a) / 2 + ν.prob (gate false a) / 2 := by
  simp only [sndDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,law]
  simp

def bitEnergy (b : Bool) : ℝ := if b then 1 else 0
def active (r : ℝ) := (supply r).prob none + (supply r).prob (some true)

theorem split_weight (r : ℝ) (b : Bool) :
    (supply r).prob (if b then some true else none) =
      active r * (Reservoir.thermal bitEnergy r).prob b := by
  have h : FoldThermo.partition bitEnergy r = Real.exp (-r) + 1 := by
    simp [FoldThermo.partition,weight,bitEnergy]
  have p := Real.exp_pos (-r)
  cases b <;> simp [active,supply,Reservoir.thermal,prob,FiniteBath.partition,h,
    weight,bitEnergy,gapEnergy] <;> field_simp <;> ring

theorem conversion (r : ℝ) :
    mutualInfo (law (supply r)) = active r * info bitEnergy (gibbs bitEnergy r) := by
  have equal : (supply r).prob (some false) = (supply r).prob (some true) := rfl
  have half (b : Bool) :
      (sndDist (law (supply r))).prob (some b) = active r * (1/2) := by
    rw [output,active]
    cases b <;> simp [gate,Equiv.swap_apply_def,equal] <;> ring
  have empty : (sndDist (law (supply r))).prob none = (supply r).prob (some true) := by
    rw [output]
    simp [gate,equal]
  have ent : ∀ b : Bool, Real.negMulLog ((supply r).prob (if b then some true else none)) =
      (Reservoir.thermal bitEnergy r).prob b * Real.negMulLog (active r) +
      active r * Real.negMulLog ((Reservoir.thermal bitEnergy r).prob b) := by
    intro b
    rw [split_weight,Real.negMulLog_mul]
  have norm := (Reservoir.thermal bitEnergy r).sum_eq_one
  rw [Fintype.sum_bool] at norm
  have h1 := ent true
  have h0 := ent false
  simp only [↓reduceIte,Bool.false_eq_true] at h1 h0
  have hlog : Real.negMulLog (1/2) = Real.log 2 / 2 := by
    simp [Real.negMulLog]
    ring
  rw [gain_eq,← Reuse.thermal_info]
  simp only [shannonEntropy,Fintype.sum_option,Fintype.sum_bool,half,empty,equal,
    Real.negMulLog_mul,hlog,h1,h0,Fintype.card_bool,Nat.cast_ofNat]
  linear_combination -Real.negMulLog (active r) * norm

#print axioms gain_eq
#print axioms output
#print axioms split_weight
#print axioms conversion

theorem active_bounds (r : ℝ) : 1/2 ≤ active r ∧ active r ≤ 1 := by
  have eq := (supply r).sum_eq_one
  have same : (supply r).prob (some false) = (supply r).prob (some true) := rfl
  rw [Fintype.sum_option,Fintype.sum_bool,same] at eq
  unfold active
  constructor
  · linarith [(supply r).nonneg none]
  · linarith [(supply r).nonneg (some true)]

def order (r : ℝ) := info bitEnergy (gibbs bitEnergy r)

theorem quadratic_order {r : ℝ} (hr : 0 ≤ r) :
    ∃ d ∈ Set.Icc 0 r, order r = varE bitEnergy d / 2 * r^2 := by
  have zero : order 0 = 0 := sub_self _
  rcases hr.eq_or_lt with h|h
  · subst r
    exact ⟨0,⟨le_rfl,le_rfl⟩,by simp [zero]⟩
  have der (x : ℝ) : HasDerivAt order (x * varE bitEnergy x) x :=
    (hasDerivAt_info_locked bitEnergy x).2
  have dc : Continuous order := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  have ds (x : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  obtain ⟨c,hc,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope order
    (fun z => z * varE bitEnergy z) h dc.continuousOn (fun x _ => der x)
    (fun z => z^2) (fun z => 2*z) (by fun_prop) (fun x _ => ds x)
  refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
  rw [zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at e
  apply mul_left_cancel₀ hc.1.ne'
  linear_combination -e / 2

def recorded (r : ℕ → ℝ) (i : ℕ) := mutualInfo (law (supply (r i)))

theorem order_nonneg (r : ℝ) : 0 ≤ order r := by
  have e := mutualInfo_nonneg (law (supply r))
  rw [conversion] at e
  exact nonneg_of_mul_nonneg_right e (by linarith [(active_bounds r).1] : 0 < active r)

theorem comparable (r : ℕ → ℝ) :
    Summable (recorded r) ↔ Summable (fun i => order (r i)) := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun i => order_nonneg _) ?_ (h.mul_left 2)
    intro i
    rw [recorded,conversion]
    change order (r i) ≤ 2 * (active (r i) * order (r i))
    nlinarith [mul_le_mul_of_nonneg_right (active_bounds (r i)).1 (order_nonneg (r i))]
  · intro h
    refine Summable.of_nonneg_of_le (fun i => mutualInfo_nonneg _) ?_ h
    intro i
    rw [recorded,conversion]
    exact mul_le_of_le_one_left (order_nonneg _) (active_bounds _).2

#print axioms active_bounds
#print axioms quadratic_order
#print axioms order_nonneg
#print axioms comparable

variable (temp : ℕ → ℝ)

theorem recorded_nonneg (n : ℕ) : 0 ≤ recorded temp n := mutualInfo_nonneg _

theorem summable_iff {M : ℝ}
    (bounds : ∀ i, temp i ∈ Set.Icc 0 M) :
    Summable (recorded temp) ↔ Summable (fun i => (temp i)^2) := by
  rw [comparable]
  have diff : bitEnergy false ≠ bitEnergy true := by simp [bitEnergy]
  have nonempty : (Set.Icc 0 M).Nonempty := ⟨_,bounds 0⟩
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn nonempty (Current.variance_cont bitEnergy).continuousOn
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn nonempty (Current.variance_cont bitEnergy).continuousOn
  constructor
  · intro hs
    have pos := half_pos (Current.variance_pos bitEnergy diff l)
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ (hs.div_const (varE bitEnergy l / 2))
    intro i
    obtain ⟨d,hd,eq⟩ := quadratic_order (bounds i).1
    rw [le_div_iff₀ pos]
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hl (show d ∈ Set.Icc 0 M from ⟨hd.1,hd.2.trans (bounds i).2⟩))
        (by norm_num)) (sq_nonneg _)
  · intro hs
    refine Summable.of_nonneg_of_le (fun i => order_nonneg (temp i)) ?_ (hs.mul_left (varE bitEnergy u / 2))
    intro i
    obtain ⟨d,hd,eq⟩ := quadratic_order (bounds i).1
    rw [eq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hu (show d ∈ Set.Icc 0 M from ⟨hd.1,hd.2.trans (bounds i).2⟩))
        (by norm_num)) (sq_nonneg _)

/-- Fixed resonant pulses, with an independent thermal cell and an
independent uniform input bit at each step. The geometry is matched
to the resulting mutual information at the integer endpoints. -/
def Tracks (f : Profile) (k : Vec 4) :=
  (∀ n, areaIntegral f k 0 n = 2 * ∑ i ∈ Finset.range n, recorded temp i) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

theorem realizes {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    Tracks temp (response (recorded_nonneg temp)) k := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time unit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,unit]
  norm_num

theorem criterion {M : ℝ}
    (bounds : ∀ i, temp i ∈ Set.Icc 0 M) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Tracks temp f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
      ¬ Summable (fun i => (temp i)^2) := by
  rw [← summable_iff temp bounds,not_summable_iff_tendsto_nat_atTop_of_nonneg
    (recorded_nonneg temp)]
  constructor
  · intro all
    have big := (all _ (realizes temp hk unit)).2
    exact Source.growth_of_samples
      (fun t => ricciSquare (response (recorded_nonneg temp)) (ray k t))
      (fun n => ∑ i ∈ Finset.range n, recorded temp i)
      (fun _ => Finset.sum_nonneg fun i _ => recorded_nonneg temp i)
      (Source.response_square (recorded_nonneg temp) unit) big
  · intro grows f fits
    exact forced_endpoint f hk unit _ fits.1 grows fits.2

theorem shared_threshold {M : ℝ} (bounds : ∀ i, temp i ∈ Set.Icc 0 M)
    {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Tracks temp f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔
    (∀ f, Current.Matches gapEnergy temp f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) := by
  have diff : gapEnergy none ≠ gapEnergy (some true) := by simp [gapEnergy]
  rw [criterion temp bounds hk unit,Current.criterion gapEnergy temp diff bounds hk unit]

#print axioms recorded_nonneg
#print axioms summable_iff
#print axioms realizes
#print axioms criterion
#print axioms shared_threshold


theorem power_law {p : ℝ} (hp : 0 ≤ p) {k : Vec 4} (hk : IsNull k) (unit : k 0 = 1) :
    (∀ f, Tracks (Current.tailTemp p) f k →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) ↔ p ≤ 1/2 := by
  have b (i : ℕ) : Current.tailTemp p i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold Current.tailTemp
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (Real.one_le_rpow (by simp) hp) |>.trans (by norm_num)⟩
  have diff : gapEnergy none ≠ gapEnergy (some true) := by simp [gapEnergy]
  rw [shared_threshold _ b hk unit,Current.power_threshold gapEnergy hp diff hk unit]

#print axioms power_law

end Pointer.Mixed


namespace Pointer.Mixed

open Filter Topology FiniteBath FoldThermo

theorem bit_variance : varE bitEnergy 0 = 1/4 := by
  norm_num [varE,meanE,prob,FoldThermo.partition,weight,bitEnergy]

theorem cell_variance : varE gapEnergy 0 = 2/9 := by
  norm_num [varE,meanE,prob,FoldThermo.partition,weight,gapEnergy,Cell]

theorem continuous_active : Continuous active := by
  have p (a : Cell) : Continuous (fun r => FoldThermo.prob gapEnergy r a) :=
    (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_weight gapEnergy r a).continuousAt).div
      (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_partition gapEnergy r).continuousAt)
      (fun r => (partition_pos gapEnergy r).ne')
  exact (p none).add (p (some true))

theorem active_zero : active 0 = 2/3 := by
  unfold active
  rw [(supply_uniform 0).mpr rfl]
  norm_num [ProbDist.uniform,Cell]

variable (temp : ℕ → ℝ) (nn : ∀ i, 0 ≤ temp i) (small : Tendsto temp atTop (𝓝 0))

include nn small in
theorem coefficients :
    ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 (1/12)) ∧ Tendsto b atTop (𝓝 (1/9)) ∧
      (∀ i, recorded temp i = a i * (temp i)^2) ∧
      (∀ i, Current.source gapEnergy temp i = b i * (temp i)^2) := by
  choose x hx ex using fun i => quadratic_order (nn i)
  choose y hy ey using fun i => Current.quadratic gapEnergy (nn i)
  have tx : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun i => (hx i).1) (fun i => (hx i).2)
  have ty : Tendsto y atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun i => (hy i).1) (fun i => (hy i).2)
  refine ⟨fun i => active (temp i) * (varE bitEnergy (x i)/2),
    fun i => varE gapEnergy (y i)/2,?_,?_,?_,?_⟩
  · have h := (continuous_active.continuousAt.tendsto.comp small).mul
      (((Current.variance_cont bitEnergy).continuousAt.tendsto.comp tx).div_const 2)
    rw [bit_variance,active_zero,show (2:ℝ)/3 * (1/4/2) = 1/12 by norm_num] at h
    exact h
  · have h := ((Current.variance_cont gapEnergy).continuousAt.tendsto.comp ty).div_const 2
    rw [cell_variance,show (2:ℝ)/9/2 = 1/9 by norm_num] at h
    exact h
  · intro i
    rw [recorded,conversion,mul_assoc]
    exact congrArg (active (temp i) * ·) (ex i)
  · intro i
    rw [Current.source_eq]
    exact ey i

#print axioms bit_variance
#print axioms cell_variance
#print axioms continuous_active
#print axioms active_zero
#print axioms coefficients

variable (large : ¬ Summable (fun i => (temp i)^2))

include large in
theorem weighted_growth {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, a i * (temp i)^2) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually (lt_mem_nhds (half_lt_self hc)))
  let gap (n : ℕ) := (∑ i ∈ Finset.range n, a i * (temp i)^2) -
    c/2 * ∑ i ∈ Finset.range n, (temp i)^2
  have cmp (n : ℕ) (hn : N ≤ n) : gap N ≤ gap n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      simp only [gap,Finset.sum_range_succ]
      linarith [mul_le_mul_of_nonneg_right (show c/2 ≤ a n from (hN n hn).le) (sq_nonneg (temp n))]
  have grows := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (temp i))).mp large
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_left _ (gap N) (grows.const_mul_atTop (half_pos hc)))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact le_sub_iff_add_le.mp (cmp n hn)

include large in
theorem normalized_limit {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, a i * (temp i)^2) /
      (∑ i ∈ Finset.range n, (temp i)^2)) atTop (𝓝 c) := by
  have grows := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (temp i))).mp large
  have pos := grows.eventually (eventually_gt_atTop 0)
  apply tendsto_order.2
  constructor
  · intro l hl
    have d := weighted_growth temp large (ha.sub_const l) (sub_pos.mpr hl)
    filter_upwards [pos,d.eventually (eventually_gt_atTop 0)] with n hn h
    rw [lt_div_iff₀ hn]
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    exact sub_pos.mp h
  · intro u hu
    have d := weighted_growth temp large (ha.const_sub u) (sub_pos.mpr hu)
    filter_upwards [pos,d.eventually (eventually_gt_atTop 0)] with n hn h
    rw [div_lt_iff₀ hn]
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    exact sub_pos.mp h

include nn small large in
theorem total_ratio :
    Tendsto (fun n => (∑ i ∈ Finset.range n, recorded temp i) /
      (∑ i ∈ Finset.range n, Current.source gapEnergy temp i)) atTop (𝓝 (3/4)) := by
  obtain ⟨a,b,ha,hb,ea,eb⟩ := coefficients temp nn small
  have e := (normalized_limit temp large ha).div (normalized_limit temp large hb) (by norm_num)
  rw [show (1:ℝ)/12 / (1/9) = 3/4 by norm_num] at e
  have grows := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (temp i))).mp large
  apply e.congr'
  filter_upwards [grows.eventually (eventually_gt_atTop 0)] with n hn
  simp only [ea,eb]
  exact div_div_div_cancel_right₀ hn.ne' _ _

#print axioms weighted_growth
#print axioms normalized_limit
#print axioms total_ratio

include nn small large in
theorem area_ratio {f g : Profile} {k : Vec 4}
    (p : Tracks temp f k) (q : Current.Matches gapEnergy temp g k) :
    Tendsto (fun n : ℕ => areaIntegral f k 0 n / areaIntegral g k 0 n)
      atTop (𝓝 (3/4)) := by
  apply (total_ratio temp nn small large).congr
  intro n
  rw [p.1,q.1,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

include nn small large in
theorem incompatible {f : Profile} {k : Vec 4} (p : Tracks temp f k) :
    ¬ Current.Matches gapEnergy temp f k := by
  intro q
  have e := area_ratio temp nn small large p q
  obtain ⟨n,h1,h2⟩ := ((e.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 3/4))).and
    (e.eventually (gt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)))).exists
  by_cases z : areaIntegral f k 0 n = 0
  · simp [z] at h1
  · simp [div_self z] at h2

include nn small large in
/-- Only the explicit smooth response profiles have the sample identity
used below. The integrated ratio above is independent of interpolation. -/
theorem curvature_ratio {k : Vec 4} (unit : k 0 = 1) :
    Tendsto (fun n : ℕ =>
      ricciSquare (response (recorded_nonneg temp)) (ray k (n+1)) /
      ricciSquare (response (Current.positive gapEnergy temp)) (ray k (n+1)))
      atTop (𝓝 (81/256)) := by
  have e := (total_ratio temp nn small large).pow 4
  rw [show ((3:ℝ)/4)^4 = 81/256 by norm_num] at e
  apply e.congr
  intro n
  rw [Source.response_square _ unit,Source.response_square _ unit,
    mul_div_mul_left _ _ (by norm_num : (36:ℝ) ≠ 0),div_pow]

#print axioms area_ratio
#print axioms incompatible
#print axioms curvature_ratio

end Pointer.Mixed


namespace Pointer.Mixed

open Filter Topology FiniteBath FoldThermo

/-- Only the outgoing pointer marginal is reused. Each input bit is fresh
and uniform. The gain is evaluated immediately after that contact. -/
def reuseCell (ν : ProbDist Cell) := sndDist (law ν)

def leftOver (ν : ProbDist Cell) := Real.log 3 - shannonEntropy ν

def gainAt (ν : ProbDist Cell) (n : ℕ) :=
  mutualInfo (law (reuseCell^[n] ν))

theorem balance (ν : ProbDist Cell) :
    leftOver ν = mutualInfo (law ν) + leftOver (reuseCell ν) := by
  rw [gain_eq,reuseCell,leftOver,leftOver]
  ring

theorem finite_balance (ν : ProbDist Cell) (n : ℕ) :
    ∑ i ∈ Finset.range n, gainAt ν i = shannonEntropy (reuseCell^[n] ν) - shannonEntropy ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,gainAt,gain_eq,Function.iterate_succ_apply']
    unfold reuseCell
    ring

theorem complement (ν : ProbDist Cell) (a : Cell) :
    (reuseCell ν).prob a = (1 - ν.prob (a.map Bool.not)) / 2 := by
  rw [reuseCell,output]
  have e := ν.sum_eq_one
  rw [Fintype.sum_option,Fintype.sum_bool] at e
  cases a with
  | none => simp [gate]; linarith
  | some b => cases b <;> simp [gate,Equiv.swap_apply_def] <;> linarith

theorem deviation (ν : ProbDist Cell) (a : Cell) (n : ℕ) :
    |(reuseCell^[n] ν).prob a - 1/3| ≤ (1/2 : ℝ)^n := by
  induction n generalizing a with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    rw [abs_le]
    constructor <;> linarith [ν.nonneg a,ν.prob_le_one a]
  | succ n ih =>
    have e := abs_le.mp (ih (a.map Bool.not))
    rw [Function.iterate_succ_apply',complement,pow_succ,abs_le]
    constructor <;> linarith [e.1,e.2]

theorem uniform_limit (ν : ProbDist Cell) (a : Cell) :
    Tendsto (fun n => (reuseCell^[n] ν).prob a) atTop (𝓝 (1/3)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun n => dist_nonneg) ?_
  intro n
  simpa only [Real.dist_eq] using deviation ν a n

theorem entropy_limit (ν : ProbDist Cell) :
    Tendsto (fun n => shannonEntropy (reuseCell^[n] ν)) atTop (𝓝 (Real.log 3)) := by
  have e : Real.log 3 = shannonEntropy (ProbDist.uniform (Ω := Cell)) := by
    rw [shannonEntropy_uniform]
    norm_num [Cell]
  rw [e]
  unfold shannonEntropy
  apply tendsto_finsetSum
  intro i _
  have h : Tendsto (fun n => (reuseCell^[n] ν).prob i) atTop
      (𝓝 ((ProbDist.uniform (Ω := Cell)).prob i)) := by
    simpa [ProbDist.uniform,Cell] using uniform_limit ν i
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp h

theorem exhausted (ν : ProbDist Cell) : HasSum (gainAt ν) (leftOver ν) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (show ∀ i, 0 ≤ gainAt ν i from fun i => mutualInfo_nonneg _)]
  simp only [finite_balance]
  exact (entropy_limit ν).sub_const _

#print axioms balance
#print axioms finite_balance
#print axioms complement
#print axioms deviation
#print axioms uniform_limit
#print axioms entropy_limit
#print axioms exhausted

def cellOrder (r : ℝ) := info gapEnergy (gibbs gapEnergy r)

theorem cell_total (r : ℝ) : leftOver (supply r) = cellOrder r := by
  simpa [leftOver,Cell,cellOrder,supply] using Reuse.thermal_info gapEnergy r

theorem lifetime (r : ℝ) :
    HasSum (gainAt (supply r)) (cellOrder r) := by
  rw [← cell_total]
  exact exhausted _

theorem remainder (r : ℝ) :
    HasSum (gainAt (reuseCell (supply r))) (cellOrder r - mutualInfo (law (supply r))) := by
  rw [← cell_total,balance,add_sub_cancel_left]
  exact exhausted _

theorem quadratic_cell {r : ℝ} (hr : 0 ≤ r) :
    ∃ d ∈ Set.Icc 0 r, cellOrder r = varE gapEnergy d / 2 * r^2 := by
  have zero : cellOrder 0 = 0 := sub_self _
  rcases hr.eq_or_lt with h|h
  · subst r
    exact ⟨0,⟨le_rfl,le_rfl⟩,by simp [zero]⟩
  have der (x : ℝ) : HasDerivAt cellOrder (x * varE gapEnergy x) x :=
    (hasDerivAt_info_locked gapEnergy x).2
  have dc : Continuous cellOrder := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  have ds (x : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  obtain ⟨c,hc,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope cellOrder
    (fun z => z * varE gapEnergy z) h dc.continuousOn (fun x _ => der x)
    (fun z => z^2) (fun z => 2*z) (by fun_prop) (fun x _ => ds x)
  refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
  rw [zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at e
  apply mul_left_cancel₀ hc.1.ne'
  linear_combination -e / 2

variable (temp : ℕ → ℝ) (nn : ∀ i, 0 ≤ temp i) (small : Tendsto temp atTop (𝓝 0))
  (large : ¬ Summable (fun i => (temp i)^2))

theorem ledger (i : ℕ) :
    recorded temp i + leftOver (reuseCell (supply (temp i))) + Current.source gapEnergy temp i =
      temp i * locked gapEnergy (gibbs gapEnergy (temp i)) := by
  rw [recorded,← balance,cell_total,cellOrder,info_eq_locked,Current.source_eq]
  ring

include nn small large in
theorem lifetime_ratio :
    Tendsto (fun n => (∑ i ∈ Finset.range n, leftOver (supply (temp i))) /
      (∑ i ∈ Finset.range n, Current.source gapEnergy temp i)) atTop (𝓝 1) := by
  choose x hx ex using fun i => quadratic_cell (nn i)
  have tx : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun i => (hx i).1) (fun i => (hx i).2)
  have h := ((Current.variance_cont gapEnergy).continuousAt.tendsto.comp tx).div_const 2
  rw [cell_variance,show (2:ℝ)/9/2 = 1/9 by norm_num] at h
  obtain ⟨_,b,_,hb,_,eb⟩ := coefficients temp nn small
  have e := (normalized_limit temp large h).div (normalized_limit temp large hb) (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/9 ≠ 0)] at e
  have grows := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (temp i))).mp large
  apply e.congr'
  filter_upwards [grows.eventually (eventually_gt_atTop 0)] with n hn
  simp only [cell_total,ex,eb]
  exact div_div_div_cancel_right₀ hn.ne' _ _

include nn small large in
theorem remainder_ratio :
    Tendsto (fun n => (∑ i ∈ Finset.range n, leftOver (reuseCell (supply (temp i)))) /
      (∑ i ∈ Finset.range n, Current.source gapEnergy temp i)) atTop (𝓝 (1/4)) := by
  have e := (lifetime_ratio temp nn small large).sub (total_ratio temp nn small large)
  rw [show (1:ℝ)-3/4 = 1/4 by norm_num] at e
  apply e.congr
  intro n
  simp only [← sub_div,← Finset.sum_sub_distrib,recorded]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [balance,add_sub_cancel_left]

#print axioms cell_total
#print axioms lifetime
#print axioms remainder
#print axioms quadratic_cell
#print axioms ledger
#print axioms lifetime_ratio
#print axioms remainder_ratio

def spent (depth : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range (depth i), gainAt (supply (temp i)) j

theorem finite_depth :
    ∃ depth : ℕ → ℕ, (∀ i, 0 < depth i) ∧
      Summable (fun i => leftOver (supply (temp i)) - spent temp depth i) := by
  have pick (i : ℕ) : ∃ n : ℕ, 0 < n ∧
      |leftOver (supply (temp i)) - ∑ j ∈ Finset.range n, gainAt (supply (temp i)) j| ≤
        (1/2 : ℝ)^i := by
    have e := (exhausted (supply (temp i))).tendsto_sum_nat
    obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((Metric.tendsto_nhds.mp e) ((1/2 : ℝ)^i) (by positivity))).exists
    rw [Real.dist_eq,abs_sub_comm] at h
    exact ⟨n,hn,h.le⟩
  choose d hd he using pick
  refine ⟨d,hd,?_⟩
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro i
  rw [Real.norm_eq_abs]
  exact he i

include nn small large in
theorem finite_ratio :
    ∃ depth : ℕ → ℕ, (∀ i, 0 < depth i) ∧
      Tendsto (fun n => (∑ i ∈ Finset.range n, spent temp depth i) /
        (∑ i ∈ Finset.range n, Current.source gapEnergy temp i)) atTop (𝓝 1) := by
  obtain ⟨d,hd,h⟩ := finite_depth temp
  refine ⟨d,hd,?_⟩
  obtain ⟨_,b,_,hb,_,eb⟩ := coefficients temp nn small
  have growth : Tendsto (fun n => ∑ i ∈ Finset.range n, Current.source gapEnergy temp i)
      atTop atTop := by
    simp only [eb]
    exact weighted_growth temp large hb (by norm_num)
  have e := (lifetime_ratio temp nn small large).sub
    (h.hasSum.tendsto_sum_nat.div_atTop growth)
  rw [sub_zero] at e
  apply e.congr
  intro n
  simp only [Finset.sum_sub_distrib,← sub_div,sub_sub_cancel]

#print axioms finite_depth
#print axioms finite_ratio

end Pointer.Mixed


namespace Pointer.Mixed.History

open Filter Topology FiniteBath

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Newest bit first. The whole history acts by a permutation of the pointer. -/
def act : (n : ℕ) → Bits n → Equiv.Perm Cell
  | 0, _ => 1
  | n+1, w => gate (w 0) * act n (fun i => w i.succ)

def given (ν : ProbDist Cell) (n : ℕ) (w : Bits n) : ProbDist Cell where
  prob a := ν.prob ((act n w).symm a)
  nonneg _ := ν.nonneg _
  sum_eq_one := (Equiv.sum_comp _ ν.prob).trans ν.sum_eq_one

def joint (ν : ProbDist Cell) (n : ℕ) : ProbDist (Bits n × Cell) where
  prob x := (ProbDist.uniformBits n).prob x.1 * (given ν n x.1).prob x.2
  nonneg x := mul_nonneg (ProbDist.nonneg _ x.1) (ProbDist.nonneg _ x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]

theorem inputs (ν : ProbDist Cell) (n : ℕ) :
    fstDist (joint ν n) = ProbDist.uniformBits n := by
  ext w
  simp only [fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,joint]
  have e (x : Bits n) :
      (∑ a, if x = w then (ProbDist.uniformBits n).prob x * (given ν n x).prob a else 0) =
        if x = w then (ProbDist.uniformBits n).prob x else 0 := by
    by_cases h : x = w <;> simp [h,← Finset.mul_sum,ProbDist.sum_eq_one]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

theorem marginal (ν : ProbDist Cell) (n : ℕ) (a : Cell) :
    (sndDist (joint ν n)).prob a = ∑ w, (joint ν n).prob (w,a) := by
  simp only [sndDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  simp

theorem cons (ν : ProbDist Cell) (n : ℕ) (b : Bool) (w : Bits n) (a : Cell) :
    (joint ν (n+1)).prob (Fin.cons b w,a) = (joint ν n).prob (w,gate b a) / 2 := by
  have e : (act (n+1) (Fin.cons b w)).symm a = (act n w).symm (gate b a) := by
    apply (act (n+1) (Fin.cons b w)).injective
    simp [act,gate,Equiv.Perm.mul_apply]
  simp only [joint,given,e]
  simp [ProbDist.uniformBits,ProbDist.pi,
    ProbDist.uniformBit,ProbDist.uniform]
  ring

theorem final_cell (ν : ProbDist Cell) (n : ℕ) :
    sndDist (joint ν n) = reuseCell^[n] ν := by
  induction n with
  | zero =>
    ext a
    rw [marginal]
    simp [joint,given,act,ProbDist.uniformBits,ProbDist.pi]
    rfl
  | succ n ih =>
    ext a
    rw [marginal,← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool,Function.iterate_succ_apply',← ih,reuseCell,output,
      marginal,marginal]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,cons,Finset.sum_div]

theorem retained (ν : ProbDist Cell) (n : ℕ) :
    mutualInfo (joint ν n) = ∑ i ∈ Finset.range n, gainAt ν i := by
  have h (w : Bits n) (a : Cell) : (joint ν n).prob (w,a) =
      (fstDist (joint ν n)).prob w * (given ν n w).prob a := by
    rw [inputs]; rfl
  have e (w : Bits n) : shannonEntropy (given ν n w) = shannonEntropy ν :=
    Equiv.sum_comp (act n w).symm (fun a => Real.negMulLog (ν.prob a))
  rw [mutualInfo,final_cell,condEntropy_eq_sum_of_cond _ _ h,finite_balance]
  simp only [e,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

#print axioms inputs
#print axioms marginal
#print axioms cons
#print axioms final_cell
#print axioms retained

/-- Take a single snapshot after the last input. Each occupied tape
cell is read after an arbitrary additional number of copier steps. -/
def archive (ν : ProbDist Cell) (n i delay : ℕ) :=
  pushDist (fun z : Bits n × Cell =>
    (z.1, ((Fanout.forward (none : Cell))^[i + 1 + delay]
      (Fanout.ready none z.2)).2 i)) (joint ν n)

theorem archive_eq (ν : ProbDist Cell) (n i delay : ℕ) :
    archive ν n i delay = joint ν n := by
  have e (a : Cell) :
      ((Fanout.forward none)^[i+1+delay] (Fanout.ready none a)).2 i = a :=
    Fanout.copy_survives _ _ _ _ (by omega)
  simp only [archive,e,Prod.mk.eta,pushDist_id']

theorem durable (ν : ProbDist Cell) (n i delay : ℕ) :
    mutualInfo (archive ν n i delay) = ∑ j ∈ Finset.range n, gainAt ν j := by
  rw [archive_eq,retained]

theorem capacity (ν : ProbDist Cell) (n : ℕ) :
    mutualInfo (joint ν n) ≤ leftOver ν := by
  rw [retained,finite_balance,leftOver]
  exact sub_le_sub (by simpa [Cell] using shannonEntropy_le_log_card (reuseCell^[n] ν)) le_rfl

theorem limit (ν : ProbDist Cell) :
    Tendsto (fun n => mutualInfo (joint ν n)) atTop (𝓝 (leftOver ν)) := by
  simp only [retained]
  exact (exhausted ν).tendsto_sum_nat

#print axioms archive_eq
#print axioms durable
#print axioms capacity
#print axioms limit

/-- Two identical consecutive controls undo each other. -/
theorem cancel (n : ℕ) (w : Bits n) (b : Bool) :
    act (n+2) (Fin.cons b (Fin.cons b w)) = act n w := by
  ext a
  simp [act,gate]

theorem collision (n : ℕ) (w : Bits n) :
    ∃ x y : Bits (n+2), x ≠ y ∧ ∀ a, act (n+2) x a = act (n+2) y a := by
  refine ⟨Fin.cons true (Fin.cons true w),Fin.cons false (Fin.cons false w),?_,?_⟩
  · intro h
    have e := congrFun h 0
    simp at e
  · intro a
    rw [cancel,cancel]

/-- These two minima refer to classical reset with and without access
to the full word. This does not assume a finite bath achieves either. -/
def saving (B : ThermalBath) (ν : ProbDist Cell) (n i delay : ℕ) :=
  let J := archive ν n i delay
  ((tightProcess B (sndDist J) (ProbDist.pointMass none)).heat -
    (tightProcess B J ((fstDist J).prod (ProbDist.pointMass none))).heat) / B.kT

theorem priced (B : ThermalBath) (ν : ProbDist Cell) (n i delay : ℕ) :
    saving B ν n i delay = ∑ j ∈ Finset.range n, gainAt ν j := by
  rw [← durable ν n i delay]
  unfold saving
  dsimp only
  rw [div_eq_iff B.kT_pos.ne']
  simp only [tightProcess,shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_eq_add_condEntropy (archive ν n i delay),mutualInfo]
  ring

theorem archived_ratio (temp : ℕ → ℝ) (nn : ∀ i, 0 ≤ temp i)
    (small : Tendsto temp atTop (𝓝 0)) (large : ¬ Summable (fun i => (temp i)^2)) :
    ∃ depth : ℕ → ℕ, (∀ i, 0 < depth i) ∧ ∀ (slot delay : ℕ → ℕ),
      Tendsto (fun n => (∑ i ∈ Finset.range n,
        mutualInfo (archive (supply (temp i)) (depth i) (slot i) (delay i))) /
        (∑ i ∈ Finset.range n, Current.source gapEnergy temp i)) atTop (𝓝 1) := by
  obtain ⟨d,h,e⟩ := finite_ratio temp nn small large
  refine ⟨d,h,fun slot delay => ?_⟩
  simp only [durable]
  exact e

#print axioms cancel
#print axioms collision
#print axioms priced
#print axioms archived_ratio

end Pointer.Mixed.History


namespace Pointer.Echo

open Control
open scoped Kronecker

def mark (ρ : Op Pair) := unitaryConj V (inputCell ρ)

theorem undo (ρ : Op Pair) : unitaryConj V (mark ρ) = inputCell ρ := by
  ext i j
  rw [action,mark,action,twice,twice]

theorem supported (ρ : Op Pair) (i j : Joint) :
    mark ρ i j = if i.2 = some i.1.1 ∧ j.2 = some j.1.1 then ρ i.1 j.1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  simp [mark,inputCell,entry]

variable {A : Type} [Fintype A] [DecidableEq A] (o : A) (tag : Cell → A)

/-- A second register interacts only with the pointer. The labels need
not distinguish the two outcomes. -/
def toggle (x : Joint × A) : Joint × A :=
  (x.1,Equiv.swap o (tag x.1.2) x.2)

omit [Fintype A] in
theorem toggle_twice : Function.Involutive (toggle o tag) := by
  intro x
  simp [toggle]

def W : Op (Joint × A) :=
  Matrix.of fun i j => if toggle o tag i = j then 1 else 0

def copy (X : Op (Joint × A)) := unitaryConj (W o tag) X

theorem action_copy (X : Op (Joint × A)) (i j : Joint × A) :
    copy o tag X i j = X (toggle o tag i) (toggle o tag j) := by
  simp [copy,unitaryConj,W,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

omit [Fintype A] in
theorem adjoint : (W o tag)ᴴ = W o tag := by
  ext i j
  have e : toggle o tag j = i ↔ toggle o tag i = j := by
    constructor <;> intro H <;> rw [← H,toggle_twice o tag]
  simp [W,Matrix.conjTranspose_apply,e]

theorem copy_unit : W o tag * (W o tag)ᴴ = 1 ∧ (W o tag)ᴴ * W o tag = 1 := by
  have h : W o tag * (W o tag)ᴴ = 1 := by
    ext i j
    simpa [copy,unitaryConj,Matrix.one_apply,(toggle_twice o tag).injective.eq_iff]
      using action_copy o tag 1 i j
  have adj := adjoint o tag
  exact ⟨h,by rw [adj] at h ⊢; exact h⟩

theorem recover_all (ρ : Op Pair) :
    unitaryConj V (trMem (copy o tag (copy o tag (mark ρ ⊗ₖ basisStateMat o)))) =
      inputCell ρ := by
  have twiceCopy (X : Op (Joint × A)) : copy o tag (copy o tag X) = X := by
    ext i j
    rw [action_copy,action_copy,toggle_twice o tag,toggle_twice o tag]
  have drop : trMem (mark ρ ⊗ₖ basisStateMat o) = mark ρ := by
    ext i j
    simp [trMem,Matrix.kroneckerMap_apply,basisStateMat,Matrix.single_apply,mul_ite]
  rw [twiceCopy,drop,undo]

def visible (ρ : Op Pair) := trMem (copy o tag (mark ρ ⊗ₖ basisStateMat o))

theorem visible_entry (ρ : Op Pair) (i j : Joint) :
    visible o tag ρ i j =
      if tag i.2 = tag j.2 then mark ρ i j else 0 := by
  have e (x a : A) : o = Equiv.swap o x a ↔ a = x := by
    constructor
    · intro h
      have u := congrArg (Equiv.swap o x) h
      simpa [eq_comm] using u
    · rintro rfl; simp
  simp [visible,trMem,action_copy,toggle,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,e,mul_ite,ite_and]

theorem visible_eq (ρ : Op Pair) :
    visible o tag ρ = mark (pinch (fun i : Pair => tag (some i.1)) ρ) := by
  ext i j
  rw [visible_entry,supported,supported,pinch_apply]
  by_cases a : i.2 = some i.1.1 <;> by_cases b : j.2 = some j.1.1 <;> simp [a,b]

#print axioms undo
#print axioms supported
#print axioms toggle_twice
#print axioms action_copy
#print axioms copy_unit
#print axioms recover_all
#print axioms visible_entry
#print axioms visible_eq

theorem distinguish (h : tag (some false) ≠ tag (some true)) (ρ : Op Pair) :
    visible o tag ρ = mark (average phase 2 ρ) := by
  have inj : Function.Injective (fun b : Bool => tag (some b)) := by
    intro b c
    cases b <;> cases c <;> simp [h,Ne.symm h]
  rw [visible_eq,dephase]
  congr 1
  ext i j
  simp only [pinch_apply,inj.eq_iff]

theorem ignore (h : tag (some false) = tag (some true)) (ρ : Op Pair) :
    visible o tag ρ = mark ρ := by
  rw [visible_eq]
  congr 1
  ext i j
  have e : tag (some i.1) = tag (some j.1) := by
    cases i.1 <;> cases j.1 <;> simp [h]
  simp [pinch_apply,e]

theorem reset_only (h : tag (some false) ≠ tag (some true)) (ρ : Op Pair) :
    unitaryConj V (visible o tag ρ) = inputCell (average phase 2 ρ) := by
  rw [distinguish o tag h,undo]

theorem same_seeds :
    average phase 2 (seed false).mat = average phase 2 (seed true).mat := by
  rw [dephase,dephase]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pinch_apply,conjugate]
  by_cases e : i = k
  · subst k
    simp only [↓reduceIte,seed_entry,U,Three.quarter]
    cases i <;> cases j <;> cases l <;>
      norm_num [flipOp,Matrix.one_apply,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring
  · simp [e]

theorem no_local_decoder (h : tag (some false) ≠ tag (some true)) :
    ¬ ∃ decode : Op Joint → ℝ, ∀ b : Bool,
      decode (visible o tag (seed b).mat) = directed (seed b).mat := by
  rintro ⟨decode,ok⟩
  have f := ok false
  have t := ok true
  rw [distinguish o tag h,same_seeds,signal] at f
  rw [distinguish o tag h,signal] at t
  norm_num at f t
  linarith

theorem local_recovery_iff :
    (∃ recover : Op Joint → Op Pair, ∀ ρ : DensityMatrix Pair,
      recover (visible o tag ρ.mat) = ρ.mat) ↔ tag (some false) = tag (some true) := by
  constructor
  · rintro ⟨recover,r⟩
    by_contra h
    exact no_local_decoder o tag h ⟨fun X => directed (recover X),fun b =>
      congrArg directed (r (seed b))⟩
  · intro h
    refine ⟨fun X => trMem (unitaryConj V X),fun ρ => ?_⟩
    dsimp only
    rw [ignore o tag h,undo]
    ext i j
    simp [trMem,inputCell,Matrix.kroneckerMap_apply,basisStateMat]

#print axioms distinguish
#print axioms ignore
#print axioms reset_only
#print axioms same_seeds
#print axioms no_local_decoder
#print axioms local_recovery_iff

/-- The extra coupling coherently writes a finite sample of the tape
profile. The tape positions in S are precisely the sampled cells traced out. -/
def sample (S : Finset ℕ) (n : ℕ) (a : Cell) : S → Cell :=
  fun i => ((Fanout.forward none)^[n] (Fanout.ready none a)).2 i.val

theorem sample_eq (S : Finset ℕ) (n : ℕ) (a : Cell) (i : S) :
    sample S n a i = if i.val < n then a else none := by
  simp [sample,Fanout.profile]

theorem outside (S : Finset ℕ) (n : ℕ) :
    sample S n (some false) = sample S n (some true) ↔ ∀ i ∈ S, n ≤ i := by
  constructor
  · intro h i hi
    have e := congrFun h (⟨i,hi⟩ : S)
    by_contra! lt
    simp [sample_eq,lt] at e
  · intro h
    funext i
    simp [sample_eq,not_lt.mpr (h i.val i.property)]

theorem tape_criterion (S : Finset ℕ) (n : ℕ) :
    (∃ recover : Op Joint → Op Pair, ∀ ρ : DensityMatrix Pair,
      recover (visible (fun _ => none) (sample S n) ρ.mat) = ρ.mat) ↔
      ∀ i ∈ S, n ≤ i := by
  rw [local_recovery_iff,outside]

theorem locked (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) {n : ℕ} (reached : i < n)
    (delay : ℕ) :
    ¬ ∃ decode : Op Joint → ℝ, ∀ b : Bool,
      decode (visible (fun _ => none) (sample S (n+delay)) (seed b).mat) =
        directed (seed b).mat := by
  apply no_local_decoder
  intro e
  have t := (outside S (n+delay)).mp e i hi
  omega

theorem entropy (h : tag (some false) ≠ tag (some true)) (b : Bool) :
    let localState := trMem (unitaryConj V (visible o tag (seed b).mat))
    ∃ σ : DensityMatrix Pair, σ.mat = localState ∧
      vonNeumannEntropy (seed b) < vonNeumannEntropy σ := by
  refine ⟨pinchDensity Prod.fst (seed b),?_,entropy_price b⟩
  rw [reset_only o tag h,dephase,pinchDensity_mat]
  ext i j
  simp [trMem,inputCell,Matrix.kroneckerMap_apply,basisStateMat]

#print axioms sample_eq
#print axioms outside
#print axioms tape_criterion
#print axioms locked
#print axioms entropy

omit [Fintype A] in
theorem coupling : (1 - W o tag).IsHermitian :=
  Matrix.isHermitian_one.sub (adjoint o tag)

theorem oscillator :
    unitaryExp (coupling o tag) (Real.pi/2) = W o tag := by
  have sq := (copy_unit o tag).1
  rw [adjoint] at sq
  have form : 1 - W o tag =
      ((1:ℝ) : ℂ) • (1 : Op (Joint × A)) + ((-1:ℝ) : ℂ) • W o tag := by
    simp [sub_eq_add_neg]
  have p : phaseAt 2 (Real.pi/2) = -1 := by
    rw [phaseAt,show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  rw [involution_flow sq (coupling o tag) form,show (1:ℝ) - -1 = 2 by norm_num,p,
      show (1:ℝ) + -1 = 0 by norm_num,show phaseAt 0 (Real.pi/2) = 1 by simp [phaseAt]]
  norm_num

#print axioms adjoint
#print axioms coupling
#print axioms oscillator

end Pointer.Echo


namespace Pointer.Chain

open Control
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Sites (X : Type) := (X × Cell) × Cell

/-- All older sites are spectators. Only the last two cells interact. -/
def link (x : Sites X) : Sites X :=
  (x.1,Equiv.swap none x.1.2 x.2)

omit [Fintype X] [DecidableEq X] in
theorem twice : Function.Involutive (link (X := X)) := by
  intro x
  simp [link]

def gate (X : Type) [DecidableEq X] : Op (Sites X) :=
  Matrix.of fun i j => if link i = j then 1 else 0

omit [Fintype X] in
theorem adj : (gate X)ᴴ = gate X := by
  ext i j
  have e : link j = i ↔ link i = j := by
    constructor <;> intro H <;> rw [← H,twice]
  simp [gate,Matrix.conjTranspose_apply,e]

theorem square : gate X * gate X = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (link i)]
  · simp [gate,twice i,Matrix.one_apply]
  · intro j _ ne
    simp [gate,Ne.symm ne]
  · simp

omit [Fintype X] in
theorem coupling : (1 - gate X).IsHermitian :=
  Matrix.isHermitian_one.sub adj

theorem oscillator :
    unitaryExp (coupling (X := X)) (Real.pi/2) = gate X := by
  have form : 1 - gate X =
      ((1:ℝ) : ℂ) • (1 : Op (Sites X)) + ((-1:ℝ) : ℂ) • gate X := by
    simp [sub_eq_add_neg]
  have p : phaseAt 2 (Real.pi/2) = -1 := by
    rw [phaseAt,show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  rw [involution_flow square coupling form,show (1:ℝ) - -1 = 2 by norm_num,p,
      show (1:ℝ) + -1 = 0 by norm_num,show phaseAt 0 (Real.pi/2) = 1 by simp [phaseAt]]
  norm_num

def extend (R : Op (X × Cell)) :=
  unitaryConj (gate X) (R ⊗ₖ basisStateMat (none : Cell))

def reverseLink (R : Op (Sites X)) := trMem (unitaryConj (gate X) R)

theorem unwind (R : Op (X × Cell)) : reverseLink (extend R) = R := by
  have u : (gate X)ᴴ * gate X = 1 := by rw [adj,square]
  have e := (unitaryConj_invertible (by rw [adj,square] : gate X * (gate X)ᴴ = 1) u
    (R ⊗ₖ basisStateMat (none : Cell))).1
  rw [adj] at e
  rw [reverseLink,extend,e]
  ext i j
  simp [trMem,Matrix.kroneckerMap_apply,basisStateMat]

theorem entry (R : Op (X × Cell)) (i j : X × Cell) (a b : Cell) :
    extend R (i,a) (j,b) = if a = i.2 ∧ b = j.2 then R i j else 0 := by
  have e (x c : Cell) : none = Equiv.swap none x c ↔ c = x := by
    constructor
    · intro h
      have u := congrArg (Equiv.swap none x) h
      simpa [eq_comm] using u
    · rintro rfl; simp
  have action (M : Op (Sites X)) (x y : Sites X) :
      unitaryConj (gate X) M x y = M (link x) (link y) := by
    simp [unitaryConj,gate,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]
  simp [extend,action,link,Matrix.kroneckerMap_apply,basisStateMat,Matrix.single_apply,e,mul_ite]

theorem lost (R : Op (X × Cell)) : trMem (extend R) = pinch Prod.snd R := by
  ext i j
  simp [trMem,entry,pinch_apply,ite_and]

theorem propagate (R : Op (X × Cell)) :
    pinch Prod.snd (extend R) = extend (pinch Prod.snd R) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [pinch_apply,entry,entry,pinch_apply]
  by_cases ha : a = i.2 <;> by_cases hb : b = j.2 <;> simp [ha,hb]

#print axioms twice
#print axioms adj
#print axioms square
#print axioms coupling
#print axioms oscillator
#print axioms unwind
#print axioms entry
#print axioms lost
#print axioms propagate

structure Segment where
  base : Type
  [finite : Fintype base]
  [dec : DecidableEq base]
  encode : Op Pair → Op (base × Cell)
  rewind : Op (base × Cell) → Op Pair
  inverse : ∀ ρ, rewind (encode ρ) = ρ
  cut : ∀ ρ, pinch Prod.snd (encode ρ) = encode (average phase 2 ρ)

attribute [local instance] Segment.finite Segment.dec

def start : Segment where
  base := Pair
  encode := Echo.mark
  rewind M := trMem (unitaryConj V M)
  inverse ρ := by
    rw [Echo.undo]
    ext i j
    simp [trMem,inputCell,Matrix.kroneckerMap_apply,basisStateMat]
  cut ρ := by
    ext i j
    rw [pinch_apply,Echo.supported,Echo.supported,dephase,pinch_apply]
    by_cases a : i.2 = some i.1.1 <;> by_cases b : j.2 = some j.1.1 <;> simp [a,b]

def addCell (C : Segment) : Segment where
  base := C.base × Cell
  encode ρ := extend (C.encode ρ)
  rewind M := C.rewind (reverseLink M)
  inverse ρ := by rw [unwind,C.inverse]
  cut ρ := by rw [propagate,C.cut]

def line : ℕ → Segment
  | 0 => start
  | n+1 => addCell (line n)

abbrev State (n : ℕ) := Op ((line n).base × Cell)

theorem one_beyond (n : ℕ) (ρ : Op Pair) :
    trMem (extend ((line n).encode ρ)) = (line n).encode (average phase 2 ρ) := by
  rw [lost,(line n).cut]

def restrict (n : ℕ) : (m : ℕ) → State (n+m) → State n
  | 0, R => R
  | m+1, R => restrict n m (trMem (show Op (Sites (line (n+m)).base) from R))

theorem stable (ρ : Op Pair) :
    average phase 2 (average phase 2 ρ) = average phase 2 ρ := by
  simp only [dephase]
  ext i j
  by_cases h : i.1 = j.1 <;> simp [pinch_apply,h]

#print axioms stable

theorem prefix_state (n m : ℕ) (ρ : Op Pair) :
    restrict n (m+1) ((line (n+(m+1))).encode ρ) =
      (line n).encode (average phase 2 ρ) := by
  induction m generalizing ρ with
  | zero => exact one_beyond n ρ
  | succ m ih =>
    change restrict n (m+1) (trMem (extend ((line (n+(m+1))).encode ρ))) = _
    rw [one_beyond,ih,stable]

#print axioms one_beyond
#print axioms prefix_state

def view (n m : ℕ) (ρ : Op Pair) : State n :=
  restrict n m ((line (n+m)).encode ρ)

theorem echo (n m : ℕ) (ρ : Op Pair) :
    (line n).rewind (view n m ρ) = if m = 0 then ρ else average phase 2 ρ := by
  cases m with
  | zero => exact (line n).inverse ρ
  | succ m =>
    rw [view,prefix_state,(line n).inverse]
    simp

theorem decodable (n m : ℕ) :
    (∃ read : State n → ℝ, ∀ b : Bool, read (view n m (seed b).mat) =
      directed (seed b).mat) ↔ m = 0 := by
  cases m with
  | zero =>
    exact iff_of_true ⟨fun X => directed ((line n).rewind X),fun b =>
      congrArg directed ((line n).inverse (seed b).mat)⟩ rfl
  | succ m =>
    constructor
    · rintro ⟨read,h⟩
      have u := h false
      have v := h true
      rw [view,prefix_state,Echo.same_seeds,signal] at u
      rw [view,prefix_state,signal] at v
      norm_num at u v
      linarith
    · intro h; contradiction

#print axioms echo
#print axioms decodable

/-- The state on every fixed finite segment once the front has passed.
This collection omits measurements made at the moving front. -/
def settled (ρ : Op Pair) (n : ℕ) : State n := view n 1 ρ

theorem stationary (ρ : Op Pair) (n m : ℕ) :
    view n (m+1) ρ = settled ρ n := by
  rw [settled,view,view,prefix_state,prefix_state n 0]

theorem consistent (ρ : Op Pair) (n : ℕ) :
    trMem (show Op (Sites (line n).base) from settled ρ (n+1)) = settled ρ n := by
  have e (k : ℕ) : settled ρ k = (line k).encode (average phase 2 ρ) :=
    prefix_state k 0 ρ
  rw [e,e]
  exact (one_beyond n (average phase 2 ρ)).trans (congrArg (line n).encode (stable ρ))

theorem same_record (ρ σ : Op Pair) :
    settled ρ = settled σ ↔ average phase 2 ρ = average phase 2 σ := by
  constructor
  · intro h
    have e := congrArg (line 0).rewind (congrFun h 0)
    simpa only [settled,echo,one_ne_zero,↓reduceIte] using e
  · intro h
    funext n
    exact (prefix_state n 0 ρ).trans
      ((congrArg (line n).encode h).trans (prefix_state n 0 σ).symm)

theorem no_decoder :
    ¬ ∃ decode : ((n : ℕ) → State n) → ℝ,
      ∀ b : Bool, decode (settled (seed b).mat) = directed (seed b).mat := by
  rintro ⟨decode,h⟩
  have eq := (same_record _ _).mpr Echo.same_seeds
  have l := h false
  have r := h true
  rw [eq,signal] at l
  rw [signal] at r
  norm_num at l r
  linarith

#print axioms stationary
#print axioms consistent
#print axioms same_record
#print axioms no_decoder

end Pointer.Chain


namespace Pointer.Wave

abbrev Row := ℤ → Cell
abbrev State := Row × Row

/-- A single occupied neighbor supplies the address. Equal occupancy
on both sides leaves the old cell unchanged. -/
def address (l r : Cell) : Cell :=
  match l,r with
  | none,x => x
  | x,none => x
  | _,_ => none

def update (now old : Row) : Row :=
  fun i => Equiv.swap none (address (now (i-1)) (now (i+1))) (old i)

theorem cancel (now old : Row) : update now (update now old) = old := by
  funext i
  simp [update]

def step : Equiv.Perm State where
  toFun s := (s.2,update s.2 s.1)
  invFun s := (update s.1 s.2,s.1)
  left_inv s := by simp [cancel]
  right_inv s := by simp [cancel]

theorem reversal (s : State) : (step s).swap = step.symm s.swap := rfl

theorem reflected (s : State) (n : ℕ) :
    (step^[n] s).swap = step.symm^[n] s.swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',reversal,ih,Function.iterate_succ_apply']

def block (a : Cell) (n : ℕ) : Row :=
  fun i => if -(n : ℤ) ≤ i ∧ i ≤ n then a else none

def ready (a : Cell) : State := (block a 0,block a 0)

theorem expand (a : Cell) (n : ℕ) :
    update (block a n) (block a (n-1)) = block a (n+1) := by
  funext i
  cases a with
  | none => simp [update,block,address]
  | some b =>
    simp only [update,block]
    split_ifs <;> first | omega | simp [address]

theorem forward (a : Cell) (n : ℕ) :
    step^[n] (ready a) = (block a (n-1),block a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    exact Prod.ext rfl (expand a n)

theorem backward (a : Cell) (n : ℕ) :
    step.symm^[n] (ready a) = (block a n,block a (n-1)) := by
  exact (reflected (ready a) n).symm.trans (congrArg Prod.swap (forward a n))

theorem no_preference (a : Cell) (m : State → ℝ)
    (inv : ∀ s, m s.swap = m s) (n : ℕ) :
    m (step^[n] (ready a)) = m (step.symm^[n] (ready a)) := by
  rw [← inv (step^[n] (ready a)),reflected]
  rfl

theorem local_pulse (now old : Row) (i : ℤ) :
    let a := address (now (i-1)) (now (i+1))
    unitaryExp (Chain.coupling (X := Unit)) (Real.pi/2)
      (((),a),old i) (((),a),update now old i) = 1 := by
  intro a
  rw [Chain.oscillator]
  simp [Chain.gate,Chain.link,update,a]

#print axioms cancel
#print axioms reversal
#print axioms reflected
#print axioms expand
#print axioms forward
#print axioms backward
#print axioms no_preference
#print axioms local_pulse

/-- Record in both time slices at all sites beyond the observation radius.
Swapping slices is a bijection on this exterior, so distinguishability
is independent of the direction of iteration. -/
def outside (d : ℕ) (s : State) :=
  fun i : {i : ℤ // (d : ℤ) < |i|} => (s.1 i,s.2 i)

def evolve (rev : Bool) (n : ℕ) (a : Cell) :=
  if rev then step.symm^[n] (ready a) else step^[n] (ready a)

def boundary (d : ℕ) (s : State) : Cell × Cell :=
  (s.1 (d+1),s.2 (d+1))

theorem boundary_eq (rev : Bool) (n d : ℕ) :
    boundary d (evolve rev n (some false)) = boundary d (evolve rev n (some true)) ↔ n ≤ d := by
  cases rev <;> simp only [evolve,Bool.false_eq_true,↓reduceIte,forward,backward,boundary,block]
  all_goals
    by_cases h : n ≤ d
    · simp only [show ¬(-((n:ℤ)) ≤ d+1 ∧ (d:ℤ)+1 ≤ n) by omega,
        show ¬(-((↑(n-1):ℤ)) ≤ d+1 ∧ (d:ℤ)+1 ≤ ↑(n-1)) by omega,h,↓reduceIte]
    · simp [show -((n:ℤ)) ≤ d+1 ∧ (d:ℤ)+1 ≤ n by omega,h]

theorem outside_eq (rev : Bool) (n d : ℕ) :
    outside d (evolve rev n (some false)) = outside d (evolve rev n (some true)) ↔ n ≤ d := by
  constructor
  · intro eq
    apply (boundary_eq rev n d).mp
    exact congrFun eq ⟨(d:ℤ)+1,by rw [abs_of_nonneg (by omega)]; omega⟩
  · intro h
    funext i
    have hi := lt_abs.mp i.property
    have hn : ¬ (-(n:ℤ) ≤ i.val ∧ i.val ≤ n) := by omega
    have hp : ¬ (-(↑(n-1):ℤ) ≤ i.val ∧ i.val ≤ ↑(n-1)) := by omega
    cases rev <;> simp [outside,evolve,forward,backward,block,hn,hp]

/-- The basis label at the first exterior site is sufficient for the
coherent record construction. -/
def tag (rev : Bool) (n d : ℕ) (a : Cell) := boundary d (evolve rev n a)

theorem echo_iff (rev : Bool) (n d : ℕ) :
    (∃ recover : Control.Op Joint → Control.Op Pair, ∀ ρ : DensityMatrix Pair,
      recover (Echo.visible (none,none) (tag rev n d) ρ.mat) = ρ.mat) ↔ n ≤ d := by
  rw [Echo.local_recovery_iff]
  exact boundary_eq rev n d

theorem locked (rev : Bool) {n d : ℕ} (escaped : d < n) (ρ : Control.Op Pair) :
    unitaryConj V (Echo.visible (none,none) (tag rev n d) ρ) =
      inputCell (average phase 2 ρ) := by
  exact Echo.reset_only _ _ (mt (boundary_eq rev n d).mp (not_le.mpr escaped)) ρ

theorem entropy (rev : Bool) {n d : ℕ} (escaped : d < n) (b : Bool) :
    let localState := trMem (unitaryConj V
      (Echo.visible (none,none) (tag rev n d) (seed b).mat))
    ∃ σ : DensityMatrix Pair, σ.mat = localState ∧
      vonNeumannEntropy (seed b) < vonNeumannEntropy σ :=
  Echo.entropy _ _ (mt (boundary_eq rev n d).mp (not_le.mpr escaped)) b

#print axioms boundary_eq
#print axioms outside_eq
#print axioms echo_iff
#print axioms locked
#print axioms entropy

def agree (d : ℕ) (s t : State) :=
  ∀ i : ℤ, -(d:ℤ) ≤ i → i ≤ d → s.1 i = t.1 i ∧ s.2 i = t.2 i

def move (rev : Bool) : State → State := if rev then step.symm else step

theorem locality (rev : Bool) {s t : State} {d : ℕ} (h : agree (d+1) s t) :
    agree d (move rev s) (move rev t) := by
  intro i lo hi
  have l := h (i-1) (by omega) (by omega)
  have r := h (i+1) (by omega) (by omega)
  have c := h i (by omega) (by omega)
  cases rev <;> simp [move,step,update,l,r,c]

theorem cone (rev : Bool) (n d : ℕ) (s t : State) (h : agree (d+n) s t) :
    agree d ((move rev)^[n] s) ((move rev)^[n] t) := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact locality rev (ih (d+1) (by rw [show d+1+n = d+n.succ by omega]; exact h))

/-- The state outside this finite preparation region can be arbitrary. -/
theorem finite_preparation (rev : Bool) (n d : ℕ) (s : Cell → State)
    (prepared : ∀ a, agree (d+1+n) (s a) (ready a)) :
    (∃ recover : Control.Op Joint → Control.Op Pair, ∀ ρ : DensityMatrix Pair,
      recover (Echo.visible (none,none)
        (fun a => boundary d ((move rev)^[n] (s a))) ρ.mat) = ρ.mat) ↔ n ≤ d := by
  have e : (fun a => boundary d ((move rev)^[n] (s a))) = tag rev n d := by
    funext a
    have eq := cone rev n (d+1) _ _ (prepared a) ((d:ℤ)+1) (by omega) (by omega)
    have m : (move rev)^[n] (ready a) = evolve rev n a := by cases rev <;> rfl
    rw [m] at eq
    exact Prod.ext eq.1 eq.2
  rw [e,echo_iff]

#print axioms locality
#print axioms cone
#print axioms finite_preparation

end Pointer.Wave


namespace Pointer.Wave.Box

open Control

abbrev Site (d : ℕ) := ↥(Finset.Icc (-(d:ℤ)) (d:ℤ))
abbrev Strip (d : ℕ) := Site d → Cell
abbrev Board (d : ℕ) := Strip d × Strip d

variable {d : ℕ}

def clip (d : ℕ) (s : Row) : Strip d := fun i => s i
def pad (s : Strip d) : Row :=
  fun i => if h : i ∈ Finset.Icc (-(d:ℤ)) (d:ℤ) then s ⟨i,h⟩ else none

def tick (now old : Strip d) : Strip d := clip d (update (pad now) (pad old))

theorem toggle (now old : Strip d) : tick now (tick now old) = old := by
  funext i
  simp [tick,clip,update,pad,i.property]

def advance (d : ℕ) : Equiv.Perm (Board d) where
  toFun s := (s.2,tick s.2 s.1)
  invFun s := (tick s.1 s.2,s.1)
  left_inv s := by simp [toggle]
  right_inv s := by simp [toggle]

def initial (d : ℕ) (a : Cell) : Board d := (clip d (block a 0),clip d (block a 0))

theorem pad_clip (a : Cell) {n : ℕ} (h : n ≤ d) :
    pad (clip d (block a n)) = block a n := by
  funext i
  unfold pad
  split
  · rfl
  · next e =>
    rw [Finset.mem_Icc] at e
    simp only [block]
    split <;> first | rfl | omega

theorem growth (a : Cell) {n : ℕ} (h : n ≤ d + 1) :
    (advance d)^[n] (initial d a) =
      (clip d (block a (n-1)),clip d (block a n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    refine Prod.ext rfl ?_
    change tick (clip d (block a n)) (clip d (block a (n-1))) = _
    rw [tick,pad_clip a (show n ≤ d by omega),pad_clip a (show n-1 ≤ d by omega),expand]

theorem mirror (s : Board d) (n : ℕ) :
    ((advance d)^[n] s).swap = (advance d).symm^[n] s.swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    rfl

theorem filled (a : Cell) (d : ℕ) :
    (advance d)^[d+1] (initial d a) = (fun _ => a,fun _ => a) := by
  rw [growth a le_rfl]
  apply Prod.ext <;> funext i
  all_goals
    have e := Finset.mem_Icc.mp i.property
    simp only [clip,block]
    split <;> first | rfl | omega

theorem recurrence (a : Cell) (d : ℕ) :
    (advance d)^[2*(d+1)] (initial d a) = initial d a := by
  have e : (advance d).symm^[d+1] (initial d a) = (advance d)^[d+1] (initial d a) := by
    have m := mirror (initial d a) (d+1)
    rw [filled] at m
    rw [filled]
    exact m.symm
  rw [two_mul,Function.iterate_add_apply,← e]
  exact (Function.LeftInverse.iterate (advance d).apply_symm_apply (d+1)) _

#print axioms toggle
#print axioms pad_clip
#print axioms growth
#print axioms mirror
#print axioms filled
#print axioms recurrence

/-- The basis permutation acts trivially on the probe. -/
abbrev Whole (d : ℕ) := Pair × Board d

def perm (d : ℕ) : Equiv.Perm (Whole d) :=
  Equiv.prodCongr (Equiv.refl _) (advance d)

def pulse (d : ℕ) : Op (Whole d) :=
  Matrix.of fun i j => if (perm d).symm i = j then 1 else 0

theorem transport (M : Op (Whole d)) (i j : Whole d) :
    unitaryConj (pulse d) M i j = M ((perm d).symm i) ((perm d).symm j) := by
  simp [unitaryConj,pulse,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

theorem reversible (d : ℕ) :
    pulse d * (pulse d)ᴴ = 1 ∧ (pulse d)ᴴ * pulse d = 1 := by
  have e : pulse d * (pulse d)ᴴ = 1 := by
    ext i j
    simpa [unitaryConj,Matrix.one_apply,(perm d).symm.injective.eq_iff] using
      transport (1 : Op (Whole d)) i j
  exact ⟨e,mul_eq_one_comm.mp e⟩

def pack (f : Cell → Board d) (ρ : Op Pair) : Op (Whole d) :=
  Matrix.of fun i j =>
    if i.2 = f (some i.1.1) ∧ j.2 = f (some j.1.1) then ρ i.1 j.1 else 0

def label (d n : ℕ) (a : Cell) := (advance d)^[n] (initial d a)

def run (d n : ℕ) (ρ : Op Pair) :=
  (unitaryConj (pulse d))^[n] (pack (initial d) ρ)

theorem propagate (d n : ℕ) (ρ : Op Pair) :
    run d n ρ = pack (label d n) ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (unitaryConj (pulse d))^[n+1] _ = _
    rw [Function.iterate_succ_apply']
    unfold run at ih
    rw [ih]
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [transport]
    simp [pack,perm,label,Function.iterate_succ_apply',Equiv.symm_apply_eq]

theorem full_return (d : ℕ) (ρ : Op Pair) :
    run d (2*(d+1)) ρ = run d 0 ρ := by
  rw [propagate]
  have e : label d (2*(d+1)) = initial d := funext fun a => recurrence a d
  rw [e]
  rfl

def site (i : Site d) (s : Board d) := (s.1 i,s.2 i)

theorem reached (i : Site d) {n : ℕ} (hn : n ≤ d+1) :
    site i (label d n (some false)) = site i (label d n (some true)) ↔
      ¬ (-(n:ℤ) ≤ i.val ∧ i.val ≤ n) := by
  unfold label
  rw [growth _ hn,growth _ hn]
  simp only [site,clip,block]
  split_ifs <;> first | omega | simp_all

#print axioms transport
#print axioms reversible
#print axioms propagate
#print axioms full_return
#print axioms reached

abbrev Rest (i : Site d) := {j : Site d // j ≠ i} → Cell × Cell

def other (i : Site d) (s : Board d) : Rest i := fun j => site j.val s

def join (i : Site d) (x : Rest i) (a : Cell × Cell) : Board d :=
  (fun j => if h : j = i then a.1 else (x ⟨j,h⟩).1,
   fun j => if h : j = i then a.2 else (x ⟨j,h⟩).2)

theorem split_site (i : Site d) (x : Rest i) (a : Cell × Cell) (s : Board d) :
    join i x a = s ↔ x = other i s ∧ a = site i s := by
  constructor
  · rintro rfl
    constructor
    · funext j
      simp [other,site,join,j.property]
    · simp [site,join]
  · rintro ⟨rfl,rfl⟩
    apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [join,other,site,h]

/-- Partial trace over both time slices at a single site.
The probe and every other lattice site remain available. -/
def omitSite (i : Site d) (M : Op (Whole d)) : Op (Pair × Rest i) :=
  Matrix.of fun x y => ∑ a : Cell × Cell,
    M (x.1,join i x.2 a) (y.1,join i y.2 a)

def seen (i : Site d) (n : ℕ) (ρ : Op Pair) := omitSite i (run d n ρ)

def atBit (i : Site d) (n : ℕ) (b : Bool) := site i (label d n (some b))
def restAt (i : Site d) (n : ℕ) (b : Bool) := other i (label d n (some b))

theorem seen_entry (i : Site d) (n : ℕ) (ρ : Op Pair) (x y : Pair × Rest i) :
    seen i n ρ x y =
      if x.2 = restAt i n x.1.1 ∧ y.2 = restAt i n y.1.1 then
        pinch (fun p : Pair => atBit i n p.1) ρ x.1 y.1 else 0 := by
  rw [seen,propagate]
  simp only [omitSite,Matrix.of_apply,pack,split_site,restAt,atBit,pinch_apply]
  by_cases a : x.2 = other i (label d n (some x.1.1)) <;>
    by_cases b : y.2 = other i (label d n (some y.1.1)) <;> simp [a,b,ite_and]

theorem recovery (i : Site d) (n : ℕ) :
    (∃ read : Op (Pair × Rest i) → Op Pair, ∀ ρ : DensityMatrix Pair,
      read (seen i n ρ.mat) = ρ.mat) ↔ atBit i n false = atBit i n true := by
  constructor
  · rintro ⟨read,h⟩
    by_contra diff
    have inj : Function.Injective (atBit i n) := by
      intro b c
      cases b <;> cases c <;> simp [diff,Ne.symm diff]
    have e : seen i n (seed false).mat = seen i n (seed true).mat := by
      ext x y
      have z := congrFun (congrFun Echo.same_seeds x.1) y.1
      simp only [dephase,pinch_apply] at z
      simp only [seen_entry,pinch_apply,inj.eq_iff,z]
    have ne := congrArg read e
    rw [h,h] at ne
    have bad := congrArg directed ne
    rw [signal,signal] at bad
    norm_num at bad
  · intro eq
    refine ⟨fun M => Matrix.of fun x y =>
      M (x,restAt i n x.1) (y,restAt i n y.1),fun ρ => ?_⟩
    ext x y
    have e : atBit i n x.1 = atBit i n y.1 := by
      cases x.1 <;> cases y.1 <;> simp [eq]
    simp [seen_entry,pinch_apply,e]

#print axioms split_site
#print axioms seen_entry
#print axioms recovery

def embed (f : Cell → Board d) : Matrix (Whole d) Pair ℂ :=
  Matrix.of fun x i => if x = (i,f (some i.1)) then 1 else 0

theorem isometry (f : Cell → Board d) : (embed f)ᴴ * embed f = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (j,f (some j.1))]
  · by_cases e : i = j <;> simp [Matrix.conjTranspose_apply,embed,Matrix.one_apply,e,Ne.symm]
  · intro x _ h
    simp [embed,h]
  · simp

theorem packed (f : Cell → Board d) (ρ : Op Pair) :
    pack f ρ = embed f * ρ * (embed f)ᴴ := by
  have left (i : Pair) (a : Board d) (j : Pair) :
      (embed f * ρ) (i,a) j = if a = f (some i.1) then ρ i j else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [embed,ite_mul]
    · intro x _ h
      simp [embed,h.symm]
    · simp
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [left]
    simp [pack,Matrix.conjTranspose_apply,embed]
    split_ifs <;> simp_all
  · intro x _ h
    simp [Matrix.conjTranspose_apply,embed,h.symm]
  · simp

open scoped ComplexOrder in
theorem physical (d n : ℕ) (ρ : DensityMatrix Pair) :
    ∃ σ : DensityMatrix (Whole d), σ.mat = run d n ρ.mat := by
  rw [propagate,packed]
  refine ⟨⟨_,ρ.posSemidef.mul_mul_conjTranspose_same (embed (label d n)),?_⟩,rfl⟩
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,isometry,Matrix.one_mul,ρ.trace_eq_one]

theorem reflected_label (a : Cell) {n : ℕ} (h : n ≤ 2*(d+1)) :
    label d (2*(d+1)-n) a = (label d n a).swap := by
  rw [label,label,mirror]
  apply ((advance d).injective.iterate n)
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le h,recurrence]
  exact ((Function.LeftInverse.iterate (advance d).apply_symm_apply n) (initial d a)).symm

theorem periodic (d n : ℕ) (a : Cell) :
    label d (n + 2*(d+1)) a = label d n a := by
  rw [label,Function.iterate_add_apply,recurrence]
  rfl

theorem window (i : Site d) {n : ℕ} (h : n ≤ 2*(d+1)) :
    (∃ read : Op (Pair × Rest i) → Op Pair, ∀ ρ : DensityMatrix Pair,
      read (seen i n ρ.mat) = ρ.mat) ↔
      let r := min n (2*(d+1)-n)
      ¬ (-(r:ℤ) ≤ i.val ∧ i.val ≤ r) := by
  rw [recovery]
  dsimp only
  by_cases hn : n ≤ d+1
  · rw [min_eq_left (by omega : n ≤ 2*(d+1)-n)]
    exact reached i hn
  · rw [min_eq_right (by omega : 2*(d+1)-n ≤ n)]
    have e := reached i (show 2*(d+1)-n ≤ d+1 by omega)
    rw [reflected_label _ h,reflected_label _ h] at e
    simpa only [site,Prod.mk.injEq,and_comm,atBit,Prod.swap] using e

#print axioms isometry
#print axioms packed
#print axioms physical
#print axioms reflected_label
#print axioms periodic
#print axioms window

end Pointer.Wave.Box


namespace Pointer.Wave.Box

open Control
open scoped Kronecker

variable {d : ℕ}

abbrev LogBit := Cell × Cell

/-- Only the two rows at i control this reversible write. -/
def stamp (i : Site d) (x : Whole d × LogBit) : Whole d × LogBit :=
  (x.1,Equiv.swap (none,none) (site i x.1.2) x.2)

theorem twice_stamp (i : Site d) : Function.Involutive (stamp i) := by
  intro x
  simp [stamp]

def gate (i : Site d) : Op (Whole d × LogBit) :=
  Matrix.of fun x y => if stamp i x = y then 1 else 0

theorem gate_entry (i : Site d) (X : Op (Whole d × LogBit)) (x y : Whole d × LogBit) :
    unitaryConj (gate i) X x y = X (stamp i x) (stamp i y) := by
  simp [unitaryConj,gate,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

theorem gate_unitary (i : Site d) :
    gate i * (gate i)ᴴ = 1 ∧ (gate i)ᴴ * gate i = 1 := by
  have h : gate i * (gate i)ᴴ = 1 := by
    ext x y
    simpa [unitaryConj,Matrix.one_apply,(twice_stamp i).injective.eq_iff]
      using gate_entry i 1 x y
  have adj : (gate i)ᴴ = gate i := by
    ext x y
    have e : stamp i y = x ↔ stamp i x = y := by
      constructor <;> intro H <;> rw [← H,twice_stamp i]
    simp [gate,Matrix.conjTranspose_apply,e]
  exact ⟨h,by rw [adj] at h ⊢; exact h⟩

/-- The written register never interacts again. -/
def deposit (i : Site d) (M : Op (Whole d)) :=
  trMem (unitaryConj (gate i) (M ⊗ₖ basisStateMat (none,none)))

theorem deposit_entry (i : Site d) (M : Op (Whole d)) (x y : Whole d) :
    deposit i M x y = if site i x.2 = site i y.2 then M x y else 0 := by
  have e (x a : LogBit) : (none,none) = Equiv.swap (none,none) x a ↔ a = x := by
    constructor
    · intro h
      have u := congrArg (Equiv.swap (none,none) x) h
      simpa [eq_comm] using u
    · rintro rfl; simp
  simp [deposit,trMem,gate_entry,stamp,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,e,mul_ite,ite_and]

def hit (n : ℕ) : Option (Site d) → Bool
  | none => false
  | some i => decide (atBit i n false ≠ atBit i n true)

def contact : Option (Site d) → Op (Whole d) → Op (Whole d)
  | none => id
  | some i => deposit i

def reducePhase (b : Bool) (ρ : Op Pair) := if b then average phase 2 ρ else ρ

theorem deposit_run (n : ℕ) (s : Option (Site d)) (ρ : Op Pair) :
    contact s (run d n ρ) = run d n (reducePhase (hit n s) ρ) := by
  cases s with
  | none => rfl
  | some i =>
    rw [contact,propagate,propagate]
    ext x y
    rw [deposit_entry]
    simp only [pack,Matrix.of_apply]
    by_cases h : x.2 = label d n (some x.1.1) ∧ y.2 = label d n (some y.1.1)
    · rw [ite_eq_left h,ite_eq_left h,h.1,h.2]
      change (if atBit i n x.1.1 = atBit i n y.1.1 then _ else _) = _
      by_cases e : atBit i n false = atBit i n true
      · have a : atBit i n x.1.1 = atBit i n y.1.1 := by
          cases x.1.1 <;> cases y.1.1 <;> simp [e]
        simp [a,reducePhase,hit,e]
      · have inj : Function.Injective (atBit i n) := by
          intro b c
          cases b <;> cases c <;> simp [e,Ne.symm e]
        simp [inj.eq_iff,reducePhase,hit,dephase,pinch_apply]
    · simp [h]

#print axioms twice_stamp
#print axioms gate_entry
#print axioms gate_unitary
#print axioms deposit_entry
#print axioms deposit_run


/-- Each slot allows a fresh record before the same wave step. -/
def drive : List (Option (Site d)) → Op (Whole d) → Op (Whole d)
  | [], M => M
  | s :: ss, M => drive ss (unitaryConj (pulse d) (contact s M))

def registered (n : ℕ) : List (Option (Site d)) → Bool
  | [] => false
  | s :: ss => hit n s || registered (n+1) ss

theorem absorbed (a b : Bool) (ρ : Op Pair) :
    reducePhase b (reducePhase a ρ) = reducePhase (a || b) ρ := by
  ext i j
  cases a <;> cases b <;> simp [reducePhase,dephase,pinch_apply]
  exact fun h e => (h e).elim

theorem driven (ss : List (Option (Site d))) (n : ℕ) (ρ : Op Pair) :
    drive ss (run d n ρ) =
      run d (n + ss.length) (reducePhase (registered n ss) ρ) := by
  induction ss generalizing n ρ with
  | nil => rfl
  | cons s ss ih =>
    have step (M : Op Pair) : unitaryConj (pulse d) (run d n M) = run d (n+1) M := by
      rw [run,run,Function.iterate_succ_apply']
    rw [drive,deposit_run,step,ih,absorbed,registered,List.length_cons,
      show n + 1 + ss.length = n + (ss.length + 1) by omega]

theorem cycles (k n : ℕ) (ρ : Op Pair) :
    run d (n + k * (2*(d+1))) ρ = run d n ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine Eq.trans ?_ ih
    rw [propagate,propagate]
    congr 1
    exact funext (periodic d _)

theorem return_channel (ss : List (Option (Site d))) (k : ℕ)
    (len : ss.length = k * (2*(d+1))) (ρ : Op Pair) :
    drive ss (run d 0 ρ) = run d 0 (reducePhase (registered 0 ss) ρ) := by
  rw [driven,len,cycles]

theorem accessible (ss : List (Option (Site d))) (n : ℕ) :
    (∃ read : Op (Whole d) → Op Pair, ∀ ρ : DensityMatrix Pair,
      read (drive ss (run d n ρ.mat)) = ρ.mat) ↔ registered n ss = false := by
  constructor
  · rintro ⟨read,h⟩
    by_contra diff
    have e : drive ss (run d n (seed false).mat) = drive ss (run d n (seed true).mat) := by
      simp only [driven,reducePhase,Bool.eq_true_of_not_eq_false diff,ite_true,Echo.same_seeds]
    have ne := congrArg read e
    rw [h,h] at ne
    have bad := congrArg directed ne
    rw [signal,signal] at bad
    norm_num at bad
  · intro eq
    let f := label d (n + ss.length)
    refine ⟨fun M => Matrix.of fun x y =>
      M (x,f (some x.1)) (y,f (some y.1)),fun ρ => ?_⟩
    rw [driven,eq,propagate]
    ext x y
    simp [pack,f,reducePhase]

#print axioms absorbed
#print axioms driven
#print axioms cycles
#print axioms return_channel
#print axioms accessible


theorem hit_window (i : Site d) {n : ℕ} (h : n ≤ 2*(d+1)) :
    hit n (some i) = true ↔
      let r := min n (2*(d+1)-n);
      -(r:ℤ) ≤ i.val ∧ i.val ≤ r := by
  have e := window i h
  rw [recovery] at e
  simp only [hit,decide_eq_true_eq,ne_eq,e,not_not]

theorem persists (i : Site d) {n : ℕ} (h : n ≤ 2*(d+1))
    (inside : let r := min n (2*(d+1)-n);
              -(r:ℤ) ≤ i.val ∧ i.val ≤ r)
    (ss : List (Option (Site d))) (ρ : Op Pair) :
    drive (some i :: ss) (run d n ρ) =
      run d (n + (ss.length+1)) (average phase 2 ρ) := by
  rw [driven,registered,(hit_window i h).mpr inside]
  rfl

#print axioms hit_window
#print axioms persists

end Pointer.Wave.Box

namespace Pointer.Wave.Box.Port

open Control

variable {d : ℕ}

abbrev Stream := ℕ → LogBit
abbrev Config (d : ℕ) := Board d × Stream × Stream

def push (a : LogBit) (s : Stream) : Stream
  | 0 => a
  | n+1 => s n

theorem rebuild (s : Stream) : push (s 0) (fun n => s (n+1)) = s := by
  funext n
  cases n <;> rfl

theorem push_eq (a b : LogBit) (s t : Stream) :
    push a s = push b t ↔ a = b ∧ s = t := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def switchAt (i : Site d) (x : Board d) := Equiv.swap (none,none) (site i x)

/-- One two-sided tape split at a stationary interaction site. No external
counter selects which slot meets the board. -/
def flow (i : Site d) : Equiv.Perm (Config d) where
  toFun p := (advance d p.1,fun k => p.2.1 (k+1),
    push (switchAt i p.1 (p.2.1 0)) p.2.2)
  invFun p := ((advance d).symm p.1,
    push (switchAt i ((advance d).symm p.1) (p.2.2 0)) p.2.1,fun k => p.2.2 (k+1))
  left_inv := by
    rintro ⟨x,s,t⟩
    simp [switchAt,push,rebuild]
  right_inv := by
    rintro ⟨x,s,t⟩
    simp [switchAt,push,rebuild]

def unusedTape : Stream := fun _ => (none,none)

def branch (i : Site d) (n : ℕ) (b : Bool) (past : Stream) : Config d :=
  (flow i)^[n] (initial d (some b),unusedTape,past)

theorem supply (i : Site d) (n : ℕ) (b : Bool) (past : Stream) :
    (branch i n b past).1 = label d n (some b) ∧ (branch i n b past).2.1 = unusedTape := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [branch,Function.iterate_succ_apply']
    change advance d (branch i n b past).1 = _ ∧
      (fun k => (branch i n b past).2.1 (k+1)) = _
    rw [ih.1,ih.2,label,label,Function.iterate_succ_apply']
    exact ⟨rfl,rfl⟩

def out (i : Site d) (n : ℕ) (b : Bool) (past : Stream) := (branch i n b past).2.2

theorem emission (i : Site d) (n : ℕ) (b : Bool) (past : Stream) :
    out i (n+1) b past = push (atBit i n b) (out i n b past) := by
  rw [out,branch,Function.iterate_succ_apply']
  change push (switchAt i (branch i n b past).1 ((branch i n b past).2.1 0))
    (out i n b past) = _
  rw [(supply i n b past).1,(supply i n b past).2]
  simp [switchAt,unusedTape,atBit]

theorem retained (i : Site d) (n k : ℕ) (b : Bool) (past : Stream) :
    out i (n+1+k) b past k = atBit i n b := by
  induction k with
  | zero => rw [Nat.add_zero,emission]; rfl
  | succ k ih => rw [← Nat.add_assoc,emission]; exact ih

#print axioms rebuild
#print axioms push_eq
#print axioms supply
#print axioms emission
#print axioms retained


theorem first_record (i : Site d) (n : ℕ) (past : Stream) :
    out i n false past = out i n true past ↔ n ≤ i.val.natAbs := by
  induction n with
  | zero => exact iff_of_true rfl (Nat.zero_le _)
  | succ n ih =>
    rw [emission,emission,push_eq,ih]
    by_cases h : n ≤ i.val.natAbs
    · have bounds := Finset.mem_Icc.mp i.property
      have e := reached i (show n ≤ d+1 by omega)
      change (site i (label d n (some false)) = site i (label d n (some true)) ∧ _) ↔ _
      rw [e]
      omega
    · simp [h,show ¬ n+1 ≤ i.val.natAbs by omega]


def logAt (i : Site d) (n : ℕ) (past : Stream) (b : Bool) : Fin n → LogBit :=
  fun k => out i n b past k.val

theorem tail (i : Site d) (n m : ℕ) (b : Bool) (past : Stream) :
    out i n b past (m+n) = past m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [emission,← Nat.add_assoc]; exact ih

theorem finite_log (i : Site d) (n : ℕ) (past : Stream) (b c : Bool) :
    logAt i n past b = logAt i n past c ↔ out i n b past = out i n c past := by
  constructor
  · intro h
    funext k
    by_cases hk : k < n
    · exact congrFun h ⟨k,hk⟩
    · rw [show k = k-n+n by omega,tail,tail]
  · intro h
    funext k
    exact congrFun h k.val

abbrev Record (n : ℕ) := Fin n → LogBit

def joint (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) :
    Op (Whole d × Record n) :=
  Matrix.of fun x y =>
    if x.2 = logAt i n past x.1.1.1 ∧ y.2 = logAt i n past y.1.1.1
    then run d n ρ x.1 y.1 else 0

def localState (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) :=
  trMem (joint i n past ρ)

theorem local_entry (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) (x y : Whole d) :
    localState i n past ρ x y =
      if logAt i n past x.1.1 = logAt i n past y.1.1 then run d n ρ x y else 0 := by
  simp [localState,trMem,joint,ite_and]

theorem local_eq (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) :
    localState i n past ρ =
      run d n (if n ≤ i.val.natAbs then ρ else average phase 2 ρ) := by
  ext x y
  rw [local_entry]
  have e := (finite_log i n past false true).trans (first_record i n past)
  by_cases h : n ≤ i.val.natAbs
  · have a : logAt i n past x.1.1 = logAt i n past y.1.1 := by
      cases x.1.1 <;> cases y.1.1 <;> simp [e.mpr h]
    rw [ite_eq_left h,ite_eq_left a]
  · have ne := mt e.mp h
    have inj : Function.Injective (logAt i n past) := by
      intro b c
      cases b <;> cases c <;> simp [ne,Ne.symm ne]
    rw [ite_eq_right h,dephase,propagate,propagate]
    simp only [pack,Matrix.of_apply,pinch_apply,inj.eq_iff]
    split_ifs <;> rfl

#print axioms first_record
#print axioms tail
#print axioms finite_log
#print axioms local_entry
#print axioms local_eq


theorem step_local (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) :
    localState i (n+1) past ρ =
      unitaryConj (pulse d) (deposit i (localState i n past ρ)) := by
  have step (M : Op Pair) : unitaryConj (pulse d) (run d n M) = run d (n+1) M := by
    rw [run,run,Function.iterate_succ_apply']
  rw [local_eq,local_eq,← show contact (some i) = deposit i from rfl,deposit_run,step]
  have bounds := Finset.mem_Icc.mp i.property
  by_cases h : n ≤ i.val.natAbs
  · have e := hit_window i (show n ≤ 2*(d+1) by omega)
    rw [ite_eq_left h]
    by_cases a : n+1 ≤ i.val.natAbs
    · have off : hit n (some i) ≠ true := by
        rw [ne_eq,e]
        dsimp only
        omega
      simp [reducePhase,off,a]
    · have on : hit n (some i) = true := by
        rw [e]
        dsimp only
        omega
      simp [reducePhase,on,a]
  · have same := absorbed true (hit n (some i)) ρ
    simp only [Bool.true_or] at same
    rw [ite_eq_right h,ite_eq_right (show ¬ n+1 ≤ i.val.natAbs by omega)]
    exact congrArg (run d (n+1)) same.symm

theorem finite_channel (i : Site d) (n : ℕ) (past : Stream) (ρ : Op Pair) :
    localState i n past ρ =
      (fun X => unitaryConj (pulse d) (deposit i X))^[n] (run d 0 ρ) := by
  induction n with
  | zero => simp [local_eq]
  | succ n ih => rw [step_local,ih,Function.iterate_succ_apply']

#print axioms step_local
#print axioms finite_channel

end Pointer.Wave.Box.Port

namespace Pointer.Wave.Box.MixedPort

open Control Filter Topology
open scoped Kronecker

variable {d : ℕ}

def uniformSlot : Op LogBit := Matrix.diagonal fun _ => 1/9

def collide (i : Site d) (M : Op (Whole d)) :=
  unitaryConj (gate i) (M ⊗ₖ uniformSlot)

theorem unchanged (i : Site d) (ρ : DensityMatrix (Whole d)) :
    trSys (collide i ρ.mat) = uniformSlot := by
  ext a b
  have inv (x : Whole d) :
      uniformSlot (Port.switchAt i x.2 a) (Port.switchAt i x.2 b) = uniformSlot a b := by
    simp [uniformSlot,Matrix.diagonal_apply,(Port.switchAt i x.2).injective.eq_iff]
  have tr : ∑ x, ρ.mat x x = 1 := ρ.trace_eq_one
  simp only [trSys,collide,gate_entry,stamp,Matrix.kroneckerMap_apply]
  unfold Port.switchAt at inv
  simp only [inv,← Finset.sum_mul,tr,one_mul]

def flip (b : Bool) : Equiv.Perm LogBit :=
  Equiv.swap (none,none) (some b,some b)

theorem agree_count (b c : Bool) :
    (Finset.univ.filter fun a => flip b a = flip c a).card =
      if b = c then 9 else 6 := by
  cases b <;> cases c <;> decide

theorem overlap (b c : Bool) :
    (∑ a, uniformSlot (flip b a) (flip c a)) = if b = c then 1 else 2/3 := by
  simp only [uniformSlot,Matrix.diagonal_apply,← Finset.sum_filter,Finset.sum_const,
    agree_count,nsmul_eq_mul]
  split <;> norm_num

def damp (r : ℂ) (ρ : Op Pair) : Op Pair :=
  Matrix.of fun x y => (if x.1 = y.1 then 1 else r) * ρ x y

theorem collision (i : Site d) (ρ : Op Pair) :
    trMem (collide i (run d (d+1) ρ)) = run d (d+1) (damp (2/3) ρ) := by
  ext x y
  rw [propagate,propagate]
  simp only [trMem,collide,gate_entry,stamp,Matrix.kroneckerMap_apply,← Finset.mul_sum,
    pack,Matrix.of_apply]
  by_cases h : x.2 = label d (d+1) (some x.1.1) ∧ y.2 = label d (d+1) (some y.1.1)
  · rw [ite_eq_left h,ite_eq_left h,h.1,h.2]
    simp only [label,filled,site]
    change ρ x.1 y.1 * (∑ a, uniformSlot (flip x.1.1 a) (flip y.1.1 a)) = _
    rw [overlap,mul_comm]
    rfl
  · simp [h]

#print axioms unchanged
#print axioms agree_count
#print axioms overlap
#print axioms collision


/-- Sample the wave once per return to full spread, supplying an independent
uniform slot at each such contact. -/
def roundTrip (i : Site d) (M : Op (Whole d)) :=
  (unitaryConj (pulse d))^[2*(d+1)] (trMem (collide i M))

theorem round_eq (i : Site d) (ρ : Op Pair) :
    roundTrip i (run d (d+1) ρ) = run d (d+1) (damp (2/3) ρ) := by
  rw [roundTrip,collision]
  have e := cycles (d := d) 1 (d+1) (damp (2/3) ρ)
  rw [one_mul,Nat.add_comm,run,Function.iterate_add_apply] at e
  exact e

theorem compose (r s : ℂ) (ρ : Op Pair) : damp r (damp s ρ) = damp (r*s) ρ := by
  ext x y
  simp only [damp,Matrix.of_apply]
  split <;> simp [mul_assoc]

theorem once (ρ : Op Pair) : damp 1 ρ = ρ := by
  ext x y
  simp [damp]

theorem repeated (i : Site d) (n : ℕ) (ρ : Op Pair) :
    (roundTrip i)^[n] (run d (d+1) ρ) =
      run d (d+1) (damp ((2/3)^n) ρ) := by
  induction n with
  | zero => simp [once]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,round_eq,compose,pow_succ']

/-- Algebraic inversion on exact entries only. This makes no assertion
that the inverse is a physical quantum operation. -/
theorem finite_read (i : Site d) (n : ℕ) :
    ∃ read : Op (Whole d) → Op Pair, ∀ ρ : Op Pair,
      read ((roundTrip i)^[n] (run d (d+1) ρ)) = ρ := by
  let f := label d (d+1)
  refine ⟨fun M => damp (((2:ℂ)/3)^n)⁻¹ (Matrix.of fun x y =>
    M (x,f (some x.1)) (y,f (some y.1))),fun ρ => ?_⟩
  rw [repeated,propagate]
  have left (M : Op Pair) : (Matrix.of fun x y : Pair =>
      pack f M (x,f (some x.1)) (y,f (some y.1))) = M := by
    ext x y
    simp [pack]
  dsimp only
  have nz : ((2:ℂ)/3)^n ≠ 0 := by exact pow_ne_zero _ (by norm_num)
  rw [left (damp ((2/3)^n) ρ),compose,inv_mul_cancel₀ nz,once]

theorem limit (i : Site d) (ρ : Op Pair) (x y : Whole d) :
    Tendsto (fun n => (roundTrip i)^[n] (run d (d+1) ρ) x y) atTop
      (𝓝 (run d (d+1) (average phase 2 ρ) x y)) := by
  have t : Tendsto (fun n : ℕ => ((2:ℂ)/3)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num [norm_div])
  simp only [repeated]
  simp only [propagate,pack,Matrix.of_apply,damp,dephase,pinch_apply]
  have off : Tendsto (fun n : ℕ => ((2:ℂ)/3)^n * ρ x.1 y.1) atTop (𝓝 0) := by
    simpa only [zero_mul] using t.mul_const (ρ x.1 y.1)
  split_ifs <;> first | exact off | exact tendsto_const_nhds | simp

#print axioms round_eq
#print axioms compose
#print axioms once
#print axioms repeated
#print axioms finite_read
#print axioms limit

end Pointer.Wave.Box.MixedPort

namespace Pointer.Wave.Box.MixedPort

open Control CutStationarity
open scoped ComplexOrder Kronecker

variable {d : ℕ}

def slot : DensityMatrix LogBit where
  mat := uniformSlot
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ => by
    simp
  trace_eq_one := by
    rw [uniformSlot,Matrix.trace_diagonal,Finset.sum_const,Finset.card_univ]
    norm_num [show Fintype.card LogBit = 9 by decide]

def jointOut (i : Site d) (ρ : DensityMatrix (Whole d)) :=
  unitaryConjDensity (gate_unitary i).2 (kronDensity ρ slot)

theorem slot_fixed (i : Site d) (ρ : DensityMatrix (Whole d)) :
    margM (jointOut i ρ) = slot := by
  apply DensityMatrix.ext
  exact unchanged i ρ

theorem balance (i : Site d) (ρ : DensityMatrix (Whole d)) :
    CutStationarity.mutualInfo (jointOut i ρ) =
      vonNeumannEntropy (margL (jointOut i ρ)) - vonNeumannEntropy ρ := by
  have e : vonNeumannEntropy (jointOut i ρ) =
      vonNeumannEntropy (kronDensity ρ slot) :=
    entropy_conj (gate_unitary i).2 rfl
  rw [CutStationarity.mutualInfo,slot_fixed,e,entropy_kron]
  ring

def turn (d : ℕ) (ρ : DensityMatrix (Whole d)) :=
  unitaryConjDensity (reversible d).2 ρ

theorem turns (ρ : DensityMatrix (Whole d)) (n : ℕ) :
    ((turn d)^[n] ρ).mat = (unitaryConj (pulse d))^[n] ρ.mat ∧
      vonNeumannEntropy ((turn d)^[n] ρ) = vonNeumannEntropy ρ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (unitaryConj _)]
    constructor
    · rw [← ih.1]
      rfl
    · exact (entropy_conj (ρ := (turn d)^[n] ρ) (reversible d).2 rfl).trans ih.2

def cycleState (i : Site d) (ρ : DensityMatrix (Whole d)) :=
  (turn d)^[2*(d+1)] (margL (jointOut i ρ))

theorem cycle_mat (i : Site d) (ρ : DensityMatrix (Whole d)) (n : ℕ) :
    ((cycleState i)^[n] ρ).mat = (roundTrip i)^[n] ρ.mat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (roundTrip i),
      ← ih,cycleState,(turns _ _).1]
    rfl

theorem accumulated (i : Site d) (ρ : DensityMatrix (Whole d)) (n : ℕ) :
    ∑ k ∈ Finset.range n, CutStationarity.mutualInfo (jointOut i ((cycleState i)^[k] ρ)) =
      vonNeumannEntropy ((cycleState i)^[n] ρ) - vonNeumannEntropy ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,balance,Function.iterate_succ_apply',cycleState,
      (turns _ _).2]
    ring

#print axioms slot_fixed
#print axioms balance
#print axioms turns
#print axioms cycle_mat
#print axioms accumulated


/-- Concavity bound at the weights fixed by the six agreeing labels. -/
theorem third {X : Type} [Fintype X] [DecidableEq X] (ρ π σ : DensityMatrix X)
    (mix : σ.mat + σ.mat + σ.mat = ρ.mat + ρ.mat + π.mat) :
    2 * vonNeumannEntropy ρ + vonNeumannEntropy π ≤ 3 * vonNeumannEntropy σ := by
  have ker (v : X → ℂ) (h : σ.mat *ᵥ v = 0) :
      ρ.mat *ᵥ v = 0 ∧ π.mat *ᵥ v = 0 := by
    have e := congrArg (fun M => star v ⬝ᵥ (M *ᵥ v)) mix.symm
    simp only [Matrix.add_mulVec,h,add_zero,dotProduct_add,dotProduct_zero] at e
    have a := ρ.posSemidef.dotProduct_mulVec_nonneg v
    have b := π.posSemidef.dotProduct_mulVec_nonneg v
    have z := (add_eq_zero_iff_of_nonneg (add_nonneg a a) b).mp e
    exact ⟨ρ.posSemidef.dotProduct_mulVec_zero_iff.mp
      ((add_eq_zero_iff_of_nonneg a a).mp z.1).1,π.posSemidef.dotProduct_mulVec_zero_iff.mp z.2⟩
  have u := (quantumRelEnt_nonneg_and_eq_zero_iff (ρ := ρ) (σ := σ)
    (fun v h => (ker v h).1)).1
  have w := (quantumRelEnt_nonneg_and_eq_zero_iff (ρ := π) (σ := σ)
    (fun v h => (ker v h).2)).1
  have e := congrArg (fun M => (M * matrixLog σ.isHermitian).trace.re) mix
  simp only [Matrix.add_mul,Matrix.trace_add,Complex.add_re] at e
  simp only [quantumRelEnt,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at u w
  rw [vonNeumannEntropy_eq_neg_trace_log,vonNeumannEntropy_eq_neg_trace_log,
    vonNeumannEntropy_eq_neg_trace_log]
  linarith only [e,u,w]

theorem mixture (i : Site d) (ρ : DensityMatrix (Whole d)) (M : Op Pair)
    (encoded : ρ.mat = run d (d+1) M) :
    let σ := margL (jointOut i ρ)
    let π := pinchDensity (fun x : Whole d => x.1.1) ρ
    σ.mat + σ.mat + σ.mat = ρ.mat + ρ.mat + π.mat := by
  change trMem (collide i ρ.mat) + trMem (collide i ρ.mat) + trMem (collide i ρ.mat) =
    ρ.mat + ρ.mat + pinch (fun x : Whole d => x.1.1) ρ.mat
  rw [encoded,collision,propagate,propagate]
  ext x y
  simp only [Matrix.add_apply,pinch_apply,pack,Matrix.of_apply,damp]
  split_ifs <;> ring

theorem lower (i : Site d) (ρ : DensityMatrix (Whole d)) (M : Op Pair)
    (encoded : ρ.mat = run d (d+1) M) :
    vonNeumannEntropy (pinchDensity (fun x : Whole d => x.1.1) ρ) - vonNeumannEntropy ρ ≤
      3 * CutStationarity.mutualInfo (jointOut i ρ) := by
  rw [balance]
  linarith only [third ρ (pinchDensity (fun x : Whole d => x.1.1) ρ)
    (margL (jointOut i ρ)) (mixture i ρ M encoded)]

#print axioms third
#print axioms mixture
#print axioms lower


def erased (ρ : DensityMatrix (Whole d)) := pinchDensity (fun x : Whole d => x.1.1) ρ

theorem fixed_cut (i : Site d) (ρ : DensityMatrix (Whole d)) (M : Op Pair)
    (encoded : ρ.mat = run d (d+1) M) (n : ℕ) :
    erased ((cycleState i)^[n] ρ) = erased ρ := by
  apply DensityMatrix.ext
  rw [erased,erased,pinchDensity_mat,pinchDensity_mat,cycle_mat,encoded,repeated,
    propagate,propagate]
  ext x y
  simp only [pinch_apply,pack,Matrix.of_apply,damp]
  split_ifs <;> simp

def gap (ρ : DensityMatrix (Whole d)) := vonNeumannEntropy (erased ρ) - vonNeumannEntropy ρ

theorem residual (i : Site d) (ρ : DensityMatrix (Whole d)) (M : Op Pair)
    (encoded : ρ.mat = run d (d+1) M) (n : ℕ) :
    gap ((cycleState i)^[n] ρ) ≤ (2/3:ℝ)^n * gap ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := lower i ((cycleState i)^[n] ρ) (damp ((2/3)^n) M)
      (by rw [cycle_mat,encoded,repeated])
    rw [balance] at e
    change gap ((cycleState i)^[n] ρ) ≤ _ at e
    have same := (fixed_cut i ρ M encoded (n+1)).trans (fixed_cut i ρ M encoded n).symm
    rw [gap,same,pow_succ]
    rw [Function.iterate_succ_apply' (cycleState i) n ρ]
    have s : vonNeumannEntropy (cycleState i ((cycleState i)^[n] ρ)) =
        vonNeumannEntropy (margL (jointOut i ((cycleState i)^[n] ρ))) := (turns _ _).2
    rw [s]
    unfold gap at ih e
    unfold gap
    linarith only [e,ih]

open Filter Topology in
theorem total (i : Site d) (ρ : DensityMatrix (Whole d)) (M : Op Pair)
    (encoded : ρ.mat = run d (d+1) M) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      CutStationarity.mutualInfo (jointOut i ((cycleState i)^[k] ρ))) atTop (𝓝 (gap ρ)) := by
  have t : Tendsto (fun n : ℕ => (2/3:ℝ)^n * gap ρ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_const (gap ρ)
  have z : Tendsto (fun n => gap ((cycleState i)^[n] ρ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => sub_nonneg.mpr (vonNeumann_pinch_ge _ _)) (residual i ρ M encoded)
  have h := (tendsto_const_nhds (x := gap ρ)).sub z
  rw [sub_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  rw [accumulated,gap,gap,fixed_cut i ρ M encoded]
  ring

#print axioms fixed_cut
#print axioms residual
#print axioms total

end Pointer.Wave.Box.MixedPort

namespace Pointer.Wave.Box.MixedPort.Compare

open FiniteBath

abbrev Word (n : ℕ) := Fin n → LogBit

variable {n : ℕ}

def send (x : Word n) (b : Bool) : Word n := fun j => flip b (x j)

theorem undo (x : Word n) (b : Bool) : send (send x b) b = x := by
  funext j
  simp [send,flip]

def silent (x : Word n) := send x false = send x true

instance (x : Word n) : Decidable (silent x) := inferInstanceAs (Decidable (send x false = send x true))

theorem count (n : ℕ) : (Finset.univ.filter (silent (n := n))).card = 6^n := by
  let A := {a : LogBit // flip false a = flip true a}
  have size : Fintype.card A = 6 := by
    rw [Fintype.card_subtype]
    exact agree_count false true
  let e : {x : Word n // silent x} ≃ (Fin n → A) :=
    { toFun := fun x j => ⟨x.val j,congrFun x.property j⟩
      invFun := fun f => ⟨fun j => (f j).val,funext fun j => (f j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_fun,size,Fintype.card_fin]

theorem miss (n : ℕ) :
    ∑ x ∈ Finset.univ.filter (silent (n := n)), (ProbDist.uniform).prob x = (2/3:ℝ)^n := by
  simp only [ProbDist.uniform,Finset.sum_const,count,nsmul_eq_mul,Word,Fintype.card_fun,
    Fintype.card_fin,show Fintype.card LogBit = 9 by decide,Nat.cast_pow,← inv_pow,← mul_pow]
  norm_num

def given (p : ProbDist Bool) (x : Word n) := pushDist (send x) p

theorem conditional (p : ProbDist Bool) (x : Word n) :
    shannonEntropy (given p x) = if silent x then 0 else shannonEntropy p := by
  by_cases h : silent x
  · have eq : given p x = ProbDist.pointMass (send x false) := by
      ext y
      have c (b : Bool) : send x b = send x false := by cases b; rfl; exact h.symm
      simp only [given,pushDist_prob,Finset.sum_filter,c]
      by_cases e : send x false = y
      · simpa [e,ProbDist.pointMass] using p.sum_eq_one
      · simp [e,Ne.symm e,ProbDist.pointMass]
    rw [eq,shannonEntropy_pointMass,ite_eq_left h]
  · have inj : Function.Injective (send x) := by
      unfold silent at h
      intro b c
      cases b <;> cases c <;> simp [h,Ne.symm h]
    rw [given,shannonEntropy_push_of_injective inj,ite_eq_right h]

def joint (p : ProbDist Bool) (n : ℕ) : ProbDist (Word n × Word n) where
  prob z := ProbDist.uniform.prob z.1 * (given p z.1).prob z.2
  nonneg z := mul_nonneg (ProbDist.nonneg _ z.1) (ProbDist.nonneg _ z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]

theorem inputs (p : ProbDist Bool) (n : ℕ) :
    fstDist (joint p n) = ProbDist.uniform := by
  ext w
  simp only [fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,joint]
  have e (x : Word n) :
      (∑ a, if x = w then ProbDist.uniform.prob x * (given p x).prob a else 0) =
        if x = w then ProbDist.uniform.prob x else 0 := by
    by_cases h : x = w <;> simp [h,← Finset.mul_sum,ProbDist.sum_eq_one]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

#print axioms undo
#print axioms count
#print axioms miss
#print axioms conditional
#print axioms inputs


theorem outputs (p : ProbDist Bool) (n : ℕ) :
    sndDist (joint p n) = ProbDist.uniform := by
  have symmetry (x y : Word n) : (joint p n).prob (x,y) = (joint p n).prob (y,x) := by
    have e (b : Bool) : send x b = y ↔ send y b = x := by
      constructor <;> intro h <;> rw [← h,undo]
    simp only [joint,ProbDist.uniform,given,pushDist_prob,Finset.sum_filter,e]
  rw [← inputs p n]
  ext w
  simp only [sndDist,fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp
  exact Finset.sum_congr rfl fun x _ => symmetry x w

theorem entropy (p : ProbDist Bool) (n : ℕ) :
    condEntropy (joint p n) = (1 - (2/3:ℝ)^n) * shannonEntropy p := by
  have h (x y : Word n) : (joint p n).prob (x,y) =
      (fstDist (joint p n)).prob x * (given p x).prob y := by
    rw [inputs]; rfl
  rw [condEntropy_eq_sum_of_cond _ _ h,inputs]
  have e (x : Word n) : ProbDist.uniform.prob x * shannonEntropy (given p x) =
      (ProbDist.uniform.prob x - (if silent x then ProbDist.uniform.prob x else 0)) *
        shannonEntropy p := by
    rw [conditional]
    split <;> simp
  simp only [e,← Finset.sum_mul,Finset.sum_sub_distrib,ProbDist.sum_eq_one,
    ← Finset.sum_filter,miss]

def clear (n : ℕ) : Word n := fun _ => (none,none)

def withInput (B : ThermalBath) (p : ProbDist Bool) (n : ℕ) :=
  tightProcess B (joint p n) (ProbDist.uniform.prod (ProbDist.pointMass (clear n)))

def alone (B : ThermalBath) (p : ProbDist Bool) (n : ℕ) :=
  tightProcess B (sndDist (joint p n)) (ProbDist.pointMass (clear n))

theorem price (B : ThermalBath) (p : ProbDist Bool) (n : ℕ) :
    (withInput B p n).heat = B.kT * ((1 - (2/3:ℝ)^n) * shannonEntropy p) := by
  simp only [withInput,tightProcess,shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_eq_add_condEntropy (joint p n),inputs,entropy]
  ring

theorem isolated (B : ThermalBath) (p : ProbDist Bool) (n : ℕ) :
    (alone B p n).heat = B.kT * (n * Real.log 9) := by
  simp only [alone,tightProcess,outputs,shannonEntropy_uniform,shannonEntropy_pointMass,
    sub_zero,Word,Fintype.card_fun,Fintype.card_fin,show Fintype.card LogBit = 9 by decide,
    Nat.cast_pow,Real.log_pow]
  norm_num

theorem minimum (B : ThermalBath) (p : ProbDist Bool) (n : ℕ)
    (P : ThermodynamicProcess (Ω := Word n × Word n) B) (start : P.initial = joint p n)
    (finish : P.final = ProbDist.uniform.prod (ProbDist.pointMass (clear n))) :
    B.kT * ((1 - (2/3:ℝ)^n) * shannonEntropy p) ≤ P.heat := by
  rw [← price]
  exact Reset.least B _ _ P start finish

#print axioms outputs
#print axioms entropy
#print axioms price
#print axioms isolated
#print axioms minimum


def decodeWord (x y : Word n) : Option Bool :=
  if silent x then none else some (decide (send x true = y))

theorem decoded (x : Word n) (b : Bool) :
    decodeWord x (send x b) = if silent x then none else some b := by
  by_cases h : silent x
  · simp [decodeWord,h]
  · have ne : send x true ≠ send x false := Ne.symm h
    cases b <;> simp [decodeWord,h,ne]

open Control in
theorem shared_factor {d : ℕ} (i : Site d) (n : ℕ) (ρ : Op Pair) :
    let q := ∑ x ∈ Finset.univ.filter (silent (n := n)), ProbDist.uniform.prob x
    (roundTrip i)^[n] (run d (d+1) ρ) = run d (d+1) (damp (q:ℂ) ρ) := by
  dsimp only
  rw [miss,repeated]
  push_cast
  rfl

open Filter Topology in
theorem limiting_price (B : ThermalBath) (p : ProbDist Bool) :
    Tendsto (fun n => (withInput B p n).heat) atTop (𝓝 (B.kT * shannonEntropy p)) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  simp only [price]
  simpa only [sub_zero,one_mul] using
    (((tendsto_const_nhds (x := (1:ℝ))).sub t).mul_const (shannonEntropy p)).const_mul B.kT

#print axioms decoded
#print axioms shared_factor
#print axioms limiting_price

end Pointer.Wave.Box.MixedPort.Compare

namespace Pointer.Wave.Box.MixedPort.Compare

open Control CutStationarity
open scoped Kronecker ComplexOrder

variable {n : ℕ}

abbrev Archive (n : ℕ) := Word n × Word n

def paired (n : ℕ) : ProbDist (Archive n) where
  prob z := if z.2 = z.1 then ProbDist.uniform.prob z.1 else 0
  nonneg z := by split <;> [exact ProbDist.nonneg _ _; exact le_rfl]
  sum_eq_one := by rw [Fintype.sum_prod_type]; simp [ProbDist.sum_eq_one]

def classicalState {A : Type} [Fintype A] [DecidableEq A] (p : ProbDist A) :
    DensityMatrix A where
  mat := diagonal fun a => (p.prob a : ℂ)
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun a => Complex.zero_le_real.mpr (p.nonneg a)
  trace_eq_one := by rw [trace_diagonal,← Complex.ofReal_sum,p.sum_eq_one,Complex.ofReal_one]

def routeWord (z : Pair × Archive n) : Pair × Archive n :=
  (z.1,z.2.1,send z.2.2 z.1.1)

theorem twice_route (n : ℕ) : Function.Involutive (routeWord (n := n)) := by
  intro z
  simp [routeWord,undo]

def encoder (n : ℕ) : Op (Pair × Archive n) :=
  Matrix.of fun x y => if routeWord x = y then 1 else 0

theorem action_word (X : Op (Pair × Archive n)) (x y : Pair × Archive n) :
    unitaryConj (encoder n) X x y = X (routeWord x) (routeWord y) := by
  simp [unitaryConj,encoder,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

theorem unit_word (n : ℕ) : (encoder n)ᴴ * encoder n = 1 := by
  have adj : (encoder n)ᴴ = encoder n := by
    ext x y
    have e : routeWord y = x ↔ routeWord x = y := by
      constructor <;> intro H <;> rw [← H,twice_route n]
    simp [encoder,Matrix.conjTranspose_apply,e]
  have h : encoder n * (encoder n)ᴴ = 1 := by
    ext x y
    simpa [unitaryConj,Matrix.one_apply,(twice_route n).injective.eq_iff]
      using action_word (1 : Op (Pair × Archive n)) x y
  rw [adj] at h ⊢
  exact h

def experiment (n : ℕ) (ρ : DensityMatrix Pair) :=
  unitaryConjDensity (unit_word n) (kronDensity ρ (classicalState (paired n)))

theorem entry_word (ρ : DensityMatrix Pair) (i j : Pair) (x y u v : Word n) :
    (experiment n ρ).mat (i,x,y) (j,u,v) =
      if x = u ∧ y = send x i.1 ∧ v = send u j.1 then
        ρ.mat i j * (ProbDist.uniform.prob x : ℂ) else 0 := by
  change unitaryConj (encoder n) (ρ.mat ⊗ₖ (classicalState (paired n)).mat) _ _ = _
  rw [action_word]
  have e (b : Bool) (a c : Word n) : a = send c b ↔ send a b = c := by
    constructor <;> intro h
    · rw [h,undo]
    · rw [← h,undo]
  simp only [routeWord,Matrix.kroneckerMap_apply,classicalState,Matrix.diagonal_apply,
    Prod.mk.injEq,paired,e i.1 y x,e j.1 v u]
  split_ifs <;> first | rfl | simp only [Complex.ofReal_zero,mul_zero] | grind only
  all_goals grind only

theorem branch_prob (ρ : DensityMatrix Pair) (x y : Word n) :
    (given (blockDist Prod.fst ρ) x).prob y =
      ∑ i : Pair, if y = send x i.1 then (ρ.mat i i).re else 0 := by
  rw [given,blockDist_eq_pushDist,pushDist_pushDist,pushDist_prob,Finset.sum_filter]
  simp only [Function.comp_apply,diagDist,eq_comm]

theorem archive_state (ρ : DensityMatrix Pair) (n : ℕ) :
    margM (experiment n ρ) = classicalState (joint (blockDist Prod.fst ρ) n) := by
  apply DensityMatrix.ext
  ext ⟨x,y⟩ ⟨u,v⟩
  change (∑ i : Pair, (experiment n ρ).mat (i,x,y) (i,u,v)) = _
  by_cases a : x = u
  · subst u
    by_cases b : y = v
    · subst v
      simp only [entry_word,classicalState,Matrix.diagonal_apply,ite_true,joint,branch_prob,
        Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : y = send x i.1 <;> simp [h,ρ.diag_eq_ofReal,mul_comm]
    · simp [classicalState,b]
      apply Finset.sum_eq_zero
      intro i _
      rw [entry_word,ite_eq_right (by grind)]
  · simp [entry_word,classicalState,a]

#print axioms twice_route
#print axioms action_word
#print axioms unit_word
#print axioms entry_word
#print axioms branch_prob
#print axioms archive_state


theorem probe_state (ρ : DensityMatrix Pair) (n : ℕ) :
    (margL (experiment n ρ)).mat = damp ((2/3)^n) ρ.mat := by
  ext i j
  change (∑ z : Archive n, (experiment n ρ).mat (i,z) (j,z)) = _
  rw [Fintype.sum_prod_type]
  have e (x : Word n) :
      (∑ y, (experiment n ρ).mat (i,x,y) (j,x,y)) =
        ρ.mat i j * ((if send x i.1 = send x j.1 then ProbDist.uniform.prob x else 0 : ℝ) : ℂ) := by
    simp [entry_word,ite_and]
    split <;> simp
  simp only [e,← Finset.mul_sum,← Complex.ofReal_sum,damp,Matrix.of_apply]
  rw [mul_comm]
  by_cases h : i.1 = j.1
  · simp [h,ProbDist.sum_eq_one]
  · have eq (x : Word n) : send x i.1 = send x j.1 ↔ silent x := by
      unfold silent
      cases a : i.1 <;> cases b : j.1 <;> first | rfl | exact eq_comm | exact (h (a.trans b.symm)).elim
    simp only [eq,← Finset.sum_filter,miss,ite_eq_right h]
    push_cast
    rfl

theorem same_wave {d : ℕ} (i : Site d) (ρ : DensityMatrix Pair) (n : ℕ) :
    run d (d+1) (margL (experiment n ρ)).mat =
      (roundTrip i)^[n] (run d (d+1) ρ.mat) := by
  rw [probe_state,repeated]

#print axioms probe_state
#print axioms same_wave


theorem classical_entropy {A : Type} [Fintype A] [DecidableEq A] (p : ProbDist A) :
    vonNeumannEntropy (classicalState p) = shannonEntropy p := by
  have e : pinchDensity (fun i : A => i) (classicalState p) = classicalState p := by
    apply DensityMatrix.ext
    rw [pinchDensity_mat,pinch_eq_self_iff]
    intro i j h
    exact Matrix.diagonal_apply_ne _ h
  have a : diagDist (classicalState p) = p := by
    ext x
    simp [diagDist,classicalState]
  rw [← e, vonNeumann_pinch_id,a]

theorem initial_entropy (n : ℕ) :
    shannonEntropy (paired n) = shannonEntropy (ProbDist.uniform (Ω := Word n)) := by
  rw [shannonEntropy,Fintype.sum_prod_type]
  simp [paired,shannonEntropy,apply_ite Real.negMulLog]

theorem record_gain (n : ℕ) (ρ : DensityMatrix Pair) :
    vonNeumannEntropy (margM (experiment n ρ)) - vonNeumannEntropy (classicalState (paired n)) =
      (1 - (2/3:ℝ)^n) * shannonEntropy (blockDist Prod.fst ρ) := by
  rw [archive_state,classical_entropy,classical_entropy,initial_entropy,
    shannonEntropy_eq_add_condEntropy,inputs,entropy]
  ring

theorem correlation_budget (n : ℕ) (ρ : DensityMatrix Pair) (B : ThermalBath) :
    CutStationarity.mutualInfo (experiment n ρ) =
      (vonNeumannEntropy (margL (experiment n ρ)) - vonNeumannEntropy ρ) +
      (withInput B (blockDist Prod.fst ρ) n).heat / B.kT := by
  have h : vonNeumannEntropy (experiment n ρ) =
      vonNeumannEntropy (kronDensity ρ (classicalState (paired n))) :=
    entropy_conj (unit_word n) rfl
  rw [CutStationarity.mutualInfo,h,entropy_kron,price,mul_div_cancel_left₀ _ B.kT_pos.ne',
    ← record_gain]
  ring

#print axioms classical_entropy
#print axioms initial_entropy
#print axioms record_gain
#print axioms correlation_budget

end Pointer.Wave.Box.MixedPort.Compare

namespace Pointer.Wave.Box.MixedPort.Compare

open Filter Topology

/-- An area assignment to the cost of clearing the depth-n archive.
Each depth is a separate experiment. -/
def FitsPrice (f : Profile) (k : Vec 4) (q : ℕ → ℝ) :=
  (∀ n, areaIntegral f k 0 n = 2 * q n) ∧
  ∀ t, 0 ≤ k ⬝ᵥ (Rhat f (ray k t) *ᵥ k)

def charge (ρ : DensityMatrix Pair) (n : ℕ) :=
  (1 - (2/3:ℝ)^n) * shannonEntropy (blockDist Prod.fst ρ)

theorem normalized (B : ThermalBath) (ρ : DensityMatrix Pair) (n : ℕ) :
    (withInput B (blockDist Prod.fst ρ) n).heat / B.kT = charge ρ n := by
  rw [price,mul_div_cancel_left₀ _ B.kT_pos.ne']
  rfl

theorem isolated_endpoint (B : ThermalBath) (ρ : DensityMatrix Pair)
    (f : Profile) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1)
    (fits : FitsPrice f k (fun n => (alone B (blockDist Prod.fst ρ) n).heat / B.kT)) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  refine forced_endpoint f hk rayUnit _ fits.1 ?_ fits.2
  simp only [isolated,mul_div_cancel_left₀ _ B.kT_pos.ne']
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

theorem square_formula (f : Profile) {k : Vec 4} (rayUnit : k 0 = 1) (t : ℝ) :
    let a := (inverseScale f).d1.1 t
    let b := (inverseScale f).1 t * (inverseScale f).d1.d1.1 t
    ricciSquare f (ray k t) = (3*a^2-3*b)^2 + 3*(3*a^2-b)^2 := by
  have v : (inverseScale f).d1.1 t = Real.exp (-f.1 t) * (-f.d1.1 t) :=
    (f.differentiable t).hasDerivAt.neg.exp.deriv
  dsimp only
  rw [ricciSquare,Rhat_eq,mixed_trace,ray_time rayUnit,v,inverse_acc,
    show -2 * f.1 t = -f.1 t + -f.1 t by ring,Real.exp_add]
  change _ = (3*_ - 3*(Real.exp (-f.1 t) * _))^2 + 3*(3*_ - Real.exp (-f.1 t) * _)^2
  norm_num
  ring

variable (ρ : DensityMatrix Pair) (f : Profile) {k : Vec 4} (hk : IsNull k)
  (rayUnit : k 0 = 1) (fits : FitsPrice f k (charge ρ))

def drift (ρ : DensityMatrix Pair) (f : Profile) :=
  shannonEntropy (blockDist Prod.fst ρ) + (inverseScale f).d1.1 1

include hk rayUnit fits in
theorem sample_limit :
    Tendsto (fun n : ℕ => (inverseScale f).d1.1 (n+1)) atTop (𝓝 (drift ρ f)) := by
  simp only [matched_speed f hk rayUnit _ fits.1,charge]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  simpa only [sub_zero,one_mul,drift] using
    (((tendsto_const_nhds (x := (1:ℝ))).sub t).mul_const
      (shannonEntropy (blockDist Prod.fst ρ))).add_const ((inverseScale f).d1.1 1)

include hk rayUnit fits in
theorem witness (n : ℕ) :
    ∃ t : ℝ, ((n:ℝ)+1 < t ∧ t < (n:ℝ)+2) ∧
      (inverseScale f).d1.d1.1 t =
        (2/3:ℝ)^n * (shannonEntropy (blockDist Prod.fst ρ) / 3) := by
  have diff := (inverseScale f).d1.differentiable
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope _ (show (n:ℝ)+1 < n+2 by linarith)
    diff.continuous.continuousOn diff.differentiableOn
  refine ⟨t,ht,?_⟩
  change deriv (inverseScale f).d1.1 t = _
  rw [eq,show (n:ℝ)+2-(n+1) = 1 by ring,div_one,
    show (n:ℝ)+2 = ((n+1:ℕ):ℝ)+1 by push_cast; ring,
    matched_speed f hk rayUnit _ fits.1,matched_speed f hk rayUnit _ fits.1,charge,charge,pow_succ]
  ring

#print axioms normalized
#print axioms isolated_endpoint
#print axioms square_formula
#print axioms sample_limit
#print axioms witness


include hk rayUnit fits in
theorem scale_bound (n : ℕ) {t : ℝ} (ht : (n:ℝ)+1 < t ∧ t < (n:ℝ)+2) :
    (inverseScale f).1 t ≤ (inverseScale f).1 0 + |drift ρ f| * (n+2) := by
  have diff := (inverseScale f).differentiable
  have pos : 0 < t := by linarith [ht.1,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨s,hs,e⟩ := exists_deriv_eq_slope _ pos diff.continuous.continuousOn diff.differentiableOn
  have a := speed_monotone f hk rayUnit fits.2 (show s ≤ ((n+1:ℕ):ℝ)+1 by
    push_cast; linarith [hs.2,ht.2])
  rw [matched_speed f hk rayUnit _ fits.1] at a
  have b : deriv (inverseScale f).1 s ≤ |drift ρ f| := by
    apply le_trans _ (le_abs_self _)
    unfold drift
    refine a.trans (add_le_add_left ?_ _)
    unfold charge
    exact mul_le_of_le_one_left (shannonEntropy_nonneg _) (by
      exact sub_le_self _ (by positivity))
  rw [e,sub_zero,div_le_iff₀ pos] at b
  linarith [mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg (drift ρ f))]

include hk rayUnit fits in
theorem samples :
    ∃ t : ℕ → ℝ, (∀ n : ℕ, (n:ℝ)+1 < t n ∧ t n < (n:ℝ)+2) ∧
      Tendsto (fun n => ricciSquare f (ray k (t n))) atTop (𝓝 (36 * (drift ρ f)^4)) := by
  choose t ht acc using witness ρ f hk rayUnit fits
  refine ⟨t,ht,?_⟩
  have mono := speed_monotone f hk rayUnit fits.2
  have lim := sample_limit ρ f hk rayUnit fits
  have v : Tendsto (fun n => (inverseScale f).d1.1 (t n)) atTop (𝓝 (drift ρ f)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lim (lim.comp (tendsto_add_atTop_nat 1))
      (fun n => mono (ht n).1.le) (fun n => mono (by
        dsimp only [Function.comp_apply]; push_cast; linarith [(ht n).2]))
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have q := tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num : |(2:ℝ)/3| < 1)
  have z : Tendsto (fun n => (inverseScale f).1 (t n) * (inverseScale f).d1.d1.1 (t n))
      atTop (𝓝 0) := by
    let H := shannonEntropy (blockDist Prod.fst ρ) / 3
    have Hpos : 0 ≤ H := div_nonneg (shannonEntropy_nonneg _) (by norm_num)
    have bound := ((p.const_mul ((inverseScale f).1 0 + 2 * |drift ρ f|)).add
      (q.const_mul |drift ρ f|)).mul_const H
    simp only [mul_zero,add_zero,zero_mul] at bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound ?_ ?_
    · intro n
      dsimp only
      rw [acc]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) Hpos)
    · intro n
      dsimp only
      rw [acc]
      exact (mul_le_mul_of_nonneg_right (scale_bound ρ f hk rayUnit fits n (ht n))
        (mul_nonneg (by positivity : 0 ≤ (2/3:ℝ)^n) Hpos)).trans_eq (by dsimp [H]; ring)
  simp only [fun n => square_formula f rayUnit (t n)]
  have l := ((((v.pow 2).const_mul 3).sub (z.const_mul 3)).pow 2).add
    (((((v.pow 2).const_mul 3).sub z).pow 2).const_mul 3)
  convert l using 2
  ring

#print axioms scale_bound
#print axioms samples


include hk rayUnit fits in
theorem no_divergence :
    ¬ Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  obtain ⟨t,ht,lim⟩ := samples ρ f hk rayUnit fits
  have large : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun n => (ht n).1.le) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop (h.comp large) _ lim

theorem interpolate (w : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i)
    {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    FitsPrice (response nn) k (fun n => ∑ i ∈ Finset.range n, w i) := by
  refine ⟨fun n => ?_,fun _ => convergence _ (by decide) _ hk⟩
  rw [affine_flux _ hk,flux_eq _ _ (ray_time rayUnit) hk 0 n (Nat.zero_le n),
    Nat.Ico_zero_eq_range,rayUnit]
  norm_num

theorem realizable (ρ : DensityMatrix Pair) (B : ThermalBath)
    {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    (∃ f, FitsPrice f k (charge ρ)) ∧
    (∃ g, FitsPrice g k (fun n => (alone B (blockDist Prod.fst ρ) n).heat / B.kT)) := by
  constructor
  · let w := fun n : ℕ => (2/3:ℝ)^n * (shannonEntropy (blockDist Prod.fst ρ) / 3)
    have nn (n : ℕ) : 0 ≤ w n :=
      mul_nonneg (by positivity) (div_nonneg (shannonEntropy_nonneg _) (by norm_num))
    have sums : (fun n => ∑ i ∈ Finset.range n, w i) = charge ρ := by
      funext n
      induction n with
      | zero => simp [charge]
      | succ n ih =>
        rw [Finset.sum_range_succ,ih,charge,charge,pow_succ]
        unfold w
        ring
    exact ⟨_,sums ▸ interpolate w nn hk rayUnit⟩
  · have h := interpolate (fun _ => Real.log 9)
      (fun _ => Real.log_nonneg (by norm_num)) hk rayUnit
    refine ⟨response (q := fun _ => Real.log 9) (fun _ => Real.log_nonneg (by norm_num)),?_⟩
    simpa [isolated,mul_div_cancel_left₀ _ B.kT_pos.ne'] using h

#print axioms no_divergence
#print axioms interpolate
#print axioms realizable

end Pointer.Wave.Box.MixedPort.Compare

namespace Pointer.Wave.Box.MixedPort.Compare

open Filter Topology

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

def retained (p : ProbDist Bool) (g : Word n → Y) :=
  pushDist (fun z : Archive n => (g z.1,z.2)) (joint p n)

def lost (g : Word n → Y) :=
  shannonEntropy (ProbDist.uniform (Ω := Word n)) -
    shannonEntropy (pushDist g ProbDist.uniform)

theorem marginals (p : ProbDist Bool) (g : Word n → Y) :
    fstDist (retained p g) = pushDist g ProbDist.uniform ∧
    sndDist (retained p g) = ProbDist.uniform := by
  constructor
  · rw [← inputs p n,fstDist,retained,pushDist_pushDist,fstDist,pushDist_pushDist]
    rfl
  · rw [← outputs p n,sndDist,retained,pushDist_pushDist,sndDist]
    rfl

theorem bounds (p : ProbDist Bool) (g : Word n → Y) :
    lost g ≤ condEntropy (retained p g) ∧
    condEntropy (retained p g) ≤ lost g + shannonEntropy p := by
  have a := shannonEntropy_push_le Prod.snd (retained p g)
  change shannonEntropy (sndDist (retained p g)) ≤ _ at a
  have b : shannonEntropy (retained p g) ≤ shannonEntropy (joint p n) :=
    shannonEntropy_push_le _ _
  rw [(marginals p g).2,shannonEntropy_eq_add_condEntropy,(marginals p g).1] at a
  rw [shannonEntropy_eq_add_condEntropy,shannonEntropy_eq_add_condEntropy,
    (marginals p g).1,inputs,entropy] at b
  have h := mul_nonneg (by positivity : 0 ≤ (2/3:ℝ)^n) (shannonEntropy_nonneg p)
  unfold lost
  constructor <;> linarith

def clearWith (B : ThermalBath) (p : ProbDist Bool) (g : Word n → Y) :=
  tightProcess B (retained p g)
    ((pushDist g ProbDist.uniform).prod (ProbDist.pointMass (clear n)))

theorem clear_eq (B : ThermalBath) (p : ProbDist Bool) (g : Word n → Y) :
    (clearWith B p g).heat / B.kT = condEntropy (retained p g) := by
  simp only [clearWith,tightProcess,shannonEntropy_prod,shannonEntropy_pointMass,
    shannonEntropy_eq_add_condEntropy (retained p g),(marginals p g).1,mul_div_cancel_left₀ _ B.kT_pos.ne']
  ring

#print axioms marginals
#print axioms bounds
#print axioms clear_eq

/-- Bounded increasing inverse-scale velocity supplies arbitrarily late
points of bounded curvature, even if the acceleration has narrow spikes. -/
theorem late_sample (f : Profile) {k : Vec 4} (rayUnit : k 0 = 1)
    (mono : Monotone (inverseScale f).d1.1) {C : ℝ} (pos : 0 < C)
    (cap : ∀ t, 0 ≤ t → |(inverseScale f).d1.1 t| ≤ C)
    (base : (inverseScale f).1 0 ≤ C) (t : ℝ) (ht : 1 ≤ t) :
    ∃ s, t < s ∧ ricciSquare f (ray k s) ≤ (21*C^2)^2 + 3*(9*C^2)^2 := by
  let a := inverseScale f
  have lt : t < 2*t := by linarith
  have diff := a.d1.differentiable
  obtain ⟨s,hs,e⟩ := exists_deriv_eq_slope _ lt diff.continuous.continuousOn diff.differentiableOn
  have sp : 0 < s := by linarith [hs.1]
  have h : |a.d1.1 s| ≤ C := cap _ sp.le
  have v : a.d1.1 s ^ 2 ≤ C^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have scaleLe : a.1 s ≤ 3*C*t := by
    have d := a.differentiable
    obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope _ sp d.continuous.continuousOn d.differentiableOn
    have b : deriv a.1 x ≤ C := (le_abs_self _).trans (cap x hx.1.le)
    rw [eq,sub_zero,div_le_iff₀ sp] at b
    change a.1 0 ≤ C at base
    nlinarith [hs.2]
  have accel : a.d1.d1.1 s * t = a.d1.1 (2*t) - a.d1.1 t := by
    change deriv a.d1.1 s * t = _
    rw [e,show 2*t-t = t by ring,div_mul_cancel₀ _ (by linarith : t ≠ 0)]
  have nonneg : 0 ≤ a.d1.d1.1 s :=
    nonneg_of_mul_nonneg_left (accel.symm ▸ sub_nonneg.mpr (mono lt.le) :
      0 ≤ a.d1.d1.1 s * t) (by linarith)
  have upper : a.1 s * a.d1.d1.1 s ≤ 6*C^2 := by
    have u : a.d1.1 (2*t) - a.d1.1 t ≤ 2*C := by
      have u₁ := (abs_le.mp (cap (2*t) (by linarith))).2
      have u₂ := (abs_le.mp (cap t (by linarith))).1
      unfold a
      linarith
    calc
      _ ≤ 3*C*t * a.d1.d1.1 s := mul_le_mul_of_nonneg_right scaleLe nonneg
      _ = 3*C * (a.d1.1 (2*t) - a.d1.1 t) := by rw [← accel]; ring
      _ ≤ _ := by nlinarith
  have low : 0 ≤ a.1 s * a.d1.d1.1 s := mul_nonneg (Real.exp_pos _).le nonneg
  have b₁ : |3*a.d1.1 s^2-3*(a.1 s * a.d1.d1.1 s)| ≤ 21*C^2 :=
    abs_le.mpr (by constructor <;> linarith [sq_nonneg (a.d1.1 s)])
  have b₂ : |3*a.d1.1 s^2-a.1 s * a.d1.d1.1 s| ≤ 9*C^2 :=
    abs_le.mpr (by constructor <;> linarith [sq_nonneg (a.d1.1 s)])
  refine ⟨s,hs.1,?_⟩
  rw [square_formula f rayUnit]
  simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) b₁ 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b₂ 2) (by norm_num : (0:ℝ) ≤ 3))

#print axioms late_sample


theorem bounded_visits (v : ℝ → ℝ) (M : ℝ)
    (visits : ∀ t : ℝ, 1 ≤ t → ∃ s, t < s ∧ v s ≤ M) :
    ¬ Tendsto v atTop atTop := by
  intro big
  obtain ⟨u,hu⟩ := eventually_atTop.1 (big.eventually (eventually_gt_atTop M))
  obtain ⟨s,hs,z⟩ := visits (max 1 u) (le_max_left _ _)
  exact (not_lt_of_ge z) (hu s ((le_max_right 1 u).trans hs.le))

#print axioms bounded_visits

/-- For every smooth matched interpolation, divergence along the whole
ray requires unbounded growth of the sampled budget. -/
theorem geometric_iff (f : Profile) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1)
    (q : ℕ → ℝ) (fit : FitsPrice f k q) :
    Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ↔ Tendsto q atTop atTop := by
  refine ⟨fun big => ?_,fun h => (forced_endpoint f hk rayUnit q fit.1 h fit.2).2⟩
  have mono := speed_monotone f hk rayUnit fit.2
  let a := inverseScale f
  have grows (b : ℝ) : ∃ t, b ≤ a.d1.1 t := by
    by_contra! h
    let C := |a.1 0| + |a.d1.1 0| + |b| + 1
    have pos : 0 < C := by unfold C; positivity
    have base : a.1 0 ≤ C := by
      unfold C
      linarith only [le_abs_self (a.1 0),abs_nonneg (a.d1.1 0),abs_nonneg b]
    have cap (t : ℝ) (ht : 0 ≤ t) : |a.d1.1 t| ≤ C := by
      have l : a.d1.1 0 ≤ a.d1.1 t := mono ht
      unfold C
      rw [abs_le]
      constructor <;> linarith only [l,h t,neg_le_abs (a.d1.1 0),abs_nonneg (a.1 0),
        abs_nonneg (a.d1.1 0),abs_nonneg b,le_abs_self b]
    exact bounded_visits (fun s => ricciSquare f (ray k s)) _
      (late_sample f rayUnit mono pos cap base) big
  apply tendsto_atTop.2
  intro b
  obtain ⟨t,ht⟩ := grows (b + a.d1.1 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  have e := mono (show t ≤ (n:ℝ)+1 from hn.trans (le_add_of_nonneg_right zero_le_one))
  rw [matched_speed f hk rayUnit q fit.1] at e
  exact le_of_add_le_add_right (ht.trans e)

variable {R : ℕ → Type} [∀ m, Fintype (R m)] [∀ m, DecidableEq (R m)]

theorem threshold (B : ThermalBath) (ρ : DensityMatrix Pair) (g : ∀ m, Word m → R m)
    (f : Profile) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1)
    (fit : FitsPrice f k (fun m => (clearWith B (blockDist Prod.fst ρ) (g m)).heat / B.kT)) :
    Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ↔
      Tendsto (fun m => lost (g m)) atTop atTop := by
  rw [geometric_iff f hk rayUnit _ fit]
  simp only [clear_eq]
  let p := blockDist Prod.fst ρ
  constructor
  · intro h
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-shannonEntropy p) h)
    intro m
    change condEntropy (retained p (g m)) + -shannonEntropy p ≤ lost (g m)
    linarith [(bounds p (g m)).2]
  · exact tendsto_atTop_mono (fun m => (bounds p (g m)).1)

#print axioms geometric_iff
#print axioms threshold

end Pointer.Wave.Box.MixedPort.Compare

namespace Pointer.Wave.Box.MixedPort.Compare.Online

variable {n : ℕ}

def rest (x : Word (n+1)) : Word n := fun i => x i.succ

def project (z : Archive (n+1)) : LogBit × Archive n :=
  (z.1 0,rest z.1,rest z.2)

theorem tail_law (p : ProbDist Bool) (x : Word (n+1)) (v : Word n) :
    (∑ y : Word (n+1), if rest y = v then (given p x).prob y else 0) =
      (given p (rest x)).prob v := by
  rw [← Finset.sum_filter,← pushDist_prob]
  rw [given,pushDist_pushDist]
  rfl

theorem uniform_step (x : Word (n+1)) :
    ProbDist.uniform.prob x =
      ProbDist.uniform.prob (x 0) * ProbDist.uniform.prob (rest x) := by
  simp [ProbDist.uniform,Word,pow_succ,mul_comm]

theorem project_law (p : ProbDist Bool) (n : ℕ) :
    pushDist project (joint p (n+1)) = ProbDist.uniform.prod (joint p n) := by
  ext ⟨a,u,v⟩
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  have tail : rest (Fin.cons a u) = u := by funext j; simp [rest]
  have e (x : Word (n+1)) :
      (∑ y, if project (x,y) = (a,u,v) then (joint p (n+1)).prob (x,y) else 0) =
        if x = Fin.cons a u then
          ProbDist.uniform.prob x * (given p (rest x)).prob v else 0 := by
    have eq : x = Fin.cons a u ↔ x 0 = a ∧ rest x = u := by
      constructor
      · rintro rfl
        exact ⟨by simp,tail⟩
      · rintro ⟨rfl,rfl⟩
        funext j
        cases j using Fin.cases <;> simp [rest]
    simp only [eq]
    rw [← tail_law,Finset.mul_sum]
    simp only [project,Prod.mk.injEq,joint,mul_ite]
    by_cases h : x 0 = a <;> by_cases k : rest x = u <;> simp [h,k]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [uniform_step]
  simp [ProbDist.prod,joint,tail,mul_assoc]

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

def prior (g : Word n → Y) (z : Archive (n+1)) :=
  ((z.1 0,g (rest z.1)),rest z.2)

theorem prior_law (g : Word n → Y) (p : ProbDist Bool) :
    pushDist (prior g) (joint p (n+1)) =
      pushDist (fun z : LogBit × Y × Word n => ((z.1,z.2.1),z.2.2))
        (ProbDist.uniform.prod (retained p g)) := by
  rw [retained,← pushDist_prod_map_snd,← project_law,pushDist_pushDist,pushDist_pushDist]
  rfl

theorem prior_entropy (g : Word n → Y) (p : ProbDist Bool) :
    condEntropy (pushDist (prior g) (joint p (n+1))) = condEntropy (retained p g) := by
  rw [prior_law]
  let J := retained p g
  let f := fun z : LogBit × Y × Word n => ((z.1,z.2.1),z.2.2)
  have inj : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,h⟩
    simp [f]
    exact fun h k l => ⟨h,k,l⟩
  have e : fstDist (pushDist f (ProbDist.uniform.prod J)) =
      ProbDist.uniform.prod (fstDist J) := by
    rw [fstDist,fstDist,pushDist_pushDist,← pushDist_prod_map_snd]
    rfl
  have a := shannonEntropy_eq_add_condEntropy (pushDist f (ProbDist.uniform.prod J))
  rw [shannonEntropy_push_of_injective inj,e,shannonEntropy_prod,shannonEntropy_prod,
    shannonEntropy_eq_add_condEntropy J] at a
  rw [← add_assoc] at a
  exact (add_left_cancel a).symm

#print axioms tail_law
#print axioms uniform_step
#print axioms project_law
#print axioms prior_law
#print axioms prior_entropy


theorem step (p : ProbDist Bool) (g : Word n → Y) (h : Word (n+1) → Z)
    (u : LogBit × Y → Z) (update : ∀ x, h x = u (x 0,g (rest x))) :
    condEntropy (retained p g) ≤ condEntropy (retained p h) := by
  let J := retained p h
  let drop := fun z : Z × Word (n+1) => (z.1,rest z.2)
  have e : pushDist (fun z => (u z.1,z.2)) (pushDist (prior g) (joint p (n+1))) =
      pushDist drop J := by
    unfold J retained
    rw [pushDist_pushDist,pushDist_pushDist]
    congr 1
    funext z
    simp [prior,drop,update]
  have a := condEntropy_le_push (pushDist (prior g) (joint p (n+1))) u
  rw [prior_entropy,e] at a
  have b := shannonEntropy_push_le drop J
  have c : fstDist (pushDist drop J) = fstDist J := by
    rw [fstDist,pushDist_pushDist]
    rfl
  rw [shannonEntropy_eq_add_condEntropy,c,shannonEntropy_eq_add_condEntropy J] at b
  exact a.trans (le_of_add_le_add_left b)

variable {R : ℕ → Type} [∀ m, Fintype (R m)] [∀ m, DecidableEq (R m)]

def Streaming (g : ∀ m, Word m → R m) :=
  ∀ m, ∃ u : LogBit × R m → R (m+1), ∀ x, g (m+1) x = u (x 0,g m (rest x))

theorem monotone_price (B : ThermalBath) (p : ProbDist Bool) (g : ∀ m, Word m → R m)
    (online : Streaming g) :
    Monotone (fun m => (clearWith B p (g m)).heat / B.kT) := by
  apply monotone_nat_of_le_succ
  intro m
  obtain ⟨u,h⟩ := online m
  simp only [clear_eq]
  exact step p _ _ u h

theorem starts_zero (B : ThermalBath) (p : ProbDist Bool) (g : Word 0 → Y) :
    (clearWith B p g).heat / B.kT = 0 := by
  rw [clear_eq]
  apply le_antisymm _ (condEntropy_nonneg _)
  have h := condEntropy_le (retained p g)
  rw [(marginals p g).2,shannonEntropy_uniform] at h
  simpa [Word] using h

theorem realizes (B : ThermalBath) (p : ProbDist Bool) (g : ∀ m, Word m → R m)
    (online : Streaming g) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    ∃ f, FitsPrice f k (fun m => (clearWith B p (g m)).heat / B.kT) := by
  let q := fun m => (clearWith B p (g m)).heat / B.kT
  let w := fun m => q (m+1) - q m
  have nn (m : ℕ) : 0 ≤ w m := sub_nonneg.mpr (monotone_price B p g online (Nat.le_succ m))
  have sums : (fun m => ∑ i ∈ Finset.range m, w i) = q := by
    funext m
    induction m with
    | zero => exact (Finset.sum_range_zero w).trans (starts_zero B p (g 0)).symm
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold w; ring
  exact ⟨_,sums ▸ interpolate w nn hk rayUnit⟩

#print axioms step
#print axioms monotone_price
#print axioms starts_zero
#print axioms realizes


/-- The state type and update are fixed for the entire input stream. -/
def machine (initialState : Y) (u : LogBit × Y → Y) : ∀ m, Word m → Y
  | 0, _ => initialState
  | m+1, x => u (x 0,machine initialState u m (rest x))

open Filter Topology

theorem finite_loss (g : ∀ m, Word m → Y) :
    Tendsto (fun m => lost (g m)) atTop atTop := by
  have large : Tendsto (fun m : ℕ => (m:ℝ) * Real.log 9) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-Real.log (Fintype.card Y)) large)
  intro m
  have h : shannonEntropy (ProbDist.uniform (Ω := Word m)) = (m:ℝ) * Real.log 9 := by
    rw [shannonEntropy_uniform]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,show Fintype.card LogBit = 9 by decide,
      Nat.cast_pow,Real.log_pow]
    norm_num
  dsimp only [lost]
  rw [h,← sub_eq_add_neg]
  exact sub_le_sub_left (shannonEntropy_le_log_card _) _

theorem finite_endpoint (B : ThermalBath) (ρ : DensityMatrix Pair)
    (initialState : Y) (u : LogBit × Y → Y)
    {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    let q := fun m => (clearWith B (blockDist Prod.fst ρ) (machine initialState u m)).heat / B.kT
    (∃ f, FitsPrice f k q) ∧
    ∀ f, FitsPrice f k q →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  let g := machine initialState u
  have online : Streaming (R := fun _ => Y) g := fun _ => ⟨u,fun _ => rfl⟩
  refine ⟨realizes (R := fun _ => Y) B _ g online hk rayUnit,fun f fit => ?_⟩
  have big := (threshold (R := fun _ => Y) B ρ g f hk rayUnit fit).mpr (finite_loss g)
  exact forced_endpoint f hk rayUnit _ fit.1 ((geometric_iff f hk rayUnit _ fit).mp big) fit.2

#print axioms finite_loss
#print axioms finite_endpoint

end Pointer.Wave.Box.MixedPort.Compare.Online

namespace Pointer.Wave.Box.MixedPort.Compare.Online

open Filter Topology

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Difference from the cost of the same experiment with a known branch. -/
def excess (B : ThermalBath) (p : ProbDist Bool) (g : Word n → Y) :=
  ((clearWith B p g).heat - (clearWith B (ProbDist.pointMass false) g).heat) / B.kT

theorem known (B : ThermalBath) (b : Bool) (g : Word n → Y) :
    (clearWith B (ProbDist.pointMass b) g).heat / B.kT = lost g := by
  rw [clear_eq]
  have h := bounds (ProbDist.pointMass b) g
  rw [shannonEntropy_pointMass,add_zero] at h
  exact le_antisymm h.2 h.1

theorem difference (B : ThermalBath) (p : ProbDist Bool) (g : Word n → Y) :
    excess B p g = shannonEntropy (retained p g) -
      shannonEntropy (ProbDist.uniform (Ω := Word n)) := by
  rw [excess,sub_div,known,clear_eq,lost,shannonEntropy_eq_add_condEntropy,(marginals p g).1]
  ring

theorem ceiling (B : ThermalBath) (p : ProbDist Bool) (g : Word n → Y) :
    0 ≤ excess B p g ∧ excess B p g ≤ (1-(2/3:ℝ)^n) * shannonEntropy p := by
  constructor
  · rw [excess,sub_div,known,clear_eq]
    exact sub_nonneg.mpr (bounds p g).1
  · rw [difference,← entropy p n]
    have h : shannonEntropy (retained p g) ≤ shannonEntropy (joint p n) :=
      shannonEntropy_push_le _ _
    rw [shannonEntropy_eq_add_condEntropy (joint p n),inputs] at h
    linarith

/-- At the newest position where the two candidate words can differ, keep
just the first row. All three diagonal pairs have different first rows. -/
def update (z : LogBit × Cell) : Cell :=
  if z.1.1 = z.1.2 then z.1.1 else z.2

def tagWord := machine none update

theorem local_test : ∀ (a : LogBit) (u v : Cell),
    update (flip false a,u) = update (flip true a,v) ↔
      flip false a = flip true a ∧ u = v := by
  decide

theorem separates (x : Word n) :
    tagWord n (send x false) = tagWord n (send x true) ↔ silent x := by
  induction n with
  | zero => exact iff_of_true rfl (Subsingleton.elim _ _)
  | succ n ih =>
    change update (flip false (x 0),tagWord n (send (rest x) false)) =
      update (flip true (x 0),tagWord n (send (rest x) true)) ↔ _
    rw [local_test,ih]
    constructor
    · rintro ⟨a,b⟩
      funext j
      cases j using Fin.cases with
      | zero => exact a
      | succ j => exact congrFun b j
    · intro h
      exact ⟨congrFun h 0,funext fun j => congrFun h j.succ⟩

theorem support_word (p : ProbDist Bool) (x y : Word n)
    (h : 0 < (joint p n).prob (x,y)) : ∃ b, x = send y b := by
  by_contra! no
  have ne (b : Bool) : send x b ≠ y := by
    intro e
    apply no b
    rw [← e,undo]
  simp [joint,given,pushDist_prob,Finset.sum_filter,ne] at h

theorem recover_word (y : Word n) (b c : Bool)
    (h : tagWord n (send y b) = tagWord n (send y c)) : send y b = send y c := by
  cases b <;> cases c
  · rfl
  · exact (separates y).mp h
  · exact ((separates y).mp h.symm).symm
  · rfl

theorem preserve (p : ProbDist Bool) (n : ℕ) :
    shannonEntropy (retained p (tagWord n)) = shannonEntropy (joint p n) := by
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
  change (tagWord n x,y) = (tagWord n u,v) at e
  obtain ⟨a,rfl⟩ := Prod.mk.inj e
  obtain ⟨b,rfl⟩ := support_word p x y hx
  obtain ⟨c,rfl⟩ := support_word p u y hu
  rw [recover_word y b c a]

theorem full_signal (B : ThermalBath) (p : ProbDist Bool) (n : ℕ) :
    excess B p (tagWord n) = (1-(2/3:ℝ)^n) * shannonEntropy p := by
  rw [difference,preserve,shannonEntropy_eq_add_condEntropy,inputs,entropy]
  ring

#print axioms known
#print axioms difference
#print axioms ceiling
#print axioms local_test
#print axioms separates
#print axioms support_word
#print axioms recover_word
#print axioms preserve
#print axioms full_signal


theorem supported_pair (p : ProbDist Bool) (hp : ∀ b, 0 < p.prob b)
    (x : Word n) (b : Bool) : 0 < (joint p n).prob (x,send x b) := by
  apply mul_pos
  · simp only [ProbDist.uniform]
    positivity
  · exact (hp b).trans_le (le_pushDist_prob (send x) p b)

theorem triangle : ∀ a c : Cell, ∃ b d : Bool, flip b (a,a) = flip d (c,c) := by
  decide

theorem minimum_states (B : ThermalBath) (p : ProbDist Bool) (hp : ∀ b, 0 < p.prob b)
    (g : Word (n+1) → Y)
    (full : excess B p g = (1-(2/3:ℝ)^(n+1)) * shannonEntropy p) :
    3 ≤ Fintype.card Y := by
  rw [difference,← entropy p (n+1)] at full
  have eq : shannonEntropy (retained p g) = shannonEntropy (joint p (n+1)) := by
    rw [shannonEntropy_eq_add_condEntropy (joint p (n+1)),inputs]
    linarith
  unfold retained at eq
  have inj := (shannonEntropy_push_eq_iff_injOn _ _).mp eq
  let w : Cell → Word (n+1) := fun a _ => (a,a)
  have unique : Function.Injective (fun a => g (w a)) := by
    intro a c h
    obtain ⟨b,d,e⟩ := triangle a c
    have same : send (w a) b = send (w c) d := funext fun _ => e
    have z := inj (supported_pair p hp (w a) b) (supported_pair p hp (w c) d)
      (Prod.ext h same)
    exact congrArg (fun r : Archive (n+1) => (r.1 0).1) z
  rw [show 3 = Fintype.card Cell by decide]
  exact Fintype.card_le_of_injective _ unique

variable {R : ℕ → Type} [∀ m, Fintype (R m)] [∀ m, DecidableEq (R m)]

theorem excess_finite (B : ThermalBath) (p : ProbDist Bool) (g : ∀ m, Word m → R m)
    (f : Profile) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1)
    (fit : FitsPrice f k (fun m => excess B p (g m))) :
    ¬ Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  rw [geometric_iff f hk rayUnit _ fit]
  intro big
  obtain ⟨m,hm⟩ := (big.eventually (eventually_gt_atTop (shannonEntropy p))).exists
  have upper := (ceiling B p (g m)).2
  have a := mul_nonneg (by positivity : 0 ≤ (2/3:ℝ)^m) (shannonEntropy_nonneg p)
  change shannonEntropy p < excess B p (g m) at hm
  linarith

theorem contrast (B : ThermalBath) (ρ : DensityMatrix Pair)
    {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    let p := blockDist Prod.fst ρ
    ∃ f g, FitsPrice f k (fun m => (clearWith B p (tagWord m)).heat / B.kT) ∧
      FitsPrice g k (fun m => excess B p (tagWord m)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ∧
      ¬ Tendsto (fun t => ricciSquare g (ray k t)) atTop atTop := by
  obtain ⟨⟨f,h⟩,all⟩ := finite_endpoint B ρ none update hk rayUnit
  obtain ⟨g,e⟩ := (realizable ρ B hk rayUnit).1
  refine ⟨f,g,h,?_,(all f h).2,no_divergence ρ g hk rayUnit e⟩
  simp only [full_signal]
  exact e

#print axioms supported_pair
#print axioms triangle
#print axioms minimum_states
#print axioms excess_finite
#print axioms contrast

end Pointer.Wave.Box.MixedPort.Compare.Online

namespace Pointer.Wave.Box.MixedPort.Compare.Online

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Joint computational-basis readout of the probe sector and the available
archive. The unmeasured input density may have arbitrary coherences. -/
def observe (ρ : DensityMatrix Pair) (g : Word n → Y) :=
  pushDist (fun z : Pair × Archive n => (z.1.1,g z.2.1,z.2.2))
    (diagDist (experiment n ρ))

def liftWord (z : Word n × Pair) : Pair × Archive n :=
  (z.2,z.1,send z.1 z.2.1)

theorem basis_law (ρ : DensityMatrix Pair) (n : ℕ) :
    diagDist (experiment n ρ) =
      pushDist liftWord (ProbDist.uniform.prod (diagDist ρ)) := by
  ext ⟨i,x,y⟩
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single (x,i)]
  · simp only [diagDist,entry_word,liftWord,Prod.mk.injEq,ProbDist.prod]
    by_cases h : y = send x i.1
    · simp [h,Complex.mul_re,mul_comm]
    · simp [h,Ne.symm h]
  · rintro ⟨u,j⟩ _ h
    rw [ite_eq_right]
    intro e
    simp only [liftWord,Prod.mk.injEq] at e
    exact h (Prod.ext e.2.1 e.1)
  · simp

def report (g : Word n → Y) (z : Word n × Bool) :=
  (z.2,g z.1,send z.1 z.2)

theorem law (ρ : DensityMatrix Pair) (g : Word n → Y) :
    observe ρ g =
      pushDist (report g) (ProbDist.uniform.prod (blockDist Prod.fst ρ)) := by
  rw [observe,basis_law,pushDist_pushDist,blockDist_eq_pushDist,← pushDist_prod_map_snd,
    pushDist_pushDist]
  rfl

omit [Fintype Y] [DecidableEq Y] in
theorem injective (g : Word n → Y) : Function.Injective (report g) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  simp only [report,Prod.mk.injEq] at h
  obtain ⟨rfl,_,e⟩ := h
  have inv := congrArg (fun w => send w b) e
  simp only [undo] at inv
  exact Prod.ext inv rfl

theorem original (p : ProbDist Bool) (n : ℕ) :
    pushDist (fun z : Word n × Bool => (z.1,send z.1 z.2)) (ProbDist.uniform.prod p) =
      joint p n := by
  ext ⟨x,y⟩
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · simp [ProbDist.prod,joint,given,pushDist_prob,Finset.sum_filter,mul_add,mul_ite]
  · intro a _ h
    simp [h]
  · simp

theorem observed_marginals (ρ : DensityMatrix Pair) (g : Word n → Y) :
    fstDist (observe ρ g) = blockDist Prod.fst ρ ∧
    sndDist (observe ρ g) = retained (blockDist Prod.fst ρ) g := by
  rw [law]
  constructor
  · rw [fstDist,pushDist_pushDist]
    exact sndDist_prod _ _
  · rw [sndDist,pushDist_pushDist,retained,← original,pushDist_pushDist]
    rfl

theorem observed_information (B : ThermalBath) (ρ : DensityMatrix Pair) (g : Word n → Y) :
    mutualInfo (observe ρ g) = excess B (blockDist Prod.fst ρ) g := by
  have h := shannonEntropy_eq_add_condEntropy (observe ρ g)
  rw [(observed_marginals ρ g).1] at h
  have e : shannonEntropy (observe ρ g) =
      shannonEntropy (ProbDist.uniform (Ω := Word n)) + shannonEntropy (blockDist Prod.fst ρ) := by
    rw [law,shannonEntropy_push_of_injective (injective g),shannonEntropy_prod]
  rw [mutualInfo,(observed_marginals ρ g).2,difference]
  linarith

#print axioms basis_law
#print axioms law
#print axioms injective
#print axioms original
#print axioms observed_marginals
#print axioms observed_information


theorem decomposition (B : ThermalBath) (ρ : DensityMatrix Pair) (g : Word n → Y) :
    (clearWith B (blockDist Prod.fst ρ) g).heat / B.kT =
      lost g + mutualInfo (observe ρ g) := by
  rw [observed_information B,excess,sub_div,known]
  ring

theorem no_loss (g : Word n → Y) : lost g = 0 ↔ Function.Injective g := by
  rw [lost,sub_eq_zero,eq_comm,shannonEntropy_push_eq_iff_injOn]
  constructor
  · intro h x y e
    have pos (z : Word n) : 0 < ProbDist.uniform.prob z := by
      simp only [ProbDist.uniform]
      positivity
    exact h (pos x) (pos y) e
  · exact fun h => h.injOn

theorem tight_iff (B : ThermalBath) (ρ : DensityMatrix Pair) (g : Word n → Y) :
    (clearWith B (blockDist Prod.fst ρ) g).heat / B.kT =
      mutualInfo (observe ρ g) ↔ Function.Injective g := by
  rw [decomposition,← no_loss,add_eq_right]

theorem tag_information (ρ : DensityMatrix Pair) (n : ℕ) (B : ThermalBath) :
    mutualInfo (observe ρ (tagWord n)) =
      (withInput B (blockDist Prod.fst ρ) n).heat / B.kT := by
  rw [observed_information B,full_signal,normalized]
  rfl

variable {R : ℕ → Type} [∀ m, Fintype (R m)] [∀ m, DecidableEq (R m)]

theorem same_area_iff (B : ThermalBath) (ρ : DensityMatrix Pair) (g : ∀ m, Word m → R m)
    (f : Profile) (k : Vec 4)
    (fit : FitsPrice f k (fun m => (clearWith B (blockDist Prod.fst ρ) (g m)).heat / B.kT)) :
    FitsPrice f k (fun m => mutualInfo (observe ρ (g m))) ↔
      ∀ m, Function.Injective (g m) := by
  constructor
  · intro h m
    apply (tight_iff B ρ (g m)).mp
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((fit.1 m).symm.trans (h.1 m))
  · intro h
    exact ⟨fun m => (fit.1 m).trans
      (congrArg (fun x : ℝ => 2*x) ((tight_iff B ρ (g m)).mpr (h m))),fit.2⟩

#print axioms decomposition
#print axioms no_loss
#print axioms tight_iff
#print axioms tag_information
#print axioms same_area_iff

end Pointer.Wave.Box.MixedPort.Compare.Online

namespace Pointer.Wave.Box.MixedPort.Compare.Online

open Control
variable {n : ℕ}

def verdict (a : Cell) (y : Word n) : Cell :=
  if silent y then none else some (decide (tagWord n (send y true) = a))

theorem silent_send (x : Word n) (b : Bool) : silent (send x b) ↔ silent x := by
  have inv (c : Bool) : send (send x b) c = x ↔ send x b = send x c := by
    constructor <;> intro e
    · simpa only [undo] using congrArg (fun w => send w c) e
    · rw [e,undo]
  unfold silent
  cases b
  · rw [undo,eq_comm,inv]
  · rw [undo,inv,eq_comm]

theorem verdict_eq (x : Word n) (b : Bool) :
    verdict (tagWord n x) (send x b) = if silent x then none else some b := by
  by_cases h : silent x
  · simp [verdict,silent_send,h]
  · have ne := mt (separates (send x b)).mp (mt (silent_send x b).mp h)
    cases b
    · rw [undo] at ne
      simp [verdict,silent_send,h,Ne.symm ne]
    · simp [verdict,silent_send,h,undo]

/-- The measured label depends only on the compressed reference and output.
The probe index does not enter the test. -/
def test (z : Pair × Archive n) := verdict (tagWord n z.2.1) z.2.2

def instrument (ρ : DensityMatrix Pair) (n : ℕ) (a : Cell) : Op Pair :=
  let P := blockProj (test (n := n)) a
  trMem (P * (experiment n ρ).mat * P)

def sector (ρ : DensityMatrix Pair) (b : Bool) : Op Pair :=
  blockProj Prod.fst b * ρ.mat * blockProj Prod.fst b

def piece (ρ : DensityMatrix Pair) (x : Word n) (a : Cell) (i j : Pair) :=
  ∑ y : Word n, if verdict (tagWord n x) y = a then
    (experiment n ρ).mat (i,x,y) (j,x,y) else 0

theorem instrument_entry (ρ : DensityMatrix Pair) (n : ℕ) (a : Cell) (i j : Pair) :
    instrument ρ n a i j = ∑ x : Word n, piece ρ x a i j := by
  simp only [instrument,trMem,Fintype.sum_prod_type,piece,blockProj,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : verdict (tagWord n x) y = a <;> simp [test,h]

theorem piece_eq (ρ : DensityMatrix Pair) (x : Word n) (a : Cell) (i j : Pair) :
    piece ρ x a i j = if silent x then
      (if a = none then ρ.mat i j * (ProbDist.uniform.prob x : ℂ) else 0)
    else (if a = some i.1 ∧ i.1 = j.1 then ρ.mat i j * (ProbDist.uniform.prob x : ℂ)
      else 0) := by
  rw [piece,Finset.sum_eq_single (send x i.1)]
  · rw [verdict_eq,entry_word]
    by_cases h : silent x
    · have eq : send x i.1 = send x j.1 := by
        unfold silent at h
        cases i.1 <;> cases j.1 <;> simp [h]
      simp [h,eq,eq_comm]
    · have inj : Function.Injective (send x) := by
        unfold silent at h
        intro b c
        cases b <;> cases c <;> simp [h,Ne.symm h]
      simp only [h,ite_false,inj.eq_iff]
      split_ifs <;> first | rfl | grind only
  · intro y _ h
    simp [entry_word,h]
  · simp

#print axioms silent_send
#print axioms verdict_eq
#print axioms instrument_entry
#print axioms piece_eq


theorem weights (n : ℕ) (u v : ℂ) :
    (∑ x : Word n, if silent x then u * (ProbDist.uniform.prob x : ℂ)
      else v * (ProbDist.uniform.prob x : ℂ)) =
    (2/3:ℂ)^n * u + (1-(2/3:ℂ)^n) * v := by
  have e (x : Word n) :
      (if silent x then u * (ProbDist.uniform.prob x : ℂ) else v * (ProbDist.uniform.prob x : ℂ)) =
      (u-v) * (↑(if silent x then ProbDist.uniform.prob x else 0 : ℝ) : ℂ) +
        v * (ProbDist.uniform.prob x : ℂ) := by
    split <;> push_cast <;> ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.ofReal_sum,
    ← Finset.sum_filter,miss,ProbDist.sum_eq_one]
  push_cast
  ring

theorem inconclusive (ρ : DensityMatrix Pair) (n : ℕ) :
    instrument ρ n none = ((2/3:ℂ)^n) • ρ.mat := by
  ext i j
  rw [instrument_entry]
  simpa [piece_eq] using weights n (ρ.mat i j) 0

theorem conclusive (ρ : DensityMatrix Pair) (n : ℕ) (b : Bool) :
    instrument ρ n (some b) = (1-(2/3:ℂ)^n) • sector ρ b := by
  ext i j
  rw [instrument_entry]
  have e (x : Word n) : piece ρ x (some b) i j =
      if silent x then 0 * (ProbDist.uniform.prob x : ℂ)
      else sector ρ b i j * (ProbDist.uniform.prob x : ℂ) := by
    rw [piece_eq,sector,blockProj,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i.1 = b <;> by_cases k : j.1 = b <;>
      simp [h,k,eq_comm] <;> grind
  simp only [e,weights,Matrix.smul_apply,smul_eq_mul,mul_zero,zero_add]

theorem trace_result (ρ : DensityMatrix Pair) (n : ℕ) (a : Cell) :
    (instrument ρ n a).trace = ((blockDist test (experiment n ρ)).prob a : ℂ) := by
  rw [blockDist_prob_ofReal,trace_blockProj_mul_eq_sandwich]
  simp only [instrument,Matrix.trace,Matrix.diag_apply,trMem,Fintype.sum_prod_type]

theorem outcome_law (ρ : DensityMatrix Pair) (n : ℕ) :
    (blockDist test (experiment n ρ)).prob none = (2/3:ℝ)^n ∧
    ∀ b, (blockDist test (experiment n ρ)).prob (some b) =
      (1-(2/3:ℝ)^n) * (blockDist Prod.fst ρ).prob b := by
  constructor
  · apply Complex.ofReal_injective
    rw [← trace_result,inconclusive,Matrix.trace_smul,ρ.trace_eq_one,smul_eq_mul,mul_one]
    push_cast
    rfl
  · intro b
    apply Complex.ofReal_injective
    rw [← trace_result,conclusive,Matrix.trace_smul,smul_eq_mul,sector,
      ← trace_blockProj_mul_eq_sandwich,← blockDist_prob_ofReal]
    push_cast
    rfl

#print axioms weights
#print axioms inconclusive
#print axioms conclusive
#print axioms trace_result
#print axioms outcome_law


def accepted (ρ : DensityMatrix Pair) (n : ℕ) :=
  ∑ b : Bool, instrument ρ n (some b)

theorem accepted_eq (ρ : DensityMatrix Pair) (n : ℕ) :
    accepted ρ n = (1-(2/3:ℂ)^n) • average phase 2 ρ.mat := by
  simp only [accepted,conclusive,← Finset.smul_sum,dephase,pinch,sector]

theorem accepted_trace (ρ : DensityMatrix Pair) (n : ℕ) :
    (accepted ρ n).trace = 1-(2/3:ℂ)^n := by
  rw [accepted_eq,Matrix.trace_smul,dephase,pinch_trace,ρ.trace_eq_one,smul_eq_mul,mul_one]

theorem normalized_accept (ρ : DensityMatrix Pair) (hn : 0 < n) :
    (accepted ρ n).trace⁻¹ • accepted ρ n = average phase 2 ρ.mat := by
  have pos : 0 < 1-(2/3:ℝ)^n := sub_pos.mpr
    (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have nz : 1-(2/3:ℂ)^n ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr pos.ne')
  rw [accepted_trace,accepted_eq,inv_smul_smul₀ nz]

theorem retry (ρ : DensityMatrix Pair) (n : ℕ) :
    (instrument ρ n none).trace⁻¹ • instrument ρ n none = ρ.mat := by
  rw [inconclusive,Matrix.trace_smul,ρ.trace_eq_one,smul_eq_mul,mul_one,
    inv_smul_smul₀ (pow_ne_zero _ (by norm_num))]

theorem information_rate (ρ : DensityMatrix Pair) (n : ℕ) (B : ThermalBath) :
    mutualInfo (observe ρ (tagWord n)) =
      (accepted ρ n).trace.re * shannonEntropy (blockDist Prod.fst ρ) ∧
    excess B (blockDist Prod.fst ρ) (tagWord n) =
      (accepted ρ n).trace.re * shannonEntropy (blockDist Prod.fst ρ) := by
  have e : (accepted ρ n).trace = ((1-(2/3:ℝ)^n : ℝ) : ℂ) := by
    rw [accepted_trace]
    push_cast
    rfl
  rw [observed_information B,full_signal,e,Complex.ofReal_re]
  exact ⟨rfl,rfl⟩

#print axioms accepted_eq
#print axioms accepted_trace
#print axioms normalized_accept
#print axioms retry
#print axioms information_rate

end Pointer.Wave.Box.MixedPort.Compare.Online

namespace Pointer.Wave.Box.MixedPort.Compare.Online

open Control
open scoped ComplexOrder Kronecker

variable {n : ℕ}

def path (x : Word n) (b : Bool) : Archive n := (x,send x b)

/-- A single conclusive effect on the entire archive, with no restriction
to a diagonal measurement or to a particular reference compression. -/
structure Sound (E : Op (Archive n)) (b : Bool) : Prop where
  positive : E.PosSemidef
  bounded : (1-E).PosSemidef
  correct : ∀ x : Word n, E (path x (!b)) (path x (!b)) = 0

def chance (E : Op (Archive n)) (b : Bool) :=
  ∑ x : Word n, ProbDist.uniform.prob x * (E (path x b) (path x b)).re

def selectProbe (E : Op (Archive n)) (ρ : DensityMatrix Pair) :=
  trMem ((experiment n ρ).mat * ((1 : Op Pair) ⊗ₖ E))

theorem select_entry (E : Op (Archive n)) (ρ : DensityMatrix Pair) (i j : Pair) :
    selectProbe E ρ i j =
      ∑ x : Word n, (ρ.mat i j * (ProbDist.uniform.prob x : ℂ)) *
        E (path x j.1) (path x i.1) := by
  simp only [selectProbe,trMem,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,entry_word]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases j with ⟨b,c⟩
  cases b <;> cases c <;> simp [ite_mul,mul_ite,ite_and,path]

theorem zero_col {E : Op (Archive n)} (pos : E.PosSemidef) {x : Archive n}
    (h : E x x = 0) (y : Archive n) : E y x = 0 := by
  let v : Archive n → ℂ := Pi.single x 1
  have z : star v ⬝ᵥ (E *ᵥ v) = 0 := by
    simp [v,Matrix.mulVec_single,h]
  have e := congrFun (pos.dotProduct_mulVec_zero_iff.mp z) y
  simpa [v,Matrix.mulVec_single] using e

theorem projective {E : Op (Archive n)} {b : Bool} (h : Sound E b)
    (ρ : DensityMatrix Pair) :
    selectProbe E ρ = (chance E b : ℂ) • sector ρ b := by
  ext i j
  rw [select_entry,Matrix.smul_apply,smul_eq_mul,sector,blockProj,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  have off (x : Word n) (a : Bool) (ne : a ≠ b) : E (path x a) (path x a) = 0 := by
    rw [show a = !b by cases a <;> cases b <;> simp_all]
    exact h.correct x
  by_cases hi : i.1 = b
  · by_cases hj : j.1 = b
    · simp only [hi,hj,ite_true,one_mul,mul_one,chance,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e : ((E (path x b) (path x b)).re : ℂ) = E (path x b) (path x b) := by
        apply Complex.ext
        · simp
        · exact (Complex.nonneg_iff.mp (h.positive.diag_nonneg (i := path x b))).2
      rw [Complex.ofReal_mul,e]
      ring
    · simp only [hj,ite_false,mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      have z := zero_col h.positive (off x _ hj) (path x i.1)
      have e := congrArg star z
      rw [← Matrix.conjTranspose_apply,h.positive.isHermitian.eq,star_zero] at e
      rw [e,mul_zero]
  · simp only [hi,ite_false,zero_mul,mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [zero_col h.positive (off x _ hi),mul_zero]

theorem optimal_bound {E : Op (Archive n)} {b : Bool} (h : Sound E b) :
    chance E b ≤ 1 - (2/3:ℝ)^n := by
  rw [← miss,← ProbDist.sum_eq_one (ProbDist.uniform (Ω := Word n)),Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases s : silent x
  · have eq : path x b = path x (!b) := by
      unfold silent at s
      cases b <;> simp [path,s]
    rw [ite_eq_left s,sub_self,eq,h.correct]
    simp
  · have e := (Complex.nonneg_iff.mp (h.bounded.diag_nonneg (i := path x b))).1
    simp at e
    rw [ite_eq_right s,sub_zero]
    exact mul_le_of_le_one_right (ProbDist.nonneg _ x) e

#print axioms select_entry
#print axioms zero_col
#print axioms projective
#print axioms optimal_bound


def tagEffect (n : ℕ) (b : Bool) : Op (Archive n) :=
  blockProj (fun z => verdict (tagWord n z.1) z.2) (some b)

theorem tag_diag (x : Word n) (b c : Bool) :
    tagEffect n b (path x c) (path x c) =
      if ¬ silent x ∧ c = b then 1 else 0 := by
  simp only [tagEffect,blockProj_apply,path,verdict_eq,ite_true]
  by_cases h : silent x <;> simp [h]

theorem tag_sound (n : ℕ) (b : Bool) : Sound (tagEffect n b) b := by
  refine ⟨blockProj_posSemidef _ _,?_,fun x => ?_⟩
  · have eq : 1 - tagEffect n b = Matrix.diagonal (fun z : Archive n =>
        if verdict (tagWord n z.1) z.2 = some b then (0:ℂ) else 1) := by
      ext x y
      by_cases h : x = y
      · subst y
        simp [tagEffect]
        split <;> simp
      · simp [tagEffect,h]
    rw [eq]
    exact Matrix.posSemidef_diagonal_iff.mpr fun _ => by split <;> simp
  · rw [tag_diag]
    cases b <;> simp

theorem tag_optimal (n : ℕ) (b : Bool) :
    chance (tagEffect n b) b = 1 - (2/3:ℝ)^n := by
  rw [← miss,← ProbDist.sum_eq_one (ProbDist.uniform (Ω := Word n)),Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tag_diag]
  by_cases h : silent x <;> simp [h]

/-- Every optimal error-free effect gives the same unnormalized probe state.
The effect itself can vary on unused archive states. -/
theorem rigidity {E : Op (Archive n)} {b : Bool} (h : Sound E b)
    (best : ∀ F : Op (Archive n), Sound F b → chance F b ≤ chance E b) (ρ : DensityMatrix Pair) :
    selectProbe E ρ = instrument ρ n (some b) := by
  have e := best _ (tag_sound n b)
  rw [tag_optimal] at e
  rw [projective h,le_antisymm (optimal_bound h) e,conclusive]
  push_cast
  rfl

theorem forced_average (E : Bool → Op (Archive n)) (h : ∀ b, Sound (E b) b)
    (best : ∀ b (F : Op (Archive n)), Sound F b → chance F b ≤ chance (E b) b)
    (ρ : DensityMatrix Pair) (hn : 0 < n) :
    let M := ∑ b, selectProbe (E b) ρ
    M.trace⁻¹ • M = average phase 2 ρ.mat := by
  have e : (∑ b, selectProbe (E b) ρ) = accepted ρ n :=
    Finset.sum_congr rfl fun b _ => rigidity (h b) (best b) ρ
  dsimp only
  rw [e,normalized_accept ρ hn]

#print axioms tag_diag
#print axioms tag_sound
#print axioms tag_optimal
#print axioms rigidity
#print axioms forced_average


theorem tag_complete (n : ℕ) :
    (1 - ∑ b, tagEffect n b).PosSemidef := by
  let label := fun z : Archive n => verdict (tagWord n z.1) z.2
  have e := sum_blockProj label
  rw [Fintype.sum_option] at e
  have h : 1 - ∑ b, tagEffect n b = blockProj label none := by
    rw [← e]
    unfold tagEffect
    exact add_sub_cancel_right _ _
  rw [h]
  exact blockProj_posSemidef _ _

def admissible (E : Bool → Op (Archive n)) :=
  (∀ b, Sound (E b) b) ∧ (1 - ∑ b, E b).PosSemidef

def success (p : ProbDist Bool) (E : Bool → Op (Archive n)) :=
  ∑ b, p.prob b * chance (E b) b

theorem weighted (p : ProbDist Bool) (E : Bool → Op (Archive n)) (h : admissible E) :
    success p E ≤ 1 - (2/3:ℝ)^n := by
  calc
    _ ≤ ∑ b, p.prob b * (1-(2/3:ℝ)^n) := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (optimal_bound (h.1 b)) (p.nonneg b)
    _ = _ := by rw [← Finset.sum_mul,p.sum_eq_one,one_mul]

theorem weighted_average (p : ProbDist Bool) (hp : ∀ b, 0 < p.prob b)
    (E : Bool → Op (Archive n)) (h : admissible E)
    (best : ∀ F : Bool → Op (Archive n), admissible F → success p F ≤ success p E)
    (ρ : DensityMatrix Pair) (hn : 0 < n) :
    let M := ∑ b, selectProbe (E b) ρ
    M.trace⁻¹ • M = average phase 2 ρ.mat := by
  refine forced_average E h.1 ?_ ρ hn
  intro b F good
  refine (optimal_bound good).trans ?_
  by_contra! less
  have strict : success p E < success p (tagEffect n) := by
    apply Finset.sum_lt_sum
    · intro c _
      rw [tag_optimal]
      exact mul_le_mul_of_nonneg_left (optimal_bound (h.1 c)) (p.nonneg c)
    · refine ⟨b,Finset.mem_univ _,?_⟩
      rw [tag_optimal]
      exact mul_lt_mul_of_pos_left less (hp b)
  exact strict.not_ge (best _ ⟨tag_sound n,tag_complete n⟩)

#print axioms tag_complete
#print axioms weighted
#print axioms weighted_average

end Pointer.Wave.Box.MixedPort.Compare.Online

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat

open Control Filter Topology
open scoped ComplexOrder

variable {n : ℕ}

def clipSector (b : Bool) (M : Op Pair) := blockProj Prod.fst b * M * blockProj Prod.fst b

def hitMap (E : Bool → Op (Archive n)) (b : Bool) (M : Op Pair) :=
  (chance (E b) b : ℂ) • clipSector b M

/-- Unnormalized continuation after discarding a fresh inconclusive archive. -/
def again (E : Bool → Op (Archive n)) (M : Op Pair) :=
  damp ((2/3)^n) M - ∑ b, hitMap E b M

theorem hit_eq {E : Bool → Op (Archive n)} (h : admissible E) (b : Bool)
    (ρ : DensityMatrix Pair) : selectProbe (E b) ρ = hitMap E b ρ.mat :=
  projective (h.1 b) ρ

theorem again_eq {E : Bool → Op (Archive n)} (h : admissible E)
    (ρ : DensityMatrix Pair) :
    selectProbe (1 - ∑ b, E b) ρ = again E ρ.mat := by
  have one : selectProbe (1 : Op (Archive n)) ρ = damp ((2/3)^n) ρ.mat := by
    rw [← probe_state,selectProbe,Matrix.one_kronecker_one,Matrix.mul_one]
    rfl
  rw [again,← one]
  simp only [← hit_eq h,Fintype.sum_bool]
  ext i j
  simp only [select_entry,Matrix.sub_apply,Matrix.add_apply,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem clip_entry (b : Bool) (M : Op Pair) (i j : Pair) :
    clipSector b M i j = if i.1 = b ∧ j.1 = b then M i j else 0 := by
  rw [clipSector,blockProj,Matrix.mul_diagonal,Matrix.diagonal_mul]
  split_ifs <;> simp_all

theorem survival (E : Bool → Op (Archive n)) (b : Bool) (M : Op Pair) :
    clipSector b (again E M) = (1 - (chance (E b) b : ℂ)) • clipSector b M := by
  ext ⟨a,i⟩ ⟨c,j⟩
  cases a <;> cases c <;> cases b <;>
    simp [clip_entry,again,hitMap,damp] <;> ring

theorem calibration {E : Op (Archive n)} {b : Bool} (h : Sound E b) :
    ∃ t ∈ Set.Icc (0:ℝ) (Real.pi/2), Pointer.written t (false,true) = chance E b := by
  have pos : 0 ≤ chance E b := Finset.sum_nonneg fun x _ =>
    mul_nonneg (ProbDist.nonneg _ x) (Complex.nonneg_iff.mp
      (h.positive.diag_nonneg (i := path x b))).1
  have upper := (optimal_bound h).trans (sub_le_self _ (by positivity))
  have cont : Continuous (fun t => Pointer.written t (false,true)) := by
    simp only [Pointer.success,Pointer.residual,Pointer.stay,phaseAt]
    fun_prop
  apply intermediate_value_Icc (show (0:ℝ) ≤ Real.pi/2 by positivity) cont.continuousOn
  have e := (Pointer.faithful (Real.pi/2) (false,true)).mpr ⟨0,by simp⟩
  have z : Pointer.written 0 (false,true) = 0 := by
    rw [Pointer.success,Pointer.residual,Pointer.stay,phaseAt]
    norm_num
  rw [e,z]
  exact ⟨pos,upper⟩

#print axioms hit_eq
#print axioms again_eq
#print axioms clip_entry
#print axioms survival
#print axioms calibration


variable {depth : ℕ → ℕ} (E : ∀ i, Bool → Op (Archive (depth i)))

def efficiency (b : Bool) (i : ℕ) := chance (E i b) b

def pending (m : ℕ) (M : Op Pair) : ℕ → Op Pair
  | 0 => M
  | k+1 => again (E (k+m)) (pending m M k)

def firstHit (m k : ℕ) (M : Op Pair) (b : Bool) :=
  hitMap (E (k+m)) b (pending E m M k)

def collected (m k : ℕ) (M : Op Pair) (b : Bool) :=
  ∑ j ∈ Finset.range k, firstHit E m j M b

def remaining (b : Bool) (m k : ℕ) :=
  ∏ j ∈ Finset.range k, (1 - efficiency E b (j+m))

theorem pending_sector (b : Bool) (m k : ℕ) (M : Op Pair) :
    clipSector b (pending E m M k) = (remaining E b m k : ℂ) • clipSector b M := by
  induction k with
  | zero => simp [pending,remaining]
  | succ k ih =>
    rw [pending,survival,ih,smul_smul]
    simp only [remaining,Finset.prod_range_succ,efficiency,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    rw [mul_comm]

theorem collected_eq (m k : ℕ) (M : Op Pair) (b : Bool) :
    collected E m k M b = (1 - (remaining E b m k : ℂ)) • clipSector b M := by
  induction k with
  | zero => simp [collected,remaining]
  | succ k ih =>
    rw [collected,Finset.sum_range_succ]
    unfold collected at ih
    rw [ih,firstHit,hitMap,pending_sector,smul_smul,← add_smul]
    simp only [remaining,Finset.prod_range_succ,efficiency,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    congr 1
    ring

variable (valid : ∀ i, admissible (E i))

include valid in
theorem eventual (b : Bool) :
    (∀ m, Tendsto (remaining E b m) atTop (𝓝 0)) ↔ ¬ Summable (efficiency E b) := by
  choose t _ ht using fun i => calibration ((valid i).1 b)
  have rate : efficiency E b = fun i => Pointer.written (t i) (false,true) :=
    funext fun i => (ht i).symm
  have eq (m : ℕ) : remaining E b m = Pointer.factor t m := by
    funext k
    induction k with
    | zero => simp [remaining,Pointer.factor,Pointer.window]
    | succ k ih =>
      rw [Pointer.next_factor,← ih]
      simp only [remaining,Finset.prod_range_succ,rate,Pointer.success,sub_sub_cancel]
  simp only [eq,rate]
  exact Pointer.all_tails t (false,true)

include valid in
theorem convergence (active : ∀ b, ¬ Summable (efficiency E b)) (m : ℕ)
    (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun k => (∑ b, collected E m k ρ.mat b) i j) atTop
      (𝓝 (average phase 2 ρ.mat i j)) := by
  have per (b : Bool) : Tendsto (fun k => collected E m k ρ.mat b i j) atTop
      (𝓝 (clipSector b ρ.mat i j)) := by
    have z := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((eventual E valid b).mpr (active b)) m)
    simp only [collected_eq,Matrix.smul_apply,smul_eq_mul]
    simpa only [Function.comp_def,Complex.ofReal_zero,sub_zero,one_mul] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub z).mul_const (clipSector b ρ.mat i j)
  simp only [dephase,pinch,Fintype.sum_bool,Matrix.add_apply]
  exact (per true).add (per false)

#print axioms pending_sector
#print axioms collected_eq
#print axioms eventual
#print axioms convergence


theorem basis_entry (b : Bool) (m k : ℕ) :
    (∑ c, collected E m k (basisState (b,false)).mat c) (b,false) (b,false) =
      1 - (remaining E b m k : ℂ) := by
  cases b <;> simp [collected_eq,clip_entry,basisState,basisStateMat]

include valid in
theorem average_iff :
    (∀ m (ρ : DensityMatrix Pair) (i j : Pair),
      Tendsto (fun k => (∑ b, collected E m k ρ.mat b) i j) atTop
        (𝓝 (average phase 2 ρ.mat i j))) ↔
      ∀ b, ¬ Summable (efficiency E b) := by
  refine ⟨?_,convergence E valid⟩
  intro all b
  apply (eventual E valid b).mp
  intro m
  have t := all m (basisState (b,false)) (b,false) (b,false)
  simp only [basis_entry,dephase,pinch_apply,ite_true] at t
  have one : (basisState (b,false)).mat (b,false) (b,false) = 1 := by
    simp [basisState,basisStateMat]
  rw [one] at t
  have z := (tendsto_const_nhds (x := (1:ℂ))).sub t
  simpa only [Function.comp_def,sub_sub_cancel,sub_self,Complex.ofReal_re,Complex.zero_re]
    using Complex.continuous_re.continuousAt.tendsto.comp z

#print axioms basis_entry
#print axioms average_iff

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock

open Control Filter Topology
open scoped ComplexOrder

variable {n : ℕ}

local instance archiveEq (m : ℕ) : DecidableEq (Archive m) := inferInstance

def readTag (x : Archive n) := verdict (tagWord n x.1) x.2

def switch (z : Archive n × Cell) :=
  (z.1,Equiv.swap none (readTag z.1) z.2)

theorem twice_switch (n : ℕ) : Function.Involutive (switch (n := n)) := by
  intro z
  simp [switch]

def S (n : ℕ) : Op (Archive n × Cell) :=
  Matrix.of fun i j => if switch i = j then 1 else 0

theorem square (n : ℕ) : S n * S n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (switch i)]
  · simp [S,twice_switch n i,Matrix.one_apply]
  · intro j _ h
    simp [S,Ne.symm h]
  · simp

theorem herm (n : ℕ) : (1 - S n).IsHermitian := by
  apply Matrix.isHermitian_one.sub
  ext i j
  have e : switch j = i ↔ switch i = j := by
    constructor <;> intro h <;> rw [← h,twice_switch n]
  simp [S,Matrix.conjTranspose_apply,e]

def rotate (n : ℕ) (t : ℝ) := unitaryExp (herm n) t

theorem split_rotate (n : ℕ) (t : ℝ) :
    rotate n t = Pointer.stay t • (1 : Op (Archive n × Cell)) + Pointer.move t • S n := by
  have form : 1 - S n = ((1 : ℝ) : ℂ) • (1 : Op (Archive n × Cell)) +
      ((-1 : ℝ) : ℂ) • S n := by simp [sub_eq_add_neg]
  rw [rotate,involution_flow (square n) (herm n) form]
  norm_num [Pointer.stay,Pointer.move,phaseAt]

/-- Transition from a blank pointer to the conclusive label. -/
def transition (n : ℕ) (t : ℝ) (b : Bool) : Op (Archive n) :=
  Matrix.of fun x y => rotate n t (x,some b) (y,none)

theorem amplitude (n : ℕ) (t : ℝ) (b : Bool) :
    transition n t b = Pointer.move t • tagEffect n b := by
  ext x y
  have e : Equiv.swap none (readTag x) (some b) = none ↔ readTag x = some b := by
    constructor
    · intro h
      simpa [eq_comm] using congrArg (Equiv.swap none (readTag x)) h
    · intro h
      simp [h]
  simp only [transition,Matrix.of_apply,split_rotate,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,S,switch,Prod.mk.injEq,e,tagEffect,blockProj_apply,smul_eq_mul]
  unfold readTag
  split_ifs <;> simp
  all_goals grind only

def effect (n : ℕ) (t : ℝ) (b : Bool) := (transition n t b)ᴴ * transition n t b

def weight (t : ℝ) := Pointer.written t (false,true)

theorem interval (t : ℝ) : 0 ≤ weight t ∧ weight t ≤ 1 := by
  rw [weight,Pointer.success]
  constructor
  · rw [← Pointer.weights]
    exact Complex.normSq_nonneg _
  · exact sub_le_self _ (Complex.normSq_nonneg _)

theorem effect_eq (n : ℕ) (t : ℝ) (b : Bool) :
    effect n t b = (weight t : ℂ) • tagEffect n b := by
  rw [effect,amplitude,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    tagEffect,blockProj_conjTranspose,blockProj_mul_same,mul_comm (star _),Complex.star_def,
    Complex.mul_conj,Pointer.weights,weight,Pointer.success]

theorem chance_eq (n : ℕ) (t : ℝ) (b : Bool) :
    chance (effect n t b) b = weight t * (1-(2/3:ℝ)^n) := by
  rw [effect_eq,← tag_optimal n b,chance,chance,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.smul_apply,Complex.mul_re]
  ring

#print axioms twice_switch
#print axioms square
#print axioms herm
#print axioms split_rotate
#print axioms amplitude
#print axioms interval
#print axioms effect_eq
#print axioms chance_eq


theorem unused {M : Op (Archive n)} (h : (1-M).PosSemidef) (t : ℝ) :
    (1 - (weight t : ℂ) • M).PosSemidef := by
  have e : 1 - (weight t : ℂ) • M =
      (((1-weight t : ℝ) : ℂ) • (1 : Op (Archive n))) + (weight t : ℂ) • (1-M) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
    abel
  rw [e]
  exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (interval t).2))).add
    (h.smul (Complex.zero_le_real.mpr (interval t).1))

theorem valid (n : ℕ) (t : ℝ) : admissible (effect n t) := by
  constructor
  · intro b
    rw [effect_eq]
    have h := tag_sound n b
    refine ⟨h.positive.smul (Complex.zero_le_real.mpr (interval t).1),unused h.bounded t,?_⟩
    intro x
    rw [Matrix.smul_apply,h.correct,smul_zero]
  · simp only [effect_eq,← Finset.smul_sum]
    exact unused (tag_complete n) t

variable (times : ℕ → ℝ)

def series (n : ℕ) (i : ℕ) := effect n (times i)

def Registers (n : ℕ) :=
  ∀ m (ρ : DensityMatrix Pair) (i j : Pair),
    Tendsto (fun k => (∑ b, collected (series times n) m k ρ.mat b) i j) atTop
      (𝓝 (average phase 2 ρ.mat i j))

theorem criterion (hn : 0 < n) :
    Registers times n ↔ ¬ Summable (fun i => weight (times i)) := by
  rw [Registers,average_iff (series times n) (fun i => valid n (times i))]
  have pos : 0 < 1-(2/3:ℝ)^n := sub_pos.mpr
    (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have e (b : Bool) : efficiency (series times n) b =
      fun i => weight (times i) * (1-(2/3:ℝ)^n) := funext fun i => chance_eq n (times i) b
  simp only [e]
  constructor
  · intro h s
    exact h false (s.mul_right _)
  · intro h b s
    apply h
    simpa only [mul_div_cancel_right₀ _ pos.ne'] using s.div_const (1-(2/3:ℝ)^n)

theorem signal_geometry (hn : 0 < n) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    Registers times n ↔
      ∀ f, Pointer.Matches times f k →
        (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
        Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  rw [criterion times hn,Pointer.criterion times (false,true) hk rayUnit]
  rfl

#print axioms unused
#print axioms valid
#print axioms criterion
#print axioms signal_geometry


theorem blind (t : ℝ) : weight t = 0 ↔ phaseAt 2 t = 1 := by
  rw [weight,Pointer.success,← Pointer.weights,Complex.normSq_eq_zero,Pointer.move,
    div_eq_zero_iff,sub_eq_zero]
  norm_num [eq_comm]

theorem fixed_duration (hn : 0 < n) (t : ℝ) :
    Registers (fun _ => t) n ↔ phaseAt 2 t ≠ 1 := by
  rw [criterion _ hn,ne_eq,← blind]
  constructor
  · intro h e
    exact h (by simp [e])
  · intro ne s
    exact ne (tendsto_nhds_unique tendsto_const_nhds s.tendsto_atTop_zero)

#print axioms blind
#print axioms fixed_duration

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

open Filter Topology

variable (times : ℕ → ℝ) (n : ℕ)

def hazard (j : ℕ) := weight (times j) * (1-(2/3:ℝ)^n)
def live (k : ℕ) := remaining (series times n) false 0 k
def mass (j : ℕ) := live times n j * hazard times n j

theorem limits (j : ℕ) : 0 ≤ hazard times n j ∧ hazard times n j ≤ 1 := by
  have h := interval (times j)
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))),
    (mul_le_of_le_one_right h.1 (sub_le_self _ (by positivity))).trans h.2⟩

theorem symmetric (k : ℕ) (b : Bool) :
    remaining (series times n) b 0 k = live times n k := by
  simp only [live,remaining,efficiency,series,chance_eq]

theorem advance_live (k : ℕ) :
    live times n (k+1) = live times n k * (1-hazard times n k) := by
  simp only [live,remaining,Finset.prod_range_succ,efficiency,series,chance_eq,hazard,Nat.add_zero]

theorem alive (k : ℕ) : 0 ≤ live times n k ∧ live times n k ≤ 1 := by
  induction k with
  | zero => simp [live,remaining]
  | succ k ih =>
    rw [advance_live]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr (limits times n k).2),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (limits times n k).1)).trans ih.2⟩

theorem mass_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, mass times n j = 1 - live times n k := by
  induction k with
  | zero => simp [live,remaining]
  | succ k ih => rw [Finset.sum_range_succ,ih,advance_live,mass]; ring

/-- None denotes no detection up to the cutoff. A success stores its first
trial index and the measured sector, and stops the experiment. -/
def logLaw (p : ProbDist Bool) (k : ℕ) : ProbDist (Option (Fin k × Bool)) where
  prob
    | none => live times n k
    | some (j,b) => mass times n j * p.prob b
  nonneg x := by
    rcases x with _|⟨j,b⟩
    · exact (alive times n k).1
    · exact mul_nonneg (mul_nonneg (alive times n j).1 (limits times n j).1) (p.nonneg b)
  sum_eq_one := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,p.sum_eq_one,mul_one]
    rw [Fin.sum_univ_eq_sum_range (mass times n) k,mass_sum]
    ring

theorem hit_probability (ρ : DensityMatrix Pair) (k : ℕ) (j : Fin k) (b : Bool) :
    (logLaw times n (blockDist Prod.fst ρ) k).prob (some (j,b)) =
      (firstHit (series times n) 0 j ρ.mat b).trace.re := by
  rw [firstHit,hitMap,pending_sector,symmetric,smul_smul,Matrix.trace_smul,smul_eq_mul,
    clipSector,← trace_blockProj_mul_eq_sandwich,← blockDist_prob_ofReal]
  change mass times n j * _ = _
  rw [mass,mul_comm (live times n j),Nat.add_zero,series,chance_eq]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem pending_probability (ρ : DensityMatrix Pair) (k : ℕ) :
    (logLaw times n (blockDist Prod.fst ρ) k).prob none =
      (pending (series times n) 0 ρ.mat k).trace.re := by
  have diag (i : Pair) : pending (series times n) 0 ρ.mat k i i =
      (live times n k : ℂ) * ρ.mat i i := by
    have e := congrFun (congrFun (pending_sector (series times n) i.1 0 k ρ.mat) i) i
    simpa only [symmetric,clip_entry,ite_true,and_self,Matrix.smul_apply,smul_eq_mul] using e
  have tr : ∑ i, ρ.mat i i = 1 := ρ.trace_eq_one
  simp only [logLaw,Matrix.trace,Matrix.diag_apply,diag,← Finset.mul_sum,tr,mul_one,
    Complex.ofReal_re]

#print axioms limits
#print axioms symmetric
#print axioms advance_live
#print axioms alive
#print axioms mass_sum
#print axioms hit_probability
#print axioms pending_probability


def binary (r : ℝ) := Real.negMulLog r + Real.negMulLog (1-r)

def timing (j : ℕ) := live times n j * binary (hazard times n j)

def budget (p : ProbDist Bool) (k : ℕ) := shannonEntropy (logLaw times n p k)

theorem timing_nonneg (j : ℕ) : 0 ≤ timing times n j := by
  have h := limits times n j
  exact mul_nonneg (alive times n j).1 (add_nonneg (Real.negMulLog_nonneg h.1 h.2)
    (Real.negMulLog_nonneg (sub_nonneg.mpr h.2) (sub_le_self _ h.1)))

theorem time_entropy (k : ℕ) :
    Real.negMulLog (live times n k) + ∑ j ∈ Finset.range k, Real.negMulLog (mass times n j) =
      ∑ j ∈ Finset.range k, timing times n j := by
  induction k with
  | zero => simp [live,remaining]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,advance_live,mass,
      Real.negMulLog_mul,Real.negMulLog_mul,← ih,timing,binary]
    ring

theorem split_budget (p : ProbDist Bool) (k : ℕ) :
    budget times n p k = (∑ j ∈ Finset.range k, timing times n j) +
      (1-live times n k) * shannonEntropy p := by
  rw [budget,shannonEntropy,Fintype.sum_option,Fintype.sum_prod_type]
  have e (i : Fin k) :
      ∑ b, Real.negMulLog ((logLaw times n p k).prob (some (i,b))) =
        Real.negMulLog (mass times n i) + mass times n i * shannonEntropy p := by
    simp only [logLaw,Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,p.sum_eq_one,one_mul,shannonEntropy]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.negMulLog (mass times n j)) k,
    Fin.sum_univ_eq_sum_range (mass times n) k,mass_sum,← time_entropy]
  change Real.negMulLog (live times n k) + _ = _
  ring

def resetLog (B : ThermalBath) (p : ProbDist Bool) (k : ℕ) :=
  tightProcess B (logLaw times n p k) (ProbDist.pointMass none)

theorem reset_price (B : ThermalBath) (p : ProbDist Bool) (k : ℕ) :
    (resetLog times n B p k).heat / B.kT = budget times n p k := by
  simp [resetLog,tightProcess,shannonEntropy_pointMass,budget,
    mul_div_cancel_left₀ _ B.kT_pos.ne']

theorem matched (p : ProbDist Bool) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    ∃ f, FitsPrice f k (budget times n p) := by
  let w := fun j => timing times n j + mass times n j * shannonEntropy p
  have nn (j : ℕ) : 0 ≤ w j := add_nonneg (timing_nonneg times n j)
    (mul_nonneg (mul_nonneg (alive times n j).1 (limits times n j).1)
      (shannonEntropy_nonneg _))
  have eq : (fun m => ∑ j ∈ Finset.range m, w j) = budget times n p := by
    funext m
    simp only [w,Finset.sum_add_distrib,← Finset.sum_mul,mass_sum,split_budget]
  exact ⟨_,eq ▸ interpolate w nn hk rayUnit⟩

theorem endpoint_iff (p : ProbDist Bool) (f : Profile) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) (fit : FitsPrice f k (budget times n p)) :
    Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ↔
      ¬ Summable (timing times n) := by
  rw [geometric_iff f hk rayUnit _ fit,not_summable_iff_tendsto_nat_atTop_of_nonneg
    (timing_nonneg times n)]
  constructor
  · intro h
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-shannonEntropy p) h)
    intro m
    rw [split_budget]
    linarith [mul_nonneg (alive times n m).1 (shannonEntropy_nonneg p)]
  · apply tendsto_atTop_mono
    intro m
    rw [split_budget]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (alive times n m).2)
      (shannonEntropy_nonneg _))

#print axioms timing_nonneg
#print axioms time_entropy
#print axioms split_budget
#print axioms reset_price
#print axioms matched
#print axioms endpoint_iff


/-- For a fixed pulse the probability of still waiting is geometric. -/
theorem geometric (t : ℝ) (k : ℕ) :
    live (fun _ => t) n k = (1-hazard (fun _ => t) n 0)^k := by
  induction k with
  | zero => simp [live,remaining]
  | succ k ih => rw [advance_live,ih,pow_succ]; rfl

theorem series_finite (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    Summable (fun j : ℕ => (1-r)^j * binary r) := by
  rcases hr.1.eq_or_lt with z|pos
  · subst r
    simp [binary]
  · have h : 1-r < 1 := by linarith
    exact (summable_geometric_of_lt_one (sub_nonneg.mpr hr.2) h).mul_right (binary r)

#print axioms series_finite

theorem finite_time (t : ℝ) : Summable (timing (fun _ => t) n) := by
  have eq : timing (fun _ => t) n = fun j =>
      (1-hazard (fun _ => t) n 0)^j * binary (hazard (fun _ => t) n 0) := by
    funext j
    rw [timing,geometric]
    rfl
  rw [eq]
  exact series_finite _ (limits (fun _ => t) n 0)

theorem fixed_contrast (p : ProbDist Bool) (t : ℝ) (hn : 0 < n)
    (visible : phaseAt 2 t ≠ 1) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    Registers (fun _ => t) n ∧
    (∀ f, Pointer.Matches (fun _ => t) f k →
      Tendsto (fun s => ricciSquare f (ray k s)) atTop atTop) ∧
    (∃ g, FitsPrice g k (budget (fun _ => t) n p)) ∧
    ∀ g, FitsPrice g k (budget (fun _ => t) n p) →
      ¬ Tendsto (fun s => ricciSquare g (ray k s)) atTop atTop := by
  have reg := (fixed_duration hn t).mpr visible
  refine ⟨reg,fun f hf => ((signal_geometry _ hn hk rayUnit).mp reg f hf).2,
    matched _ n p hk rayUnit,fun g hg large => ?_⟩
  exact ((endpoint_iff _ n p g hk rayUnit hg).mp large) (finite_time n t)

#print axioms geometric
#print axioms finite_time
#print axioms fixed_contrast

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Slow

open Filter Topology

/-- The schedule depends on the calculated survival probability, not on
knowledge of the branch or on measurements of an ensemble. -/
def target (s : ℝ) := Real.exp (-(1/s))

theorem duration (s : ℝ) (hs : 0 ≤ s) :
    ∃ t ∈ Set.Icc (0:ℝ) (Real.pi/2), weight t = target s := by
  have cont : Continuous weight := by
    unfold weight
    simp only [Pointer.success,Pointer.residual,Pointer.stay,phaseAt]
    fun_prop
  apply intermediate_value_Icc (show (0:ℝ) ≤ Real.pi/2 by positivity) cont.continuousOn
  have e : weight (Real.pi/2) = 1 :=
    (Pointer.faithful (Real.pi/2) (false,true)).mpr ⟨0,by simp⟩
  have z : weight 0 = 0 := by
    rw [weight,Pointer.success,Pointer.residual,Pointer.stay,phaseAt]
    norm_num
  rw [e,z]
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

variable (n : ℕ)

def reach := 1 - (2/3:ℝ)^n

theorem reach_bounds : 0 ≤ reach n ∧ reach n < 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),sub_lt_self _ (by positivity)⟩

def forecast : ℕ → ℝ
  | 0 => 1
  | j+1 => forecast j * (1-target (forecast j) * reach n)

theorem forecast_pos (j : ℕ) : 0 < forecast n j := by
  induction j with
  | zero => simp [forecast]
  | succ j ih =>
    have h : target (forecast n j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [forecast]
    exact mul_pos ih (sub_pos.mpr
      ((mul_le_of_le_one_left (reach_bounds n).1 h).trans_lt (reach_bounds n).2))

def times (j : ℕ) := (duration (forecast n j) (forecast_pos n j).le).choose

theorem scheduled (j : ℕ) :
    times n j ∈ Set.Icc (0:ℝ) (Real.pi/2) ∧ weight (times n j) = target (forecast n j) :=
  (duration (forecast n j) (forecast_pos n j).le).choose_spec

theorem realized (j : ℕ) : live (times n) n j = forecast n j := by
  induction j with
  | zero => simp [live,remaining,forecast]
  | succ j ih => rw [advance_live,ih,hazard,(scheduled n j).2]; rfl

theorem tail_bound (m k : ℕ) :
    forecast n m * (1 - ∑ j ∈ Finset.range k, weight (times n (j+m))) ≤
      forecast n (k+m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,show k.succ+m = (k+m)+1 by omega]
    have w := (interval (times n (k+m))).1
    have le : weight (times n (k+m)) * reach n ≤ weight (times n (k+m)) :=
      mul_le_of_le_one_right w (reach_bounds n).2.le
    have a := mul_le_mul_of_nonneg_right ih
      (sub_nonneg.mpr (interval (times n (k+m))).2)
    have b := mul_le_mul_of_nonneg_left (sub_le_sub_left le 1) (forecast_pos n (k+m)).le
    have c := mul_nonneg (mul_nonneg (forecast_pos n m).le w)
      (Finset.sum_nonneg (s := Finset.range k)
        (f := fun j => weight (times n (j+m))) fun j _ => (interval _).1)
    rw [show forecast n (k+m+1) =
      forecast n (k+m) * (1-weight (times n (k+m)) * reach n) by
        rw [(scheduled n (k+m)).2]; rfl]
    linarith only [a,b,c]

#print axioms duration
#print axioms reach_bounds
#print axioms forecast_pos
#print axioms scheduled
#print axioms realized
#print axioms tail_bound


theorem persistent_aux (w f : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i) (fp : ∀ i, 0 < f i)
    (tail : ∀ m k, f m * (1 - ∑ j ∈ Finset.range k, w (j+m)) ≤ f (k+m))
    (spec : ∀ i, w i = target (f i)) : ¬ Summable w := by
  intro hs
  obtain ⟨m,hm⟩ := ((tendsto_sum_nat_add w).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  change (∑' j, w (j+m)) < 1/2 at hm
  have pos := fp m
  have threshold : 0 < target (f m / 2) := Real.exp_pos _
  have small := (summable_nat_add_iff (f := w) m).mpr hs
  obtain ⟨k,hk⟩ := (small.tendsto_atTop_zero.eventually (gt_mem_nhds threshold)).exists
  have le := small.sum_le_tsum (Finset.range k) (fun i _ => nn (i+m))
  have lower : f m / 2 ≤ f (k+m) := by
    refine le_trans ?_ (tail m k)
    have h := le.trans hm.le
    change (∑ i ∈ Finset.range k, w ((i+m))) ≤ 1/2 at h
    linarith only [mul_le_mul_of_nonneg_left h pos.le]
  change w ((k+m)) < target (f m / 2) at hk
  rw [spec (k+m)] at hk
  exact hk.not_ge (Real.exp_le_exp.mpr
    (neg_le_neg (one_div_le_one_div_of_le (by positivity) lower)))

#print axioms persistent_aux

theorem persistent : ¬ Summable (fun j => weight (times n j)) :=
  persistent_aux _ (forecast n) (fun j => (interval (times n j)).1) (forecast_pos n)
    (tail_bound n) (fun j => (scheduled n j).2)

theorem registers (hn : 0 < n) : Registers (times n) n :=
  (criterion _ hn).mpr (persistent n)

theorem eventual_hit (hn : 0 < n) :
    Tendsto (live (times n) n) atTop (𝓝 0) := by
  have validAll : ∀ i, admissible (series (times n) n i) := fun i => valid _ _
  have e := (average_iff _ validAll).mp (registers n hn) false
  exact (eventual _ validAll false).mpr e 0

theorem weak_limit (hn : 0 < n) :
    Tendsto (fun j => weight (times n j)) atTop (𝓝 0) := by
  have h : Tendsto (forecast n) atTop (𝓝 0) := by
    simpa only [funext (realized n)] using eventual_hit n hn
  have right : Tendsto (forecast n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
      (Filter.Eventually.of_forall (forecast_pos n))
  simp only [fun j => (scheduled n j).2,target,one_div]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp right))

theorem entropy_aux (s r : ℝ) (sp : 0 < s) (rlim : 0 ≤ r ∧ r ≤ 1) (le : r ≤ target s) :
    r ≤ s * binary r := by
  rcases rlim.1.eq_or_lt with z|rp
  · have eq : r = 0 := z.symm
    simp [eq,binary]
  have logle : Real.log r ≤ -(1/s) := (Real.log_le_log rp le).trans_eq (Real.log_exp _)
  have second := Real.negMulLog_nonneg (sub_nonneg.mpr rlim.2) (sub_le_self _ rlim.1)
  calc
    r = s * (-(r * (-(1/s)))) := by field_simp
    _ ≤ s * Real.negMulLog r := by
      rw [Real.negMulLog]
      apply mul_le_mul_of_nonneg_left _ sp.le
      linarith only [mul_le_mul_of_nonneg_left logle rp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right second) sp.le

#print axioms entropy_aux

theorem entropy_floor (j : ℕ) :
    hazard (times n) n j ≤ timing (times n) n j := by
  let s := forecast n j
  let r := hazard (times n) n j
  have sp : 0 < s := forecast_pos n j
  have rlim := limits (times n) n j
  have le : r ≤ target s := by
    unfold r hazard
    rw [(scheduled n j).2]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (reach_bounds n).2.le
  rw [timing,realized]
  change r ≤ s * binary r
  exact entropy_aux s r sp rlim le

#print axioms persistent
#print axioms registers
#print axioms eventual_hit
#print axioms weak_limit
#print axioms entropy_floor


theorem infinite_timing (hn : 0 < n) : ¬ Summable (timing (times n) n) := by
  intro small
  have h := Summable.of_nonneg_of_le (fun j => (limits (times n) n j).1)
    (entropy_floor n) small
  have pos : 0 < reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  apply persistent n
  change Summable (fun j => weight (times n j) * reach n) at h
  exact (h.div_const (reach n)).congr (fun j => mul_div_cancel_right₀ _ pos.ne')

theorem divergence (hn : 0 < n) (p : ProbDist Bool) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) :
    (∃ f, FitsPrice f k (budget (times n) n p)) ∧
    ∀ f, FitsPrice f k (budget (times n) n p) →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  refine ⟨matched _ n p hk rayUnit,fun f fit => ?_⟩
  have big := (endpoint_iff _ n p f hk rayUnit fit).mpr (infinite_timing n hn)
  exact forced_endpoint f hk rayUnit _ fit.1 ((geometric_iff f hk rayUnit _ fit).mp big) fit.2

#print axioms infinite_timing
#print axioms divergence

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Slow

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

open Filter Topology

variable (times : ℕ → ℝ) (n : ℕ)

/-- The successful pulse's conditional surprise, weighted by its first-hit mass.
Zero hazards contribute zero by the real logarithm convention. -/
def surprise (j : ℕ) := mass times n j * (-Real.log (hazard times n j))

theorem mass_summable : Summable (mass times n) := by
  apply summable_of_sum_range_le (c := 1)
  · intro j
    exact mul_nonneg (alive times n j).1 (limits times n j).1
  · intro k
    rw [mass_sum]
    exact sub_le_self _ (alive times n k).1

theorem surprise_bounds (j : ℕ) :
    0 ≤ surprise times n j ∧ surprise times n j ≤ timing times n j ∧
    timing times n j ≤ surprise times n j + mass times n j := by
  have a := (alive times n j).1
  have h := limits times n j
  have b := sub_nonneg.mpr h.2
  have eq : surprise times n j = live times n j * Real.negMulLog (hazard times n j) := by
    unfold surprise mass Real.negMulLog
    ring
  rw [eq,timing,binary,mul_add]
  refine ⟨mul_nonneg a (Real.negMulLog_nonneg h.1 h.2),
    le_add_of_nonneg_right (mul_nonneg a (Real.negMulLog_nonneg b (sub_le_self _ h.1))),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ a)⟩
  simpa only [sub_sub_cancel] using Real.negMulLog_le_one_sub_self b

/-- All the failed trials together contribute at most one nat in expectation. -/
theorem surprise_iff : Summable (timing times n) ↔ Summable (surprise times n) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun j => (surprise_bounds times n j).1)
      (fun j => (surprise_bounds times n j).2.1)
  · intro h
    exact Summable.of_nonneg_of_le (timing_nonneg times n)
      (fun j => (surprise_bounds times n j).2.2) (h.add (mass_summable times n))

theorem bounded_surprise (C : ℝ)
    (bound : ∀ j, -Real.log (hazard times n j) ≤ C) :
    Summable (timing times n) := by
  apply (surprise_iff times n).mpr
  exact Summable.of_nonneg_of_le (fun j => (surprise_bounds times n j).1)
    (fun j => mul_le_mul_of_nonneg_left (bound j)
      (mul_nonneg (alive times n j).1 (limits times n j).1))
    ((mass_summable times n).mul_right C)

theorem log_bound {x ε : ℝ} (pos : 0 < ε) (nn : 0 ≤ x) (h : 0 < x → ε ≤ x) :
    -Real.log x ≤ max 0 (-Real.log ε) := by
  rcases nn.eq_or_lt with z|p
  · rw [← z,Real.log_zero,neg_zero]
    exact le_max_left _ _
  exact le_trans (neg_le_neg (Real.log_le_log pos (h p))) (le_max_right _ _)

#print axioms log_bound

theorem small_positive {r : ℕ → ℝ} (nn : ∀ j, 0 ≤ r j)
    (unbounded : ∀ C : ℝ, ¬ (∀ j, -Real.log (r j) ≤ C)) (ε : ℝ) (pos : 0 < ε) :
    ∃ j, 0 < r j ∧ r j < ε := by
  by_contra absent
  apply unbounded (max 0 (-Real.log ε))
  intro j
  exact log_bound pos (nn j) (fun p => le_of_not_gt (fun lt => absent ⟨j,p,lt⟩))

#print axioms small_positive

theorem weak_hits (big : ¬ Summable (timing times n)) (ε : ℝ) (pos : 0 < ε) :
    ∃ j, 0 < hazard times n j ∧ hazard times n j < ε :=
  small_positive (r := hazard times n) (fun j => (limits times n j).1)
    (fun C h => big (bounded_surprise times n C h)) ε pos

/-- Even arbitrary state updates cannot evade the finite output restriction. -/
theorem finite_control {X : Type*} [Finite X] (read : X → ℝ) (state : ℕ → X)
    (outputs : ∀ j, times j = read (state j)) : Summable (timing times n) := by
  let cost := fun x => -Real.log (weight (read x) * (1-(2/3:ℝ)^n))
  obtain ⟨C,hC⟩ := (Set.finite_range cost).bddAbove
  apply bounded_surprise times n C
  intro j
  rw [hazard,outputs]
  exact hC (Set.mem_range_self (f := cost) (state j))

theorem autonomous_limit {X : Type*} [Finite X] (read : X → ℝ) (miss : X → X)
    (initial : X) (p : ProbDist Bool) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1)
    (f : Profile) (fit : FitsPrice f k (budget (fun j => read (miss^[j] initial)) n p)) :
    ¬ Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  intro h
  exact (endpoint_iff _ n p f hk rayUnit fit).mp h
    (finite_control _ n read (fun j => miss^[j] initial) (fun _ => rfl))

theorem slow_requires_infinite (hn : 0 < n) {X : Type*} (read : X → ℝ) (state : ℕ → X)
    (outputs : ∀ j, Slow.times n j = read (state j)) : Infinite X := by
  exact ⟨fun fin => by
    let _ := fin
    exact Slow.infinite_timing n hn (finite_control _ n read state outputs)⟩

/-- A single exact real register suffices. It is updated only on a miss. -/
def update (s : ℝ) := s * (1-Slow.target s * Slow.reach n)

def pulse (s : ℝ) := if h : 0 ≤ s then (Slow.duration s h).choose else 0

theorem trajectory (j : ℕ) : (update n)^[j] 1 = Slow.forecast n j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,Slow.forecast,update]

theorem autonomous_pulse (j : ℕ) : Slow.times n j = pulse ((update n)^[j] 1) := by
  rw [trajectory,pulse,dite_eq_left (Slow.forecast_pos n j).le]
  rfl

theorem infinite_orbit (hn : 0 < n) :
    (Set.range (fun j : ℕ => (update n)^[j] 1)).Infinite := by
  intro fin
  let state := fun j : ℕ => (update n)^[j] 1
  let _ : Finite (Set.range state) := fin.to_subtype
  exact (slow_requires_infinite n hn (fun x : Set.range state => pulse x.val)
    (fun j => ⟨state j,Set.mem_range_self j⟩) (autonomous_pulse n)).not_finite inferInstance

#print axioms trajectory
#print axioms autonomous_pulse
#print axioms infinite_orbit
#print axioms mass_summable
#print axioms surprise_bounds
#print axioms surprise_iff
#print axioms bounded_surprise
#print axioms weak_hits
#print axioms finite_control
#print axioms autonomous_limit
#print axioms slow_requires_infinite

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

open Filter Topology

variable (n : ℕ)

theorem update_bounds {s : ℝ} (hs : 0 < s) :
    s * (1-Slow.reach n) ≤ update n s ∧ update n s ≤ s := by
  have r := Slow.reach_bounds n
  have t : Slow.target s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_left r.1 t) _) hs.le,
    mul_le_of_le_one_right hs.le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le r.1))⟩

theorem update_pos {s : ℝ} (hs : 0 < s) : 0 < update n s :=
  lt_of_lt_of_le (mul_pos hs (sub_pos.mpr (Slow.reach_bounds n).2)) (update_bounds n hs).1

theorem update_lt (hn : 0 < n) {s : ℝ} (hs : 0 < s) : update n s < s := by
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  exact mul_lt_of_lt_one_right hs (sub_lt_self _ (mul_pos (Real.exp_pos _) r))

theorem update_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (update n) (1-Slow.reach n * ((1/s+1) * Slow.target s)) s := by
  have d := hasDerivAt_id' s
  have a := (((hasDerivAt_const s (1:ℝ)).div d hs.ne').neg.exp).mul_const (Slow.reach n)
  have b := d.mul ((hasDerivAt_const s (1:ℝ)).sub a)
  unfold update Slow.target
  convert b using 1
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.div_apply]
  field_simp
  ring

theorem update_cont : ContinuousOn (update n) (Set.Ioi 0) :=
  fun _ hs => (update_deriv n hs).continuousAt.continuousWithinAt

theorem update_strict : StrictMonoOn (update n) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (update_cont n)
  rw [isOpen_Ioi.interior_eq]
  intro s hs
  rw [(update_deriv n hs).deriv]
  have bound : (1/s+1) * Slow.target s ≤ 1 := by
    unfold Slow.target
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact Real.add_one_le_exp _
  exact sub_pos.mpr ((mul_le_of_le_one_right (Slow.reach_bounds n).1 bound).trans_lt
    (Slow.reach_bounds n).2)

/-- Positive register values extend the survival register beyond the probability domain. -/
def stepPos (s : Set.Ioi (0:ℝ)) : Set.Ioi (0:ℝ) :=
  ⟨update n s.val,update_pos n s.property⟩

theorem reversible_step : Function.Bijective (stepPos n) := by
  refine ⟨fun x y h => Subtype.ext ((update_strict n).injOn x.property y.property
    (congrArg Subtype.val h)),?_⟩
  intro y
  have hy : 0 < y.val := y.property
  have hp := sub_pos.mpr (Slow.reach_bounds n).2
  let z := y.val / (1-Slow.reach n)
  have yz : y.val ≤ z := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right hy.le (sub_le_self _ (Slow.reach_bounds n).1))
  have hi : y.val ≤ update n z := by
    have e := (update_bounds n (hy.trans_le yz)).1
    unfold z at e
    rw [div_mul_cancel₀ _ hp.ne'] at e
    exact e
  have sub : Set.Icc y.val z ⊆ Set.Ioi (0:ℝ) := fun _ h => hy.trans_le h.1
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc yz ((update_cont n).mono sub)
    (show y.val ∈ Set.Icc (update n y.val) (update n z) from ⟨(update_bounds n hy).2,hi⟩)
  exact ⟨⟨x,sub hx⟩,Subtype.ext he⟩

def stepProb (s : Set.Ioc (0:ℝ) 1) : Set.Ioc (0:ℝ) 1 :=
  ⟨update n s.val,update_pos n s.property.1,((update_bounds n s.property.1).2.trans s.property.2)⟩

theorem probability_arrow (hn : 0 < n) :
    Function.Injective (stepProb n) ∧ ¬ Function.Surjective (stepProb n) := by
  refine ⟨fun x y h => Subtype.ext ((update_strict n).injOn x.property.1 y.property.1
    (congrArg Subtype.val h)),?_⟩
  intro sur
  obtain ⟨x,h⟩ := sur ⟨1,zero_lt_one,le_rfl⟩
  exact ((update_lt n hn x.property.1).trans_le x.property.2).ne (congrArg Subtype.val h)

def reversible : Equiv.Perm (Set.Ioi (0:ℝ)) :=
  Equiv.ofBijective (stepPos n) (reversible_step n)

def back (j : ℕ) := ((reversible n).symm^[j]) ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

theorem undo (j : ℕ) : update n (back n (j+1)).val = (back n j).val := by
  unfold back
  rw [Function.iterate_succ_apply']
  exact congrArg Subtype.val ((reversible n).apply_symm_apply _)

theorem back_bound (j : ℕ) : 1 ≤ (back n j).val := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← undo n j] at ih
    exact ih.trans (update_bounds n (back n (j+1)).property).2

def reverseTimes (j : ℕ) := pulse (back n j).val

theorem reverse_weight (j : ℕ) : Slow.target 1 ≤ weight (reverseTimes n j) := by
  have hp : 0 ≤ (back n j).val := zero_le_one.trans (back_bound n j)
  rw [reverseTimes,pulse,dite_eq_left hp,(Slow.duration _ hp).choose_spec.2]
  exact Real.exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le zero_lt_one (back_bound n j)))

theorem persistent_lower {w : ℕ → ℝ} {a : ℝ} (pos : 0 < a) (bound : ∀ i, a ≤ w i) :
    ¬ Summable w := by
  intro small
  obtain ⟨j,hj⟩ := (small.tendsto_atTop_zero.eventually (gt_mem_nhds pos)).exists
  exact (not_le_of_gt hj) (bound j)

#print axioms persistent_lower

theorem reverse_registers (hn : 0 < n) : Registers (reverseTimes n) n :=
  (criterion _ hn).mpr (persistent_lower (a := Slow.target 1)
    (Real.exp_pos _) (reverse_weight n))

theorem reverse_finite (hn : 0 < n) : Summable (timing (reverseTimes n) n) := by
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have pos : 0 < Slow.target 1 * Slow.reach n := mul_pos (Real.exp_pos _) r
  apply bounded_surprise _ _ (-Real.log (Slow.target 1 * Slow.reach n))
  intro j
  exact neg_le_neg (Real.log_le_log pos (mul_le_mul_of_nonneg_right (reverse_weight n j) r.le))

theorem forward_pulse (j : ℕ) :
    Slow.times n j = pulse (((reversible n)^[j]) ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩).val := by
  have eq (i : ℕ) :
      (((reversible n)^[i]) ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩).val = (update n)^[i] 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (update n) ih
  rw [eq,autonomous_pulse]

/-- Reverse only the controller. Both experiments still start with fresh archives. -/
theorem directional_contrast (hn : 0 < n) (p : ProbDist Bool) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) (f g : Profile)
    (hf : FitsPrice f k (budget (Slow.times n) n p))
    (hg : FitsPrice g k (budget (reverseTimes n) n p)) :
    Registers (Slow.times n) n ∧ Registers (reverseTimes n) n ∧
    Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ∧
    ¬ Tendsto (fun t => ricciSquare g (ray k t)) atTop atTop :=
  ⟨Slow.registers n hn,reverse_registers n hn,
    (endpoint_iff _ n p f hk rayUnit hf).mpr (Slow.infinite_timing n hn),
    fun h => (endpoint_iff _ n p g hk rayUnit hg).mp h (reverse_finite n hn)⟩

#print axioms forward_pulse
#print axioms directional_contrast
#print axioms undo
#print axioms back_bound
#print axioms reverse_weight
#print axioms reverse_registers
#print axioms reverse_finite
#print axioms update_bounds
#print axioms update_pos
#print axioms update_lt
#print axioms update_deriv
#print axioms update_cont
#print axioms update_strict
#print axioms reversible_step
#print axioms probability_arrow

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Feedback

open Filter Topology Control

variable (n : ℕ) (ρ : DensityMatrix Pair)

/-- The feedback variable is the probability mass of the entire pending branch.
It need not be accessible in a single normalized specimen. -/
def drive (M : Op Pair) := pulse M.trace.re

def step (M : Op Pair) := again (effect n (drive M)) M

def output (j : ℕ) := drive ((step n)^[j] ρ.mat)

theorem trace_pending (times : ℕ → ℝ) (j : ℕ) :
    (pending (series times n) 0 ρ.mat j).trace.re = live times n j :=
  (pending_probability times n ρ j).symm

theorem closed (j : ℕ) :
    (step n)^[j] ρ.mat = pending (series (Slow.times n) n) 0 ρ.mat j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,step,drive,trace_pending,Slow.realized,
      pending,Nat.add_zero,series,autonomous_pulse,trajectory]

theorem emitted : output n ρ = Slow.times n := by
  funext j
  rw [output,closed,drive,trace_pending,Slow.realized,autonomous_pulse,trajectory]

theorem mass_step (j : ℕ) :
    ((step n)^[j+1] ρ.mat).trace.re = update n ((step n)^[j] ρ.mat).trace.re := by
  rw [closed,closed,trace_pending,trace_pending,Slow.realized,Slow.realized,Slow.forecast]
  rfl

theorem orientation (hn : 0 < n) (j : ℕ) :
    ((step n)^[j+1] ρ.mat).trace.re < ((step n)^[j] ρ.mat).trace.re := by
  rw [mass_step]
  apply update_lt n hn
  rw [closed,trace_pending,Slow.realized]
  exact Slow.forecast_pos n j

theorem consequences (hn : 0 < n) :
    Registers (output n ρ) n ∧ ¬ Summable (timing (output n ρ) n) ∧
    Tendsto (fun j => ((step n)^[j] ρ.mat).trace.re) atTop (𝓝 0) := by
  rw [emitted]
  refine ⟨Slow.registers n hn,Slow.infinite_timing n hn,?_⟩
  simp only [closed,trace_pending]
  exact Slow.eventual_hit n hn

variable (times : ℕ → ℝ)

theorem positive_aux {f w : ℕ → ℝ} {a : ℝ} (init : 0 < f 0)
    (next : ∀ i, f (i+1) = f i * (1-w i * a))
    (bound : ∀ i, w i ≤ 1) (ha : 0 ≤ a ∧ a < 1) (j : ℕ) : 0 < f j := by
  induction j with
  | zero => exact init
  | succ j ih =>
    rw [next]
    exact mul_pos ih (sub_pos.mpr ((mul_le_of_le_one_left ha.1 (bound j)).trans_lt ha.2))

#print axioms positive_aux

theorem positive (j : ℕ) : 0 < live times n j :=
  positive_aux (f := live times n) (w := fun i => weight (times i)) (a := Slow.reach n)
    (by simp [live,remaining]) (advance_live times n) (fun i => (interval (times i)).2)
    (Slow.reach_bounds n) j

/-- If the probe starts without inter-sector coherence, every miss leaves
the same conditional state, for any choice of durations. -/
theorem ray (diagonal : ∀ i j : Pair, i.1 ≠ j.1 → ρ.mat i j = 0) (k : ℕ) :
    pending (series times n) 0 ρ.mat k = (live times n k : ℂ) • ρ.mat := by
  induction k with
  | zero => simp [pending,live,remaining]
  | succ k ih =>
    ext i j
    by_cases h : i.1 = j.1
    · have e := congrFun (congrFun
        (pending_sector (series times n) j.1 0 (k+1) ρ.mat) i) j
      simpa only [symmetric,clip_entry,h,ite_true,and_self,Matrix.smul_apply] using e
    · rw [pending,ih,again,Matrix.sub_apply,Fintype.sum_bool,Matrix.add_apply]
      simp [hitMap,clip_entry,damp,diagonal i j h]

/-- A controller reading only the normalized pending matrix is insensitive
to positive rescaling, even if its readout is nonlinear. -/
def ScaleBlind (read : Op Pair → ℝ) :=
  ∀ (M : Op Pair) (s : ℝ), 0 < s → read ((s : ℂ) • M) = read M

theorem finite_normalized (diagonal : ∀ i j : Pair, i.1 ≠ j.1 → ρ.mat i j = 0)
    (read : Op Pair → ℝ) (blind : ScaleBlind read)
    (law : ∀ j, times j = read (pending (series times n) 0 ρ.mat j)) :
    Summable (timing times n) := by
  have eq : times = fun _ => read ρ.mat := by
    funext j
    exact (law j).trans ((congrArg read (ray n ρ times diagonal j)).trans
      (blind _ _ (positive n times j)))
  rw [eq]
  exact finite_time n _

theorem basis_diagonal (x : Pair) (i j : Pair) (h : i.1 ≠ j.1) :
    (basisState x).mat i j = 0 := by
  have ne : i ≠ j := fun e => h (congrArg Prod.fst e)
  simp [basisState,basisStateMat]
  grind

theorem no_local_rule (hn : 0 < n) (x : Pair) (read : Op Pair → ℝ)
    (blind : ScaleBlind read) :
    ¬ ∀ j, output n (basisState x) j =
      read ((step n)^[j] (basisState x).mat) := by
  simp only [emitted,closed]
  exact fun law => Slow.infinite_timing n hn
    (finite_normalized n (basisState x) (Slow.times n) (basis_diagonal x) read blind law)

theorem gain_strict (hn : 0 < n) {s : ℝ} (pos : 0 < s) (small : s < 1) :
    s * update n 1 < update n s := by
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have e : Slow.target s < Slow.target 1 :=
    Real.exp_lt_exp.mpr (neg_lt_neg (one_div_lt_one_div_of_lt pos small))
  rw [update,one_mul,update]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_right e r) _) pos

theorem two_steps (hn : 0 < n) :
    Slow.forecast n 1 * Slow.forecast n 1 < Slow.forecast n 2 := by
  have small := update_lt n hn (show (0:ℝ) < 1 from zero_lt_one)
  exact gain_strict n hn (Slow.forecast_pos n 1) small

/-- Even two consecutive misses on a basis input rule out a single fixed
linear continuation map on the probe alone. -/
theorem no_linear_step (hn : 0 < n) (x : Pair) (L : Op Pair →ₗ[ℂ] Op Pair)
    (first : L (basisState x).mat = step n (basisState x).mat) :
    L (step n (basisState x).mat) ≠ step n (step n (basisState x).mat) := by
  have eq (j : ℕ) : (step n)^[j] (basisState x).mat =
      (Slow.forecast n j : ℂ) • (basisState x).mat := by
    rw [closed,ray n _ _ (basis_diagonal x),Slow.realized]
  intro second
  change L ((step n)^[1] (basisState x).mat) = (step n)^[2] (basisState x).mat at second
  rw [eq 1,map_smul,first,eq 2] at second
  change (Slow.forecast n 1 : ℂ) • ((step n)^[1] (basisState x).mat) = _ at second
  rw [eq 1,smul_smul] at second
  have tr := congrArg Matrix.trace second
  rw [Matrix.trace_smul,Matrix.trace_smul,(basisState x).trace_eq_one,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one,← Complex.ofReal_mul] at tr
  exact (two_steps n hn).ne (Complex.ofReal_injective tr)

#print axioms basis_diagonal
#print axioms no_local_rule
#print axioms gain_strict
#print axioms two_steps
#print axioms no_linear_step
#print axioms trace_pending
#print axioms closed
#print axioms emitted
#print axioms mass_step
#print axioms orientation
#print axioms consequences
#print axioms positive
#print axioms ray
#print axioms finite_normalized

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Feedback

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory

open Filter Topology

/- All future scalar observations of one fixed linear continuation. -/
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def observations (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] (ℕ → ℝ) where
  toFun x j := read ((L ^ j) x)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

def fading : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto f atTop (𝓝 0) at hf
    change Tendsto g atTop (𝓝 0) at hg
    change Tendsto (fun i => f i + g i) atTop (𝓝 0)
    simpa using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto f atTop (𝓝 0) at hf
    change Tendsto (fun i => c * f i) atTop (𝓝 0)
    simpa using hf.const_smul c

def shift (f : ℕ → ℝ) (i j : ℕ) := f (i+j)

theorem shift_mem (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ) (x : V)
    (f : ℕ → ℝ) (model : ∀ j, read ((L ^ j) x) = f j)
    (vanish : Tendsto f atTop (𝓝 0)) (i : ℕ) :
    shift f i ∈ (observations L read).range ⊓ fading := by
  constructor
  · refine ⟨(L ^ i) x,?_⟩
    ext j
    change read ((L ^ j) ((L ^ i) x)) = f (i+j)
    rw [add_comm,← model,pow_add,mul_apply_eq_comp]
  · change Tendsto (fun j => f (i+j)) atTop (𝓝 0)
    simpa only [Function.comp_def,add_comm i] using vanish.comp (tendsto_add_atTop_nat i)

def total (f : ℕ → ℝ) (m : ℕ) := ∑ i ∈ Finset.range m, f i

def blend (f : ℕ → ℝ) (m : ℕ) :=
  (total f m)⁻¹ • ∑ i ∈ Finset.range m, shift f i

theorem blend_entry (f : ℕ → ℝ) (m j : ℕ) :
    (∑ i ∈ Finset.range m, shift f i j) - total f m =
      (∑ i ∈ Finset.range j, f (m+i)) - total f j := by
  have eq := Finset.sum_range_add f m j
  rw [Nat.add_comm m j,Finset.sum_range_add] at eq
  simp only [shift,total,add_comm _ j]
  linarith only [eq]

/-- Divergent expected waiting would yield a constant trace by averaging
shifted survival curves, normalized by the total waiting mass. -/
theorem blend_limit (f : ℕ → ℝ) (vanish : Tendsto f atTop (𝓝 0))
    (big : Tendsto (total f) atTop atTop) :
    Tendsto (blend f) atTop (𝓝 (fun _ => 1)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have tail : Tendsto (fun m => ∑ i ∈ Finset.range j, f (m+i)) atTop (𝓝 0) := by
    have e : (0:ℝ) = ∑ _i ∈ Finset.range j, (0:ℝ) := by simp
    rw [e]
    apply tendsto_finsetSum
    intro i _
    exact vanish.comp (tendsto_add_atTop_nat i)
  have small := (tail.sub (tendsto_const_nhds (x := total f j))).div_atTop big
  have lim := small.add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [big.eventually (eventually_gt_atTop 0)] with m hm
  simp only [blend,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,← blend_entry]
  field_simp
  ring

theorem finite_mean [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ) (x : V)
    (f : ℕ → ℝ) (model : ∀ j, read ((L ^ j) x) = f j)
    (vanish : Tendsto f atTop (𝓝 0)) (nn : ∀ j, 0 ≤ f j) : Summable f := by
  by_contra h
  have big := (not_summable_iff_tendsto_nat_atTop_of_nonneg nn).mp h
  let W := (observations L read).range ⊓ fading
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le
    (show W ≤ (observations L read).range from inf_le_left)
  have mem (m : ℕ) : blend f m ∈ W :=
    W.smul_mem _ (W.sum_mem fun i _ => shift_mem L read x f model vanish i)
  have one : (fun _ => (1:ℝ)) ∈ W :=
    W.isClosed_of_finiteDimensional.mem_of_tendsto (blend_limit f vanish big)
      (Eventually.of_forall mem)
  have bad : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := one.2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds bad)

variable (times : ℕ → ℝ) (n : ℕ)

theorem timing_le (j : ℕ) : timing times n j ≤ live times n j := by
  apply mul_le_of_le_one_right (alive times n j).1
  have h := limits times n j
  unfold binary
  exact (add_le_add (Real.negMulLog_le_one_sub_self h.1)
    (Real.negMulLog_le_one_sub_self (sub_nonneg.mpr h.2))).trans (by linarith)

theorem finite_entropy [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ)
    (x : V) (model : ∀ j, read ((L ^ j) x) = live times n j)
    (vanish : Tendsto (live times n) atTop (𝓝 0)) : Summable (timing times n) :=
  Summable.of_nonneg_of_le (timing_nonneg times n) (timing_le times n)
    (finite_mean L read x _ model vanish (fun j => (alive times n j).1))

theorem slow_infinite_mean (hn : 0 < n) : ¬ Summable (live (Slow.times n) n) :=
  fun h => Slow.infinite_timing n hn (Summable.of_nonneg_of_le
    (timing_nonneg _ n) (timing_le _ n) h)

theorem no_finite_memory [FiniteDimensional ℝ V] (hn : 0 < n)
    (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ) (x : V) :
    ¬ ∀ j, read ((L ^ j) x) = live (Slow.times n) n j :=
  fun model => Slow.infinite_timing n hn
    (finite_entropy _ n L read x model (Slow.eventual_hit n hn))

theorem endpoint_excluded [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) (read : V →ₗ[ℝ] ℝ)
    (x : V) (model : ∀ j, read ((L ^ j) x) = live times n j)
    (reg : Registers times n) (p : ProbDist Bool) (f : Profile) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) (fit : FitsPrice f k (budget times n p)) :
    ¬ Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop := by
  have ok : ∀ i, admissible (series times n i) := fun i => valid _ _
  have van := (eventual _ ok false).mpr ((average_iff _ ok).mp reg false) 0
  exact fun h => (endpoint_iff _ n p f hk rayUnit fit).mp h
    (finite_entropy times n L read x model van)

#print axioms timing_le
#print axioms finite_entropy
#print axioms slow_infinite_mean
#print axioms no_finite_memory
#print axioms endpoint_excluded
#print axioms shift_mem
#print axioms blend_entry
#print axioms blend_limit
#print axioms finite_mean

/-- A classical register with finitely supported quantum blocks. -/
abbrev Label := Set.Ioi (0:ℝ)
abbrev Joint := Label →₀ Op Pair

def start : Label := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

def takeBlock (s : Label) (b : Bool) : Op Pair →ₗ[ℂ] Op Pair where
  toFun := hitMap (effect n (pulse s.val)) b
  map_add' A B := by simp [hitMap,clipSector,Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' c A := by
    simp only [hitMap,clipSector,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
    exact smul_comm _ _ _

def fadeBlock : Op Pair →ₗ[ℂ] Op Pair where
  toFun := damp ((2/3)^n)
  map_add' A B := by ext i j; simp [damp,mul_add]
  map_smul' c A := by ext i j; simp [damp]; ring

def missBlock (s : Label) : Op Pair →ₗ[ℂ] Op Pair :=
  fadeBlock n - ∑ b, takeBlock n s b

def advance : Joint →ₗ[ℂ] Joint :=
  Finsupp.lsum ℂ (fun s => (Finsupp.lsingle (reversible n s)).comp (missBlock n s))

def report (b : Bool) : Joint →ₗ[ℂ] Op Pair :=
  Finsupp.lsum ℂ (fun s => takeBlock n s b)

theorem advance_one (s : Label) (M : Op Pair) :
    advance n (Finsupp.single s M) =
      Finsupp.single (reversible n s) (again (effect n (pulse s.val)) M) := by
  rw [advance,Finsupp.lsum_single,LinearMap.comp_apply,missBlock,LinearMap.sub_apply,
    LinearMap.sum_apply]
  rfl

theorem joint_orbit (M : Op Pair) (j : ℕ) :
    (advance n ^ j) (Finsupp.single start M) =
      Finsupp.single (((reversible n)^[j]) start)
        (pending (series (Slow.times n) n) 0 M j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,advance_one,Function.iterate_succ_apply',
      pending,Nat.add_zero,series,forward_pulse]
    rfl

theorem joint_hit (M : Op Pair) (j : ℕ) (b : Bool) :
    report n b ((advance n ^ j) (Finsupp.single start M)) =
      firstHit (series (Slow.times n) n) 0 j M b := by
  rw [joint_orbit,report,Finsupp.lsum_single,firstHit,Nat.add_zero,series,forward_pulse]
  rfl

def forget : Joint →ₗ[ℂ] Op Pair :=
  Finsupp.lsum ℂ (fun _ => LinearMap.id)

def survivalRead : Joint →ₗ[ℝ] ℝ where
  toFun x := (forget x).trace.re
  map_add' x y := by simp
  map_smul' c x := by
    rw [← Complex.coe_smul, map_smul,Matrix.trace_smul,smul_eq_mul]
    simp

theorem joint_survival (ρ : DensityMatrix Pair) (j : ℕ) :
    survivalRead (((advance n).restrictScalars ℝ ^ j) (Finsupp.single start ρ.mat)) =
      live (Slow.times n) n j := by
  have eq (m : ℕ) (x : Joint) :
      ((advance n).restrictScalars ℝ ^ m) x = (advance n ^ m) x := by
    induction m with
    | zero => rfl
    | succ i ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]; rfl
  rw [eq,joint_orbit]
  change (forget _).trace.re = _
  rw [forget,Finsupp.lsum_single]
  exact Feedback.trace_pending n ρ _ j

theorem joint_average (hn : 0 < n) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun k => (∑ b, ∑ m ∈ Finset.range k,
      report n b ((advance n ^ m) (Finsupp.single start ρ.mat))) i j)
      atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  simp only [joint_hit]
  exact Slow.registers n hn 0 ρ i j

#print axioms joint_survival
#print axioms joint_average
#print axioms advance_one
#print axioms joint_orbit
#print axioms joint_hit

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.CellGate

open scoped Kronecker

/-- Blank, or a sector tag with a flag indicating whether it was reported. -/
abbrev Slot := Option (Bool × Bool)

variable (n : ℕ) (s : Label)

def quiet := (2/3:ℝ)^n
def seen := weight (pulse s.val) * Slow.reach n
def hidden := Slow.reach n - seen n s

theorem weights : 0 ≤ quiet n ∧ 0 ≤ seen n s ∧ 0 ≤ hidden n s ∧
    quiet n + hidden n s + seen n s = 1 := by
  have r := (Slow.reach_bounds n).1
  have w := interval (pulse s.val)
  refine ⟨by unfold quiet; positivity,mul_nonneg w.1 r,
    sub_nonneg.mpr (mul_le_of_le_one_left r w.2),?_⟩
  unfold hidden Slow.reach quiet
  ring

def amp (b : Bool) : Slot → ℝ
  | none => Real.sqrt (quiet n)
  | some (c,flag) => if b = c then Real.sqrt (if flag then seen n s else hidden n s) else 0

theorem normalized (b : Bool) : ∑ x, amp n s b x * amp n s b x = 1 := by
  obtain ⟨q,h,u,e⟩ := weights n s
  cases b <;> simp [Fintype.sum_option,Fintype.sum_prod_type,amp,
    Real.mul_self_sqrt q,Real.mul_self_sqrt h,Real.mul_self_sqrt u] <;> linarith

def v (b : Bool) (x : Slot) := (if x = none then 1 else 0) + amp n s b x
def scale := 1 + Real.sqrt (quiet n)

theorem scale_pos : 0 < scale n := by unfold scale; positivity

theorem vv (b : Bool) : ∑ x, v n s b x * v n s b x = 2 * scale n := by
  simp only [v,add_mul,mul_add,Finset.sum_add_distrib,normalized]
  simp [scale,ite_mul,mul_ite,amp]
  ring

/-- A real symmetric reflection taking the blank to the prescribed column. -/
def reflect (b : Bool) : Op Slot := Matrix.of fun x y =>
  ((v n s b x * v n s b y / scale n - (if x = y then 1 else 0) : ℝ) : ℂ)

theorem column (b : Bool) (x : Slot) : reflect n s b x none = (amp n s b x : ℂ) := by
  have e : v n s b none = scale n := by simp [v,amp,scale]
  simp only [reflect,Matrix.of_apply,e,mul_div_cancel_right₀ _ (scale_pos n).ne']
  simp [v]

theorem symmetric (b : Bool) (x y : Slot) :
    star (reflect n s b y x) = reflect n s b x y := by
  simp [reflect,mul_comm,eq_comm]

theorem reflection_square (b : Bool) (x y : Slot) :
    ∑ z, reflect n s b x z * reflect n s b z y = if x = y then 1 else 0 := by
  let f := v n s b
  let d := scale n
  have nz : d ≠ 0 := (scale_pos n).ne'
  have e : ∑ z, f z * f z = 2 * d := vv n s b
  have expand (z : Slot) :
      (f x * f z / d - (if x = z then 1 else 0)) *
      (f z * f y / d - (if z = y then 1 else 0)) =
      (f x * f y / d^2) * (f z * f z) -
        (if x = z then f z * f y / d else 0) -
        (if z = y then f x * f z / d else 0) +
        (if x = z then (if z = y then 1 else 0) else 0) := by
    split_ifs <;> ring
  simp only [reflect,Matrix.of_apply,← Complex.ofReal_mul,← Complex.ofReal_sum]
  change ((∑ z, (f x * f z / d - (if x = z then 1 else 0)) *
    (f z * f y / d - (if z = y then 1 else 0)) : ℝ) : ℂ) = _
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,e]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have cancel : f x * f y / d^2 * (2*d) - f x * f y / d - f x * f y / d = 0 := by
    field_simp
    ring
  rw [cancel,zero_add]
  split <;> simp

def gate : Op (Pair × Slot) := Matrix.of fun x y =>
  if x.1 = y.1 then reflect n s x.1.1 x.2 y.2 else 0

theorem hermitian : (gate n s)ᴴ = gate n s := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply,gate,symmetric]
  · simp [Matrix.conjTranspose_apply,gate,h,Ne.symm h]

theorem square : gate n s * gate n s = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,gate,ite_mul,mul_ite,
      Matrix.one_apply] using reflection_square n s i.1 x y
  · simp [Matrix.mul_apply,Fintype.sum_prod_type,gate,ite_mul,mul_ite,
      h]

theorem unitary : gate n s * (gate n s)ᴴ = 1 ∧ (gate n s)ᴴ * gate n s = 1 := by
  rw [hermitian,square]
  exact ⟨rfl,rfl⟩

def write (M : Op Pair) := unitaryConj (gate n s) (M ⊗ₖ basisStateMat (none : Slot))

theorem erase (M : Op Pair) :
    unitaryConj (gate n s) (write n s M) = M ⊗ₖ basisStateMat (none : Slot) := by
  rw [write,unitaryConj,unitaryConj,hermitian]
  simp only [← Matrix.mul_assoc,square,Matrix.one_mul]
  rw [Matrix.mul_assoc,square,Matrix.mul_one]

theorem entry (M : Op Pair) (i j : Pair) (x y : Slot) :
    write n s M (i,x) (j,y) =
      (amp n s i.1 x : ℂ) * M i j * (amp n s j.1 y : ℂ) := by
  simp [write,unitaryConj,Matrix.mul_apply,Fintype.sum_prod_type,gate,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,ite_and,mul_ite,ite_mul,column,apply_ite (starRingEnd ℂ)]

def block (M : Op Pair) (x : Slot) : Op Pair :=
  Matrix.of fun i j => write n s M (i,x) (j,x)

theorem tag_block (M : Op Pair) (b flag : Bool) :
    block n s M (some (b,flag)) =
      ((if flag then seen n s else hidden n s : ℝ) : ℂ) • clipSector b M := by
  have pos : 0 ≤ (if flag then seen n s else hidden n s : ℝ) := by
    split
    · exact (weights n s).2.1
    · exact (weights n s).2.2.1
  ext i j
  simp only [block,Matrix.of_apply,entry,amp,Matrix.smul_apply,smul_eq_mul,clip_entry]
  by_cases hi : i.1 = b
  · by_cases hj : j.1 = b
    · simp only [hi,hj,ite_true,and_self]
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt pos]
    · simp [hj]
  · simp [hi]

theorem hit (M : Op Pair) (b : Bool) :
    block n s M (some (b,true)) = takeBlock n s b M := by
  rw [tag_block]
  change _ = hitMap (effect n (pulse s.val)) b M
  rw [hitMap,chance_eq]
  rfl

theorem blank_block (M : Op Pair) :
    block n s M none = (quiet n : ℂ) • M := by
  ext i j
  simp only [block,Matrix.of_apply,entry,amp,Matrix.smul_apply,smul_eq_mul]
  rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (weights n s).1]

theorem miss (M : Op Pair) :
    block n s M none + ∑ b, block n s M (some (b,false)) = missBlock n s M := by
  rw [blank_block,missBlock,LinearMap.sub_apply,LinearMap.sum_apply]
  simp only [tag_block,← hit, Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  change _ = damp ((2/3)^n) M - _
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;>
    simp [Matrix.smul_apply,clip_entry,damp,hidden,Slow.reach,quiet] <;> ring

theorem gap {w r : ℝ} (low : w < 1) (pos : 0 < r) : 0 < r - w * r :=
  sub_pos.mpr (mul_lt_of_lt_one_left pos low)

#print axioms gap

theorem private_pos (hn : 0 < n) : 0 ≤ quiet n ∧ 0 < hidden n s := by
  refine ⟨(weights n s).1,?_⟩
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have hp : 0 < s.val := s.property
  have low : Slow.target s.val < 1 := Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (one_div_pos.mpr hp))
  unfold hidden seen
  rw [pulse,dite_eq_left hp.le,(Slow.duration _ hp.le).choose_spec.2]
  exact gap low r

def testInput : Op Pair := Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

theorem test_entry (a b : Bool) :
    missBlock n s testInput (a,false) (b,false) =
      ((if a = b then quiet n + hidden n s else quiet n : ℝ) : ℂ) := by
  rw [← miss,blank_block,Fintype.sum_bool,tag_block,tag_block]
  cases a <;> cases b <;> simp [clip_entry,testInput,Matrix.vecMulVec]

theorem minor {q p : ℝ} (bounds : 0 ≤ q ∧ 0 < p) (M : Op Pair)
    (entries : ∀ a b : Bool, M (a,false) (b,false) =
      ((if a = b then q + p else q : ℝ) : ℂ))
    (det : M (false,false) (false,false) * M (true,false) (true,false) =
      M (false,false) (true,false) * M (true,false) (false,false)) : False := by
  simp only [entries, Bool.false_eq_true, Bool.true_eq_false,ite_false,ite_true,
    ← Complex.ofReal_mul] at det
  have h := Complex.ofReal_injective det
  obtain ⟨hq,hp⟩ := bounds
  nlinarith [mul_nonneg hq hp.le, mul_pos hp hp]

#print axioms minor

/-- A miss cannot be implemented by a single Kraus operator. On a
coherent rank-one test input its two-sector minor has positive determinant. -/
theorem no_single_miss (hn : 0 < n) (A : Op Pair) :
    missBlock n s testInput ≠ A * testInput * Aᴴ := by
  intro eq
  let M := missBlock n s testInput
  have det : M (false,false) (false,false) * M (true,false) (true,false) =
      M (false,false) (true,false) * M (true,false) (false,false) := by
    unfold M
    rw [eq,testInput,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    simp only [Matrix.vecMulVec_apply]
    ring
  have hp := private_pos n s hn
  have entries := test_entry n s
  exact @minor (quiet n) (hidden n s) hp M entries det

#print axioms private_pos
#print axioms test_entry
#print axioms no_single_miss
#print axioms hermitian
#print axioms square
#print axioms unitary
#print axioms erase
#print axioms entry
#print axioms tag_block
#print axioms hit
#print axioms blank_block
#print axioms miss
#print axioms weights
#print axioms normalized
#print axioms scale_pos
#print axioms vv
#print axioms column
#print axioms symmetric
#print axioms reflection_square

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.CellGate

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Silence

open Filter Topology CellGate

variable (times : ℕ → ℝ) (n : ℕ)

/-- Conditional weight of the all-blank path among histories with no report. -/
def fraction (k : ℕ) := quiet n ^ k / live times n k
def unusedWeight (i : ℕ) := 1 - weight (times i)
def odds (i : ℕ) := unusedWeight times i * (Slow.reach n / quiet n)

theorem quiet_pos : 0 < quiet n := by unfold quiet; positivity

theorem unused_nn (i : ℕ) : 0 ≤ unusedWeight times i :=
  sub_nonneg.mpr (interval _).2

theorem odds_nn (i : ℕ) : 0 ≤ odds times n i :=
  mul_nonneg (unused_nn times i) (div_nonneg (Slow.reach_bounds n).1 (quiet_pos n).le)

theorem factorization (i : ℕ) :
    1 - hazard times n i = quiet n * (1 + odds times n i) := by
  have p := quiet_pos n
  unfold odds unusedWeight hazard
  rw [show 1-(2/3:ℝ)^n = Slow.reach n from rfl]
  have e : Slow.reach n = 1 - quiet n := rfl
  rw [e]
  field_simp
  ring

theorem comparison (k : ℕ) :
    let S := ∑ i ∈ Finset.range k, odds times n i
    quiet n ^ k * (1+S) ≤ live times n k ∧
    live times n k ≤ quiet n ^ k * Real.exp S := by
  dsimp only
  induction k with
  | zero => simp [live,remaining]
  | succ k ih =>
    let S := ∑ i ∈ Finset.range k, odds times n i
    have sn : 0 ≤ S := Finset.sum_nonneg fun i _ => odds_nn times n i
    have p := quiet_pos n
    have a := odds_nn times n k
    rw [advance_live,factorization,Finset.sum_range_succ,pow_succ,Real.exp_add]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 (by positivity))
      have h := mul_nonneg (pow_nonneg p.le (k+1)) (mul_nonneg sn a)
      rw [pow_succ] at h
      unfold S at h
      linarith only [h]
    · have h := mul_le_mul ih.2
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (odds times n k)) p.le)
        (by positivity) (by positivity)
      rw [add_comm (odds times n k) 1] at h
      exact h.trans_eq (by ring)

theorem bounded (small : Summable (unusedWeight times)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, live times n k ≤ quiet n ^ k * C := by
  have summ : Summable (odds times n) := small.mul_right _
  refine ⟨Real.exp (∑' i, odds times n i),Real.exp_pos _,fun k => ?_⟩
  exact (comparison times n k).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (summ.sum_le_tsum _ (fun i _ => odds_nn times n i)))
    (pow_nonneg (quiet_pos n).le _))

theorem fraction_iff (hn : 0 < n) :
    Tendsto (fraction times n) atTop (𝓝 0) ↔ ¬ Summable (unusedWeight times) := by
  have p := quiet_pos n
  constructor
  · intro lim small
    obtain ⟨C,c,h⟩ := bounded times n small
    obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (one_div_pos.mpr c))).exists
    have lt := (div_lt_div_iff₀ (Feedback.positive n times k) c).mp hk
    rw [one_mul] at lt
    exact lt.not_ge (h k)
  · intro big
    have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
    have pos := div_pos r p
    have ns : ¬ Summable (odds times n) := by
      intro h
      apply big
      exact (h.div_const _).congr (fun i => mul_div_cancel_right₀ _ pos.ne')
    have d := (not_summable_iff_tendsto_nat_atTop_of_nonneg (odds_nn times n)).mp ns
    have lim := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_atTop_add_const_left _ 1 d)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    · intro k
      exact div_nonneg (pow_nonneg p.le _) (Feedback.positive n times k).le
    · intro k
      have sn := Finset.sum_nonneg (s := Finset.range k) (fun i _ => odds_nn times n i)
      exact (div_le_div_iff₀ (Feedback.positive n times k)
        (add_pos_of_pos_of_nonneg zero_lt_one sn)).mpr (by rw [one_mul]; exact (comparison times n k).1)

theorem finite_if_retained (hn : 0 < n) (small : Summable (unusedWeight times)) :
    Summable (timing times n) := by
  obtain ⟨C,_,bound⟩ := bounded times n small
  have lt : quiet n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  exact Summable.of_nonneg_of_le (timing_nonneg times n)
    (fun k => (timing_le times n k).trans (bound k))
    ((summable_geometric_of_lt_one (quiet_pos n).le lt).mul_right C)

/-- Keep only the blank outcome at each step of the reversible cell model. -/
def untouched (M : Op Pair) : ℕ → Op Pair
  | 0 => M
  | j+1 => CellGate.block n (((reversible n)^[j]) start) (untouched M j) none

theorem untouched_eq (M : Op Pair) (k : ℕ) :
    untouched n M k = ((quiet n ^ k : ℝ) : ℂ) • M := by
  induction k with
  | zero => simp [untouched]
  | succ k ih =>
    rw [untouched,blank_block,ih,smul_smul,pow_succ',Complex.ofReal_mul]

theorem blank_probability (ρ : DensityMatrix Pair) (k : ℕ) :
    (untouched n ρ.mat k).trace.re /
      (pending (series (Slow.times n) n) 0 ρ.mat k).trace.re =
      fraction (Slow.times n) n k := by
  rw [untouched_eq,Matrix.trace_smul,ρ.trace_eq_one,smul_eq_mul,mul_one,
    Complex.ofReal_re,Feedback.trace_pending]
  rfl

theorem cross (M : Op Pair) (i j : Pair) (h : i.1 ≠ j.1) (k : ℕ) :
    pending (series times n) 0 M k i j = ((quiet n ^ k : ℝ) : ℂ) * M i j := by
  induction k with
  | zero => simp [pending]
  | succ k ih =>
    rw [pending,again,Matrix.sub_apply,Fintype.sum_bool,Matrix.add_apply]
    have ne (b : Bool) : ¬ (i.1 = b ∧ j.1 = b) := fun e => h (e.1.trans e.2.symm)
    simp only [hitMap,Matrix.smul_apply,clip_entry,ne,ite_false,smul_zero,add_zero,sub_zero,
      damp,Matrix.of_apply,h,ih,pow_succ',Complex.ofReal_mul,mul_assoc]
    simp [quiet]

/-- Normalize by the probability of the entire no-report history. -/
def conditional (M : Op Pair) (k : ℕ) :=
  (live times n k : ℂ)⁻¹ • pending (series times n) 0 M k

theorem conditional_entry (M : Op Pair) (i j : Pair) (k : ℕ) :
    conditional times n M k i j =
      if i.1 = j.1 then M i j else (fraction times n k : ℂ) * M i j := by
  rw [conditional,Matrix.smul_apply,smul_eq_mul]
  split
  · next h =>
    have e := congrFun (congrFun (pending_sector (series times n) j.1 0 k M) i) j
    simp only [Stop.symmetric,clip_entry,h,ite_true,and_self,Matrix.smul_apply,smul_eq_mul] at e
    rw [e,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Feedback.positive n times k).ne')]
  · next h =>
    rw [cross times n M i j h,fraction,Complex.ofReal_div,div_eq_mul_inv]
    ring

def SilentDephasing :=
  ∀ (M : Op Pair) (i j : Pair),
    Tendsto (fun k => conditional times n M k i j) atTop (𝓝 (average phase 2 M i j))

theorem silent_iff (hn : 0 < n) :
    SilentDephasing times n ↔ ¬ Summable (unusedWeight times) := by
  rw [← fraction_iff times n hn]
  constructor
  · intro all
    have e := all testInput (false,false) (true,false)
    simp [conditional_entry,dephase,pinch_apply,testInput,Matrix.vecMulVec] at e
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp e
  · intro lim M i j
    rw [dephase,pinch_apply]
    simp only [conditional_entry]
    by_cases h : i.1 = j.1
    · simp [h]
    · have e := Complex.continuous_ofReal.continuousAt.tendsto.comp lim
      simpa [h,Function.comp_def] using e.mul_const (M i j)

theorem dichotomy (hn : 0 < n) : Registers times n ∨ SilentDephasing times n := by
  rw [criterion times hn,silent_iff times n hn]
  by_cases h : Summable (fun i => weight (times i))
  · right
    intro small
    have e := (h.add small).tendsto_atTop_zero
    simp [unusedWeight] at e
  exact Or.inl h

theorem entropy_forces_silence (hn : 0 < n) (big : ¬ Summable (timing times n)) :
    SilentDephasing times n :=
  (silent_iff times n hn).mpr (fun small => big (finite_if_retained times n hn small))

theorem both (hn : 0 < n) :
    Registers (Slow.times n) n ∧ SilentDephasing (Slow.times n) n ∧
    Tendsto (fraction (Slow.times n) n) atTop (𝓝 0) := by
  have sil := entropy_forces_silence _ n hn (Slow.infinite_timing n hn)
  exact ⟨Slow.registers n hn,sil,(fraction_iff _ n hn).mpr ((silent_iff _ n hn).mp sil)⟩

/-- At every finite cutoff the conditional map is still injective as
a linear map. No positivity claim is made for its algebraic inverse. -/
theorem finite_injective (k : ℕ) : Function.Injective (fun M => conditional times n M k) := by
  intro M N eq
  have pos : 0 < fraction times n k :=
    div_pos (pow_pos (quiet_pos n) k) (Feedback.positive n times k)
  ext i j
  have e := congrFun (congrFun eq i) j
  change conditional times n M k i j = conditional times n N k i j at e
  rw [conditional_entry,conditional_entry] at e
  split at e
  · exact e
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne') e

theorem matched_silence (hn : 0 < n) (p : ProbDist Bool) (f : Profile) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) (fit : FitsPrice f k (budget times n p))
    (big : Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop) :
    SilentDephasing times n :=
  entropy_forces_silence times n hn ((endpoint_iff times n p f hk rayUnit fit).mp big)

#print axioms finite_injective
#print axioms matched_silence
#print axioms untouched_eq
#print axioms blank_probability
#print axioms cross
#print axioms conditional_entry
#print axioms silent_iff
#print axioms dichotomy
#print axioms entropy_forces_silence
#print axioms both
#print axioms quiet_pos
#print axioms unused_nn
#print axioms odds_nn
#print axioms factorization
#print axioms comparison
#print axioms bounded
#print axioms fraction_iff
#print axioms finite_if_retained

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Silence

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Silence.Decode

open Filter Topology CellGate

variable (times : ℕ → ℝ) (n k : ℕ)

theorem fraction_bounds : 0 < fraction times n k ∧ fraction times n k ≤ 1 := by
  have pos := Feedback.positive n times k
  refine ⟨div_pos (pow_pos (quiet_pos n) k) pos,(div_le_one pos).mpr ?_⟩
  have sn := Finset.sum_nonneg (s := Finset.range k) (fun i _ => odds_nn times n i)
  exact (le_mul_of_one_le_right (pow_nonneg (quiet_pos n).le k)
    (le_add_of_nonneg_right sn)).trans (comparison times n k).1

theorem lossless_iff (hn : 0 < n) :
    fraction times n k = 1 ↔ ∀ i < k, weight (times i) = 1 := by
  rw [fraction,div_eq_one_iff_eq (Feedback.positive n times k).ne']
  have p := pow_pos (quiet_pos n) k
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  constructor
  · intro eq i hi
    have le := (comparison times n k).1
    rw [← eq] at le
    have sum := (mul_le_iff_le_one_right p).mp le
    have a := Finset.single_le_sum (f := odds times n)
      (fun j _ => odds_nn times n j) (Finset.mem_range.mpr hi)
    have z : odds times n i = 0 := le_antisymm (by linarith only [a,sum]) (odds_nn times n i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (div_pos r (quiet_pos n)).ne')).symm
  · intro all
    have z : ∑ i ∈ Finset.range k, odds times n i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [odds,unusedWeight,all i (Finset.mem_range.mp hi)]
    have e := comparison times n k
    simp only [z,Real.exp_zero,add_zero,mul_one] at e
    exact le_antisymm e.1 e.2

/-- A binary measurement is tested only through linearity and its probability bounds. -/
def Valid (D : Op Pair →ₗ[ℝ] ℝ) :=
  ∀ ρ : DensityMatrix Pair, 0 ≤ D ρ.mat ∧ D ρ.mat ≤ 1

def detector : Op Pair →ₗ[ℝ] ℝ where
  toFun M := leftEnergy (unitaryConj U M)
  map_add' A B := by
    simp [unitaryConj,Matrix.mul_add,Matrix.add_mul,leftEnergy,trMem,Finset.sum_add_distrib]
  map_smul' c A := by
    rw [← Complex.coe_smul]
    simp [unitaryConj,leftEnergy,trMem,
      ← Finset.mul_sum,Complex.mul_re]

theorem valid_detector : Valid detector := by
  intro ρ
  let σ := unitaryConjDensity pulse_unit.2 ρ
  have e : detector ρ.mat = (blockDist Prod.fst σ).prob true := by
    change leftEnergy σ.mat = _
    simp [leftEnergy,trMem,blockProj,Matrix.trace,Fintype.sum_prod_type,Matrix.diagonal_mul]
  rw [e]
  exact ⟨ProbDist.nonneg _ _,ProbDist.prob_le_one _ _⟩

theorem detects (b : Bool) : detector (seed b).mat = if b then 0 else 1 :=
  (opposite_flows b).1

theorem seed_gap :
    conditional times n (seed false).mat k - conditional times n (seed true).mat k =
      fraction times n k • ((seed false).mat - (seed true).mat) := by
  have e := Pointer.Echo.same_seeds
  rw [dephase,dephase] at e
  ext i j
  rw [Matrix.sub_apply,conditional_entry,conditional_entry,← Complex.coe_smul,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  split
  · next h =>
    have eq := congrFun (congrFun e i) j
    simp only [pinch_apply,h,ite_true] at eq
    rw [eq,sub_self,mul_zero]
  · ring

/-- Equal prior probabilities. The detector returns the probability of guessing false. -/
def score (D : Op Pair →ₗ[ℝ] ℝ) :=
  (D (conditional times n (seed false).mat k) +
    (1-D (conditional times n (seed true).mat k)))/2

theorem score_eq (D : Op Pair →ₗ[ℝ] ℝ) :
    score times n k D =
      (1 + fraction times n k * (D (seed false).mat - D (seed true).mat))/2 := by
  have e := congrArg D (seed_gap times n k)
  rw [map_sub,map_smul,map_sub,smul_eq_mul] at e
  unfold score
  linarith only [e]

theorem optimal :
    score times n k detector = (1 + fraction times n k)/2 ∧
    ∀ D, Valid D → score times n k D ≤ score times n k detector := by
  have eq : score times n k detector = (1 + fraction times n k)/2 := by
    simp [score_eq,detects]
  refine ⟨eq,fun D h => ?_⟩
  rw [eq,score_eq]
  have le := (sub_le_self (D (seed false).mat) (h (seed true)).1).trans (h (seed false)).2
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_of_le_one_right (fraction_bounds times n k).1.le le)) (by norm_num)

/-- Allow any deterministic linear recovery preserving density matrices,
a class containing every quantum channel on the probe. -/
def Recoverable :=
  ∃ R : Op Pair →ₗ[ℝ] Op Pair,
    (∀ ρ : DensityMatrix Pair, ∃ σ : DensityMatrix Pair, R ρ.mat = σ.mat) ∧
    ∀ ρ : DensityMatrix Pair, R (conditional times n ρ.mat k) = ρ.mat

theorem recoverable_iff :
    Recoverable times n k ↔ fraction times n k = 1 := by
  constructor
  · rintro ⟨R,valid,undo⟩
    have ok : Valid (detector.comp R) := by
      intro ρ
      obtain ⟨σ,e⟩ := valid ρ
      simp only [LinearMap.comp_apply,e]
      exact valid_detector σ
    have h := (optimal times n k).2 _ ok
    rw [(optimal times n k).1] at h
    simp only [score,LinearMap.comp_apply,undo,detects,Bool.false_eq_true,ite_false,ite_true] at h
    exact le_antisymm (fraction_bounds times n k).2 (by linarith only [h])
  · intro eq
    refine ⟨LinearMap.id,fun ρ => ⟨ρ,rfl⟩,fun ρ => ?_⟩
    ext i j
    simp [conditional_entry,eq]

theorem recovery_boundary (hn : 0 < n) :
    Recoverable times n k ↔ ∀ i < k, weight (times i) = 1 :=
  (recoverable_iff times n k).trans (lossless_iff times n k hn)

theorem score_limit (hn : 0 < n) (big : ¬ Summable (timing times n)) :
    Tendsto (fun j => score times n j detector) atTop (𝓝 (1/2)) := by
  have lim := (fraction_iff times n hn).mpr (fun h => big (finite_if_retained times n hn h))
  simp only [fun j => (optimal times n j).1]
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add lim).div_const 2

theorem drop_aux {x y z a : ℝ} (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pa : 0 < a) :
    x * z / (y * (z * (1+a))) < x / y := by
  rw [div_lt_div_iff₀ (by positivity) py]
  linarith only [mul_pos (mul_pos (mul_pos px pz) py) pa]

theorem compare_scores {x y z w r : ℝ} (px : 0 < x) (py : 0 < y)
    (pz : 0 < z) (pr : 0 < r) (bounds : 0 ≤ w ∧ w ≤ 1) (low : w ≠ 1)
    :
    (1+x*z/(y*(z*(1+(1-w)*(r/z)))))/2 < (1+x/y)/2 := by
  have pa : 0 < (1-w)*(r/z) := mul_pos
    (sub_pos.mpr (lt_of_le_of_ne bounds.2 low)) (div_pos pr pz)
  linarith only [drop_aux px py pz pa]

#print axioms compare_scores

theorem compare_steps {P : Prop} (proof : P) {x y z w r a b t d : ℝ} (px : 0 < x) (py : 0 < y)
    (pz : 0 < z) (pr : 0 < r) (bounds : 0 ≤ w ∧ w ≤ 1) (low : w ≠ 1)
    (prev : a = (1+x/y)/2) (next : b = (1+t/d)/2)
    (num : t = x*z) (den : d = y*(z*(1+(1-w)*(r/z)))) : P ∧ b < a := by
  refine ⟨proof,?_⟩
  rw [prev,next,num,den]
  exact compare_scores px py pz pr bounds low

#print axioms compare_steps

theorem score_expanded :
    score times n k detector = (1 + quiet n ^ k / live times n k)/2 := by
  rw [(optimal times n k).1,fraction]

theorem live_expanded :
    live times n (k+1) =
      live times n k * (quiet n * (1+(1-weight (times k))*(Slow.reach n / quiet n))) := by
  rw [advance_live,factorization,odds,unusedWeight]

#print axioms score_expanded
#print axioms live_expanded

theorem drop_if (hn : 0 < n) (low : weight (times k) ≠ 1) :
    (Function.Injective (fun M => conditional times n M (k+1)) ∧
      ¬ Recoverable times n (k+1)) ∧
    score times n (k+1) detector < score times n k detector := by
  have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
  have fail : ¬ Recoverable times n (k+1) := fun h =>
    low ((recovery_boundary times n (k+1) hn).mp h k (Nat.lt_succ_self k))
  exact compare_steps (And.intro (finite_injective times n (k+1)) fail) (x := quiet n ^ k) (y := live times n k)
    (z := quiet n) (w := weight (times k)) (r := Slow.reach n)
    (t := quiet n ^ (k+1)) (d := live times n (k+1))
    (pow_pos (quiet_pos n) k) (Feedback.positive n times k) (quiet_pos n) r
    (interval (times k)) low (score_expanded times n k) (score_expanded times n (k+1))
    (pow_succ _ _) (live_expanded times n k)

theorem weak_pulse : weight (Slow.times n k) ≠ 1 := by
  rw [(Slow.scheduled n k).2]
  exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr
    (Slow.forecast_pos n k)))).ne

theorem separation (hn : 0 < n) :
    (Function.Injective (fun M => conditional (Slow.times n) n M (k+1)) ∧
      ¬ Recoverable (Slow.times n) n (k+1)) ∧
    score (Slow.times n) n (k+1) detector < score (Slow.times n) n k detector :=
  drop_if (Slow.times n) n k hn (weak_pulse n k)

#print axioms drop_aux
#print axioms drop_if
#print axioms weak_pulse
#print axioms recoverable_iff
#print axioms recovery_boundary
#print axioms score_limit
#print axioms separation
#print axioms fraction_bounds
#print axioms lossless_iff
#print axioms valid_detector
#print axioms detects
#print axioms seed_gap
#print axioms score_eq
#print axioms optimal

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Silence.Decode

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity

open CellGate Filter Topology

/-- Two complementary projectors on the unreported tag subspace.
False selects the symmetric combination and true the antisymmetric one. -/
def test (b : Bool) : Op Bool :=
  Matrix.of fun i j => if b && (i != j) then -(1/2) else 1/2

theorem projectors (b : Bool) :
    (test b)ᴴ = test b ∧ test b * test b = test b ∧ test b + test (!b) = 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> cases b <;> cases i <;> cases j <;>
    norm_num [test,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]

def Z (M : Op Pair) := unitaryConj (PhaseOrbit.turn phase 1) M

theorem Z_unitary : (PhaseOrbit.turn phase 1)ᴴ * PhaseOrbit.turn phase 1 = 1 :=
  PhaseOrbit.reversible phase (fun i => by simp [phase]; split <;> simp) 1

theorem Z_entry (M : Op Pair) (i j : Pair) :
    Z M i j = if i.1 = j.1 then M i j else -M i j := by
  rw [Z,tick_entry]
  cases hi : i.1 <;> cases hj : j.1 <;> simp [phase,hi,hj]

theorem twice (M : Op Pair) : Z (Z M) = M := by
  ext i j
  simp only [Z_entry]
  split <;> simp

theorem add (M N : Op Pair) : Z (M+N) = Z M + Z N := by
  ext i j
  simp only [Z_entry,Matrix.add_apply]
  split <;> ring

theorem scaleZ (c : ℂ) (M : Op Pair) : Z (c • M) = c • Z M := by
  ext i j
  simp only [Z_entry,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

variable (n : ℕ) (s : Label)

/-- Select the tag projector before discarding the private cell. -/
def select (b : Bool) (M : Op Pair) : Op Pair := Matrix.of fun i j =>
  ∑ x : Bool, ∑ y : Bool, test b y x *
    CellGate.write n s M (i,some (x,false)) (j,some (y,false))

theorem select_eq (b : Bool) (M : Op Pair) :
    select n s b M = ((hidden n s : ℂ)/2) • (if b then Z M else M) := by
  ext i j
  have sq : (Real.sqrt (hidden n s) : ℂ)^2 = (hidden n s : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (CellGate.weights n s).2.2.1]
  cases b <;> simp only [select,Matrix.of_apply,Fintype.sum_bool,CellGate.entry,CellGate.amp,test,
    Bool.false_eq_true,ite_false,ite_true,Matrix.smul_apply,smul_eq_mul,Z_entry] <;>
    cases hi : i.1 <;> cases hj : j.1 <;> simp <;> ring_nf <;> rw [sq] <;> ring

/-- Blank and symmetric outcomes leave the correction bit unchanged. -/
def keep (M : Op Pair) := CellGate.block n s M none + select n s false M
def toggleBit (M : Op Pair) := select n s true M

theorem keep_eq (M : Op Pair) :
    keep n s M = ((quiet n : ℂ) + (hidden n s : ℂ)/2) • M := by
  rw [keep,blank_block,select_eq,add_smul]
  rfl

theorem toggle_eq (M : Op Pair) :
    toggleBit n s M = ((hidden n s : ℂ)/2) • Z M := select_eq n s true M

theorem ignored (M : Op Pair) : keep n s M + toggleBit n s M = missBlock n s M := by
  rw [keep,toggleBit,add_assoc,← CellGate.miss,select_eq,select_eq,Fintype.sum_bool,
    tag_block,tag_block]
  apply congrArg (fun T => CellGate.block n s M none + T)
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [Z_entry,clip_entry] <;> ring

def label (j : ℕ) := ((Stop.reversible n)^[j]) start

def runBit (M : Op Pair) : ℕ → Bool → Op Pair
  | 0,b => if b then 0 else M
  | j+1,b => keep n (label n j) (runBit M j b) + toggleBit n (label n j) (runBit M j (!b))

theorem survival_factor (j : ℕ) :
    quiet n + hidden n (label n j) = 1 - hazard (Slow.times n) n j := by
  have e := (CellGate.weights n (label n j)).2.2.2
  rw [hazard,forward_pulse]
  exact eq_sub_of_add_eq e

theorem correct_single (A B : Op Pair) :
    keep n s A + toggleBit n s B + Z (keep n s B + toggleBit n s A) =
      ((quiet n + hidden n s : ℝ) : ℂ) • (A + Z B) := by
  rw [keep_eq,keep_eq,toggle_eq,toggle_eq,add,scaleZ,scaleZ,twice,Complex.ofReal_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem corrected (M : Op Pair) (k : ℕ) :
    runBit n M k false + Z (runBit n M k true) =
      (live (Slow.times n) n k : ℂ) • M := by
  induction k with
  | zero => simp [runBit,Z,unitaryConj,live,remaining]
  | succ k ih =>
    simp only [runBit,Bool.not_false,Bool.not_true]
    rw [correct_single,ih,survival_factor,smul_smul,advance_live,Complex.ofReal_mul,mul_comm]

theorem forget_bit (M : Op Pair) (k : ℕ) :
    runBit n M k false + runBit n M k true = pending (series (Slow.times n) n) 0 M k := by
  induction k with
  | zero => simp [runBit,pending]
  | succ k ih =>
    simp only [runBit,Bool.not_false,Bool.not_true]
    rw [add_add_add_comm,add_comm (toggleBit _ _ _),add_add_add_comm,
      ignored,ignored,← map_add,ih,pending,Nat.add_zero,series,forward_pulse,
      missBlock,LinearMap.sub_apply,LinearMap.sum_apply]
    rfl

theorem difference_single (A B : Op Pair) :
    keep n s A + toggleBit n s B - Z (keep n s B + toggleBit n s A) =
      (quiet n : ℂ) • (A - Z B) := by
  rw [keep_eq,keep_eq,toggle_eq,toggle_eq,add,scaleZ,scaleZ,twice]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem difference (M : Op Pair) (k : ℕ) :
    runBit n M k false - Z (runBit n M k true) = ((quiet n ^ k : ℝ) : ℂ) • M := by
  induction k with
  | zero => simp [runBit,Z,unitaryConj]
  | succ k ih =>
    simp only [runBit,Bool.not_false,Bool.not_true]
    rw [difference_single,ih,smul_smul,pow_succ',Complex.ofReal_mul]

theorem normalized (M : Op Pair) (k : ℕ) :
    (live (Slow.times n) n k : ℂ)⁻¹ • (runBit n M k false + Z (runBit n M k true)) = M := by
  rw [corrected,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (Feedback.positive _ _ _).ne')]

theorem parity_law (ρ : DensityMatrix Pair) (k : ℕ) :
    (runBit n ρ.mat k false).trace.re / live (Slow.times n) n k =
      (1 + Silence.fraction (Slow.times n) n k)/2 := by
  have a := congrArg (fun T : Op Pair => T.trace.re) (corrected n ρ.mat k)
  have d := congrArg (fun T : Op Pair => T.trace.re) (difference n ρ.mat k)
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,ρ.trace_eq_one,
    smul_eq_mul,mul_one,Complex.add_re,Complex.sub_re,Complex.ofReal_re] at a d
  have pos := Feedback.positive n (Slow.times n) k
  unfold Silence.fraction
  field_simp
  linarith only [a,d]

theorem matches_optimum (ρ : DensityMatrix Pair) (k : ℕ) :
    (runBit n ρ.mat k false).trace.re / live (Slow.times n) n k =
      Silence.Decode.score (Slow.times n) n k Silence.Decode.detector :=
  (parity_law n ρ k).trans (Silence.Decode.optimal _ _ _).1.symm

theorem fair_limit (hn : 0 < n) (ρ : DensityMatrix Pair) :
    Tendsto (fun k => (runBit n ρ.mat k false).trace.re / live (Slow.times n) n k)
      atTop (𝓝 (1/2)) := by
  simp only [matches_optimum]
  exact Silence.Decode.score_limit _ n hn (Slow.infinite_timing n hn)

theorem bit_entropy (hn : 0 < n) (ρ : DensityMatrix Pair) :
    Tendsto (fun k => binary ((runBit n ρ.mat k false).trace.re / live (Slow.times n) n k))
      atTop (𝓝 (Real.log 2)) := by
  have cont : Continuous binary := by unfold binary; fun_prop
  have e : binary (1/2) = Real.log 2 := by
    rw [binary,show (1:ℝ)-1/2 = 1/2 by norm_num,Real.negMulLog,one_div,Real.log_inv]
    ring
  rw [← e]
  exact cont.continuousAt.tendsto.comp (fair_limit n hn ρ)

#print axioms bit_entropy
#print axioms difference_single
#print axioms difference
#print axioms normalized
#print axioms parity_law
#print axioms matches_optimum
#print axioms fair_limit
#print axioms survival_factor
#print axioms correct_single
#print axioms corrected
#print axioms forget_bit
#print axioms projectors
#print axioms Z_unitary
#print axioms Z_entry
#print axioms twice
#print axioms add
#print axioms scaleZ
#print axioms select_eq
#print axioms keep_eq
#print axioms toggle_eq
#print axioms ignored

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity.Price

open Filter Topology CellGate

variable (n : ℕ)

def even (j : ℕ) := (1 + Silence.fraction (Slow.times n) n j)/2

def bit (j : ℕ) : ProbDist Bool where
  prob b := if b then 1 - even n j else even n j
  nonneg b := by
    obtain ⟨p,h⟩ := Silence.Decode.fraction_bounds (Slow.times n) n j
    cases b <;> simp only [even,Bool.false_eq_true,ite_true,ite_false] <;> linarith
  sum_eq_one := by simp

theorem bit_entropy_eq (j : ℕ) : shannonEntropy (bit n j) = binary (even n j) := by
  simp [shannonEntropy,bit,binary,add_comm]

theorem bit_limit (hn : 0 < n) :
    Tendsto (fun j => shannonEntropy (bit n j)) atTop (𝓝 (Real.log 2)) := by
  have e := bit_entropy n hn (seed false)
  simp only [parity_law] at e
  simp only [bit_entropy_eq,even]
  exact e

theorem bit_bound (j : ℕ) : shannonEntropy (bit n j) ≤ Real.log 2 := by
  simpa using shannonEntropy_le_log_card (bit n j)

/-- Parity only affects the sign across sectors. -/
theorem inside (M : Op Pair) (j : ℕ) (b : Bool) (x y : Pair) (h : x.1 = y.1) :
    runBit n M j b x y =
      (live (Slow.times n) n j : ℂ) * ((bit n j).prob b : ℂ) * M x y := by
  have a := congrFun (congrFun (corrected n M j) x) y
  have d := congrFun (congrFun (difference n M j) x) y
  simp only [Matrix.add_apply,Matrix.sub_apply,Z_entry,h,ite_true,
    Matrix.smul_apply,smul_eq_mul] at a d
  have l := Complex.ofReal_ne_zero.mpr (Feedback.positive n (Slow.times n) j).ne'
  cases b <;> simp only [bit,even,Silence.fraction,Bool.false_eq_true,ite_true,ite_false,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_ofNat]
  · have e := congrArg₂ (· + ·) a d
    linear_combination (norm := (field_simp; ring)) e / 2
  · have e := congrArg₂ (· - ·) a d
    linear_combination (norm := (field_simp; ring)) e / 2

theorem timeout (ρ : DensityMatrix Pair) (j : ℕ) (b : Bool) :
    (runBit n ρ.mat j b).trace.re = live (Slow.times n) n j * (bit n j).prob b := by
  have tr : ∑ i, ρ.mat i i = 1 := ρ.trace_eq_one
  simp only [Matrix.trace,Matrix.diag_apply,inside n ρ.mat j b _ _ rfl,
    ← Finset.mul_sum,tr,mul_one,← Complex.ofReal_mul,Complex.ofReal_re]

theorem tagged_hit (M : Op Pair) (j : ℕ) (b c : Bool) :
    takeBlock n (label n j) c (runBit n M j b) =
      ((bit n j).prob b : ℂ) • firstHit (series (Slow.times n) n) 0 j M c := by
  rw [firstHit,hitMap,pending_sector,Stop.symmetric,Nat.add_zero,series,forward_pulse]
  change hitMap (effect n (pulse (label n j).val)) c _ = _
  rw [hitMap]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,clip_entry,label,start]
  split
  · next h =>
    rw [inside n M j b x y (h.1.trans h.2.symm)]
    ring
  · simp

variable (p : ProbDist Bool) (k : ℕ)

/-- Save the parity on a timeout. The flag controls whether a success also logs it. -/
def side (save : Bool) : Option (Fin k × Bool) → ProbDist Bool
  | none => bit n k
  | some (j,_) => if save then bit n j else ProbDist.pointMass false

def logWith (save : Bool) : ProbDist (Option (Fin k × Bool) × Bool) where
  prob x := (logLaw (Slow.times n) n p k).prob x.1 * (side n k save x.1).prob x.2
  nonneg x := mul_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]

theorem recorded_hit (ρ : DensityMatrix Pair) (j : Fin k) (c b : Bool) :
    (logWith n (blockDist Prod.fst ρ) k true).prob (some (j,c),b) =
      (takeBlock n (label n j) c (runBit n ρ.mat j b)).trace.re := by
  rw [tagged_hit,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm,← hit_probability]
  rfl

def hitCost (j : ℕ) := mass (Slow.times n) n j * shannonEntropy (bit n j)
def extra (save : Bool) :=
  live (Slow.times n) n k * shannonEntropy (bit n k) +
    if save then ∑ j ∈ Finset.range k, hitCost n j else 0

theorem chain (save : Bool) :
    shannonEntropy (logWith n p k save) = budget (Slow.times n) n p k +
      ∑ x, (logLaw (Slow.times n) n p k).prob x * shannonEntropy (side n k save x) := by
  rw [shannonEntropy,Fintype.sum_prod_type]
  simp only [logWith,Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,ProbDist.sum_eq_one,one_mul]
  rfl

theorem entropy (save : Bool) :
    shannonEntropy (logWith n p k save) = budget (Slow.times n) n p k + extra n k save := by
  rw [chain,Fintype.sum_option,Fintype.sum_prod_type]
  cases save
  · simp [side,shannonEntropy_pointMass,extra,logLaw]
  · have row (j : Fin k) :
        ∑ c, (logLaw (Slow.times n) n p k).prob (some (j,c)) *
          shannonEntropy (side n k true (some (j,c))) = hitCost n j := by
      simp only [side,ite_true,logLaw,← Finset.sum_mul,← Finset.mul_sum,p.sum_eq_one,mul_one]
      rfl
    simp only [row,Fin.sum_univ_eq_sum_range (hitCost n) k]
    rfl

def reset (B : ThermalBath) (save : Bool) :=
  tightProcess B (logWith n p k save) (ProbDist.pointMass (none,false))

theorem heat_gap (B : ThermalBath) (save : Bool) :
    ((reset n p k B save).heat - (resetLog (Slow.times n) n B p k).heat) / B.kT =
      extra n k save := by
  rw [sub_div,reset_price]
  simp [reset,tightProcess,shannonEntropy_pointMass,entropy,mul_div_cancel_left₀ _ B.kT_pos.ne']

theorem cap (save : Bool) : extra n k save ≤ Real.log 2 := by
  let p : ProbDist Bool := ProbDist.pointMass false
  have e := chain n p k save
  rw [entropy,add_right_inj] at e
  rw [e]
  let q := logLaw (Slow.times n) n p k
  calc
    _ ≤ ∑ x, q.prob x * Real.log 2 := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by simpa using shannonEntropy_le_log_card (side n k save x))
        (q.nonneg x)
    _ = _ := by rw [← Finset.sum_mul,q.sum_eq_one,one_mul]

theorem hitCost_nn (j : ℕ) : 0 ≤ hitCost n j :=
  mul_nonneg (mul_nonneg (alive _ n j).1 (limits _ n j).1) (shannonEntropy_nonneg _)

theorem summable_cost : Summable (hitCost n) :=
  Summable.of_nonneg_of_le (hitCost_nn n)
    (fun j => mul_le_mul_of_nonneg_left (bit_bound n j)
      (mul_nonneg (alive _ n j).1 (limits _ n j).1))
    ((mass_summable (Slow.times n) n).mul_right (Real.log 2))

theorem timeout_limit (hn : 0 < n) :
    Tendsto (fun j => extra n j false) atTop (𝓝 0) := by
  simpa [extra] using (Slow.eventual_hit n hn).mul (bit_limit n hn)

theorem retained_limit (hn : 0 < n) :
    Tendsto (fun j => extra n j true) atTop (𝓝 (∑' j, hitCost n j)) := by
  simpa [extra] using (timeout_limit n hn).add (summable_cost n).hasSum.tendsto_sum_nat

theorem positive_mass (hn : 0 < n) (j : ℕ) :
    0 < mass (Slow.times n) n j ∧ 0 < Slow.forecast n j := by
  refine ⟨?_,Slow.forecast_pos n j⟩
  rw [mass,hazard,(Slow.scheduled n j).2]
  exact mul_pos (Feedback.positive _ _ _) (mul_pos (Real.exp_pos _)
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')))

theorem total_mass (hn : 0 < n) : HasSum (mass (Slow.times n) n) 1 := by
  have e := (mass_summable (Slow.times n) n).hasSum
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub (Slow.eventual_hit n hn)
  have ht := e.tendsto_sum_nat
  simp only [mass_sum] at ht
  rw [sub_zero] at lim
  rwa [tendsto_nhds_unique ht lim] at e

theorem strict_average (w H : ℕ → ℝ) (hw : HasSum w 1) (aux : ℕ → Prop)
    (support : ∀ i, 0 < w i ∧ aux i)
    (bounds : ∀ i, 0 ≤ H i ∧ H i ≤ Real.log 2) (zero : H 0 = 0)
    (lim : Tendsto H atTop (𝓝 (Real.log 2))) (sm : Summable (fun i => w i * H i)) :
    0 < (∑' i, w i * H i) ∧ (∑' i, w i * H i) < Real.log 2 := by
  have pos : ∀ i, 0 < w i := fun i => (support i).1
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · obtain ⟨j,hj⟩ := (lim.eventually (lt_mem_nhds lp)).exists
    exact (mul_pos (pos j) hj).trans_le
      (sm.le_tsum j (fun i _ => mul_nonneg (pos i).le (bounds i).1))
  · have sum : HasSum (fun i => w i * Real.log 2) (Real.log 2) := by
      simpa using hw.mul_right (Real.log 2)
    have lt : w 0 * H 0 < w 0 * Real.log 2 := by
      rw [zero,mul_zero]
      exact mul_pos (pos 0) lp
    exact hasSum_lt (fun i => mul_le_mul_of_nonneg_left (bounds i).2 (pos i).le)
      lt sm.hasSum sum

theorem initial_bit : shannonEntropy (bit n 0) = 0 := by
  rw [bit_entropy_eq]
  have e : even n 0 = 1 := by
    norm_num [even,Silence.fraction,live,remaining]
  simp [e,binary]

theorem retained_strict (hn : 0 < n) :
    0 < (∑' j, hitCost n j) ∧ (∑' j, hitCost n j) < Real.log 2 :=
  strict_average (mass (Slow.times n) n) (fun j => shannonEntropy (bit n j))
    (total_mass n hn) (fun j => 0 < Slow.forecast n j) (positive_mass n hn)
    (fun j => ⟨shannonEntropy_nonneg _,bit_bound n j⟩) (initial_bit n)
    (bit_limit n hn) (summable_cost n)

#print axioms positive_mass
#print axioms strict_average
#print axioms initial_bit
#print axioms total_mass
#print axioms retained_strict
#print axioms chain
#print axioms entropy
#print axioms heat_gap
#print axioms cap
#print axioms hitCost_nn
#print axioms summable_cost
#print axioms timeout_limit
#print axioms retained_limit
#print axioms bit_entropy_eq
#print axioms bit_limit
#print axioms bit_bound
#print axioms inside
#print axioms timeout
#print axioms tagged_hit
#print axioms recorded_hit

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity.Price

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity.Scratch

open Filter Topology CellGate

variable (times : ℕ → ℝ) (n : ℕ)

theorem rate_bounds (j : ℕ) :
    0 ≤ hazard times n j ∧ hazard times n j ≤ Slow.reach n ∧ Slow.reach n < 1 :=
  ⟨(limits times n j).1,mul_le_of_le_one_left (Slow.reach_bounds n).1
    (interval (times j)).2,(Slow.reach_bounds n).2⟩

/-- Probability of the antisymmetric outcome conditional on a miss. -/
def rate (j : ℕ) := (Slow.reach n - hazard times n j) / 2 / (1 - hazard times n j)

theorem half_aux {r a : ℝ} (h : 0 ≤ a ∧ a ≤ r ∧ r < 1) :
    0 ≤ (r-a)/2/(1-a) ∧ (r-a)/2/(1-a) ≤ 1/2 := by
  have p := sub_pos.mpr (h.2.1.trans_lt h.2.2)
  exact ⟨div_nonneg (div_nonneg (sub_nonneg.mpr h.2.1) (by norm_num)) p.le,
    (div_le_iff₀ p).mpr (by linarith [h.2.2])⟩

theorem half (j : ℕ) : 0 ≤ rate times n j ∧ rate times n j ≤ 1/2 :=
  half_aux (rate_bounds times n j)

def law (j : ℕ) : ProbDist Bool where
  prob b := if b then rate times n j else 1 - rate times n j
  nonneg b := by
    have h := half times n j
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> linarith
  sum_eq_one := by simp

theorem toggle_aux (x r a : ℝ) (h : 0 ≤ a ∧ a ≤ r ∧ r < 1) :
    x * (1-a) * ((r-a)/2/(1-a)) = (x*r-x*a)/2 := by
  have p := sub_pos.mpr (h.2.1.trans_lt h.2.2)
  rw [mul_assoc,mul_div_cancel₀ _ p.ne']
  ring

#print axioms toggle_aux

theorem toggle_mass (j : ℕ) :
    live times n (j+1) * rate times n j =
      (live times n j * Slow.reach n - mass times n j)/2 := by
  rw [advance_live,rate,mass]
  exact toggle_aux _ _ _ (rate_bounds times n j)

theorem toggle_trace (ρ : DensityMatrix Pair) (j : ℕ) :
    (toggleBit n (label n j) (pending (series (Slow.times n) n) 0 ρ.mat j)).trace.re =
      live (Slow.times n) n (j+1) * (law (Slow.times n) n j).prob true := by
  have tr (M : Op Pair) : (Z M).trace = M.trace := by simp [Matrix.trace,Z_entry]
  rw [toggle_eq,Matrix.trace_smul,tr,smul_eq_mul,Complex.mul_re,Feedback.trace_pending]
  change _ = _ * rate (Slow.times n) n j
  rw [toggle_mass,mass]
  have e : hazard (Slow.times n) n j = CellGate.seen n (label n j) := by
    rw [hazard,forward_pulse]
    rfl
  rw [e]
  simp [CellGate.hidden]
  ring

def cost (j : ℕ) := live times n (j+1) * shannonEntropy (law times n j)

def reset (B : ThermalBath) (j : ℕ) :=
  tightProcess B (law times n j) (ProbDist.pointMass false)

theorem heat (B : ThermalBath) (k : ℕ) :
    (∑ j ∈ Finset.range k, live times n (j+1) * (reset times n B j).heat) / B.kT =
      ∑ j ∈ Finset.range k, cost times n j := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc]
  simp [reset,tightProcess,shannonEntropy_pointMass,mul_div_cancel_left₀ _ B.kT_pos.ne',cost]

theorem lower_binary {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1/2) :
    x * Real.log 2 ≤ binary x := by
  have h1 : x ≤ 1 := by linarith [h.2]
  apply le_trans _ (le_add_of_nonneg_right
    (Real.negMulLog_nonneg (sub_nonneg.mpr h1) (sub_le_self 1 h.1)))
  rcases h.1.eq_or_lt with z|p
  · simp [← z]
  have le := Real.log_le_log p h.2
  rw [one_div,Real.log_inv] at le
  rw [Real.negMulLog]
  linarith only [mul_le_mul_of_nonneg_left le p.le]

theorem cost_bounds (j : ℕ) :
    0 ≤ cost times n j ∧ cost times n j ≤ live times n j * Real.log 2 ∧
    live times n j * (Slow.reach n * Real.log 2 / 2) ≤
      cost times n j + mass times n j * (Real.log 2 / 2) := by
  have l := (alive times n (j+1)).1
  have h : shannonEntropy (law times n j) = binary (rate times n j) := by
    simp [shannonEntropy,law,binary]
  have le : live times n (j+1) ≤ live times n j := by
    rw [advance_live]
    exact mul_le_of_le_one_right (alive times n j).1 (sub_le_self _ (limits times n j).1)
  unfold cost
  refine ⟨mul_nonneg l (shannonEntropy_nonneg _),mul_le_mul le
    (by simpa using shannonEntropy_le_log_card (law times n j))
    (shannonEntropy_nonneg _) (alive times n j).1,?_⟩
  have low := mul_le_mul_of_nonneg_left (lower_binary (half times n j)) l
  rw [← mul_assoc,toggle_mass] at low
  rw [h]
  linarith only [low]

theorem criterion (hn : 0 < n) :
    Summable (cost times n) ↔ Summable (live times n) := by
  constructor
  · intro small
    have r : 0 < Slow.reach n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')
    let c := Slow.reach n * Real.log 2 / 2
    have cp : 0 < c := div_pos (mul_pos r (Real.log_pos (by norm_num))) (by norm_num)
    have bound : Summable (fun j => live times n j * c) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (alive times n j).1 cp.le)
        (fun j => (cost_bounds times n j).2.2)
        (small.add ((mass_summable times n).mul_right (Real.log 2 / 2)))
    exact (bound.div_const c).congr (fun _ => mul_div_cancel_right₀ _ cp.ne')
  · intro small
    exact Summable.of_nonneg_of_le (fun j => (cost_bounds times n j).1)
      (fun j => (cost_bounds times n j).2.1) (small.mul_right (Real.log 2))

def cumulative (k : ℕ) := ∑ j ∈ Finset.range k, cost times n j

theorem divergent_iff (hn : 0 < n) :
    Tendsto (cumulative times n) atTop atTop ↔ ¬ Summable (live times n) := by
  rw [← criterion times n hn,not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => (cost_bounds times n j).1)]
  rfl

theorem slow_heat (hn : 0 < n) (B : ThermalBath) :
    Tendsto (fun k => (∑ j ∈ Finset.range k,
      live (Slow.times n) n (j+1) * (reset (Slow.times n) n B j).heat) / B.kT)
      atTop atTop := by
  simp only [heat]
  exact (divergent_iff _ n hn).mpr (slow_infinite_mean n hn)

theorem gap_limit (hn : 0 < n) (save : Bool) :
    Tendsto (fun k => cumulative (Slow.times n) n k - Price.extra n k save)
      atTop atTop := by
  have big := (divergent_iff _ n hn).mpr (slow_infinite_mean n hn)
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-Real.log 2) big)
  intro k
  rw [← sub_eq_add_neg]
  exact sub_le_sub_left (Price.cap n k save) _

theorem geometry (hn : 0 < n) {k : Vec 4} (hk : IsNull k) (rayUnit : k 0 = 1) :
    (∃ f, FitsPrice f k (cumulative times n)) ∧
    ∀ f, FitsPrice f k (cumulative times n) →
      (Tendsto (fun t => ricciSquare f (ray k t)) atTop atTop ↔
        ¬ Summable (live times n)) := by
  refine ⟨⟨_,interpolate (cost times n) (fun j => (cost_bounds times n j).1) hk rayUnit⟩,
    fun f fit => ?_⟩
  exact (geometric_iff f hk rayUnit _ fit).trans (divergent_iff times n hn)

/-- Classical correction transcript given exactly k consecutive misses. -/
def transcript (k : ℕ) : ProbDist (Fin k → Bool) :=
  ProbDist.pi (fun i : Fin k => law times n i)

theorem transcript_entropy (k : ℕ) :
    shannonEntropy (transcript times n k) =
      ∑ j ∈ Finset.range k, shannonEntropy (law times n j) := by
  rw [transcript,shannonEntropy_pi]
  exact Fin.sum_univ_eq_sum_range (fun j => shannonEntropy (law times n j)) k

/-- Average over the known first hit or timeout. Only the correction
transcript is cleared, with no side information beyond the stopping log. -/
theorem conditional_cost (k : ℕ) :
    (∑ j ∈ Finset.range k, mass times n j * shannonEntropy (transcript times n j)) +
      live times n k * shannonEntropy (transcript times n k) = cumulative times n k := by
  induction k with
  | zero => simp [transcript_entropy,cumulative]
  | succ k ih =>
    have step : shannonEntropy (transcript times n (k+1)) =
        shannonEntropy (transcript times n k) + shannonEntropy (law times n k) := by
      rw [transcript_entropy,transcript_entropy,Finset.sum_range_succ]
    have bal : mass times n k + live times n (k+1) = live times n k := by
      rw [mass,advance_live]; ring
    rw [Finset.sum_range_succ,step,cumulative,Finset.sum_range_succ]
    change _ = cumulative times n k + live times n (k+1) * shannonEntropy (law times n k)
    rw [← ih]
    linear_combination shannonEntropy (transcript times n k) * bal

def clearTape (B : ThermalBath) (k : ℕ) :=
  tightProcess B (transcript times n k) (ProbDist.pointMass (fun _ => false))

theorem tape_heat (B : ThermalBath) (k : ℕ) :
    ((∑ j ∈ Finset.range k, mass times n j * (clearTape times n B j).heat) +
      live times n k * (clearTape times n B k).heat) / B.kT = cumulative times n k := by
  rw [add_div,Finset.sum_div,← conditional_cost]
  simp only [mul_div_assoc,clearTape,tightProcess,shannonEntropy_pointMass,sub_zero,
    mul_div_cancel_left₀ _ B.kT_pos.ne']

/-- Unnormalized probe along one specified sequence of miss outcomes. -/
def pathState (M : Op Pair) (bits : ℕ → Bool) : ℕ → Op Pair
  | 0 => M
  | j+1 => if bits j then toggleBit n (label n j) (pathState M bits j)
           else keep n (label n j) (pathState M bits j)

theorem branch_weight (j : ℕ) (b : Bool) :
    (1-hazard (Slow.times n) n j) * (law (Slow.times n) n j).prob b =
      if b then CellGate.hidden n (label n j)/2
      else quiet n + CellGate.hidden n (label n j)/2 := by
  have bal := survival_factor n j
  have w : (1-hazard (Slow.times n) n j) * rate (Slow.times n) n j =
      CellGate.hidden n (label n j)/2 := by
    have e := toggle_mass (Slow.times n) n j
    rw [advance_live,mass,mul_assoc] at e
    apply mul_left_cancel₀ (Feedback.positive n (Slow.times n) j).ne'
    rw [e]
    have h : hazard (Slow.times n) n j = CellGate.seen n (label n j) := by
      rw [hazard,forward_pulse]; rfl
    rw [h,CellGate.hidden]
    ring
  cases b
  · simp only [law,Bool.false_eq_true,ite_false,mul_sub,mul_one,w]
    linarith only [bal]
  · exact w

theorem path_entry (M : Op Pair) (bits : ℕ → Bool) (x y : Pair) (h : x.1 = y.1) (k : ℕ) :
    pathState n M bits k x y =
      ((live (Slow.times n) n k *
        (∏ i ∈ Finset.range k, (law (Slow.times n) n i).prob (bits i)) : ℝ) : ℂ) * M x y := by
  induction k with
  | zero => simp [pathState,live,remaining]
  | succ k ih =>
    rw [pathState,advance_live,Finset.prod_range_succ,mul_mul_mul_comm,
      branch_weight]
    cases hb : bits k <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,toggle_eq,keep_eq,Matrix.smul_apply,
        smul_eq_mul,Z_entry,h,ih,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,
        Complex.ofReal_ofNat] <;> ring

theorem path_probability (ρ : DensityMatrix Pair) (bits : ℕ → Bool) (k : ℕ) :
    (pathState n ρ.mat bits k).trace.re = live (Slow.times n) n k *
      (transcript (Slow.times n) n k).prob (fun i => bits i) := by
  have tr : ∑ i, ρ.mat i i = 1 := ρ.trace_eq_one
  simp only [Matrix.trace,Matrix.diag_apply,path_entry n ρ.mat bits _ _ rfl,
    ← Finset.mul_sum,tr,mul_one,Complex.ofReal_re,transcript,ProbDist.pi]
  rw [Fin.prod_univ_eq_prod_range (fun j => (law (Slow.times n) n j).prob (bits j)) k]

theorem path_hit (M : Op Pair) (bits : ℕ → Bool) (k : ℕ) (c : Bool) :
    takeBlock n (label n k) c (pathState n M bits k) =
      ((transcript (Slow.times n) n k).prob (fun i => bits i) : ℂ) •
        firstHit (series (Slow.times n) n) 0 k M c := by
  rw [firstHit,hitMap,pending_sector,Stop.symmetric,Nat.add_zero,series,forward_pulse]
  change hitMap (effect n (pulse (label n k).val)) c _ = _
  rw [hitMap]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,clip_entry,label,start]
  split
  · next h =>
    rw [path_entry n M bits x y (h.1.trans h.2.symm)]
    simp only [transcript,ProbDist.pi,Fin.prod_univ_eq_prod_range
      (fun j => (law (Slow.times n) n j).prob (bits j)) k,Complex.ofReal_mul]
    ring
  · simp

#print axioms path_hit
#print axioms branch_weight
#print axioms path_entry
#print axioms path_probability
#print axioms transcript_entropy
#print axioms conditional_cost
#print axioms tape_heat
#print axioms divergent_iff
#print axioms slow_heat
#print axioms gap_limit
#print axioms geometry
#print axioms rate_bounds
#print axioms half_aux
#print axioms half
#print axioms toggle_mass
#print axioms toggle_trace
#print axioms heat
#print axioms lower_binary
#print axioms cost_bounds
#print axioms criterion

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Parity.Scratch

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Reuse

open CellGate Filter Topology
open scoped Kronecker

/-- A two-level reflection swaps the normalized miss amplitude with the blank.
It acts as the identity on the reporting subspace. -/
def mix (a d : ℝ) (b : Bool) : Op Slot := Matrix.of fun x y =>
  if x = none then
    if y = none then (a : ℂ) else if y = some (b,false) then d else 0
  else if x = some (b,false) then
    if y = none then (d : ℂ) else if y = some (b,false) then -(a : ℂ) else 0
  else if x = y then 1 else 0

theorem row (a d : ℝ) (b : Bool) (x : Slot) (f : Slot → ℂ) :
    ∑ y, mix a d b x y * f y =
      if x = none then a * f none + d * f (some (b,false))
      else if x = some (b,false) then d * f none - a * f (some (b,false))
      else f x := by
  by_cases h : x = none
  · subst x
    simp [mix,ite_mul,Fintype.sum_option]
  by_cases e : x = some (b,false)
  · subst x
    simp [mix,ite_mul,Fintype.sum_option,sub_eq_add_neg]
  simp only [mix,Matrix.of_apply,h,e,ite_false,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem adj (a d : ℝ) (b : Bool) (x y : Slot) :
    star (mix a d b y x) = mix a d b x y := by
  simp only [mix,Matrix.of_apply]
  by_cases hx : x = none
  · subst x; by_cases h : y = none <;> simp [h]; split <;> simp
  by_cases hy : y = none
  · subst y; simp [hx]; split <;> simp
  by_cases ht : x = some (b,false)
  · subst x; simp [hy,eq_comm]; split <;> simp
  by_cases hu : y = some (b,false)
  · subst y; simp [hx,ht]
  simp [hx,hy,ht,hu,eq_comm]

theorem invol (a d : ℝ) (norm : a*a + d*d = 1) (b : Bool) (x y : Slot) :
    ∑ z, mix a d b x z * mix a d b z y = if x = y then 1 else 0 := by
  have e : (a : ℂ)*a + (d : ℂ)*d = 1 := by exact_mod_cast norm
  rw [row a d b x (fun z => mix a d b z y)]
  by_cases hx : x = none
  · subst x
    by_cases h : y = none
    · subst y; simpa [mix] using e
    by_cases t : y = some (b,false)
    · subst y; simp [mix]; ring
    simp [mix,h,t,Ne.symm h]
  by_cases ht : x = some (b,false)
  · subst x
    by_cases h : y = none
    · subst y; simp [mix]; ring
    by_cases t : y = some (b,false)
    · subst y; simp [mix]; linear_combination e
    simp [mix,h,t,Ne.symm t]
  simp [mix,hx,ht]

variable (n : ℕ) (s : Label)

def length := Real.sqrt (quiet n + CellGate.hidden n s)
def a := Real.sqrt (quiet n) / length n s
def coeffD := Real.sqrt (CellGate.hidden n s) / length n s

theorem length_aux (q u : ℝ) (hq : 0 < q) (hu : 0 ≤ u) :
    Real.sqrt (q+u) ≠ 0 :=
  (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hq hu)).ne'

#print axioms length_aux

theorem length_pos : length n s ≠ 0 :=
  length_aux _ _ (Silence.quiet_pos n) (CellGate.weights n s).2.2.1

theorem norm_eq : a n s * a n s + coeffD n s * coeffD n s = 1 := by
  have h := CellGate.weights n s
  have p := length_pos n s
  rw [a,coeffD,div_mul_div_comm,div_mul_div_comm,← add_div,
    Real.mul_self_sqrt h.1,Real.mul_self_sqrt h.2.2.1,
    div_eq_one_iff_eq (mul_ne_zero p p)]
  exact (Real.mul_self_sqrt (add_nonneg h.1 h.2.2.1)).symm

theorem undo_column (b : Bool) (x : Slot) :
    ∑ y, mix (a n s) (coeffD n s) b x y * (amp n s b y : ℂ) =
      if x = none then (length n s : ℂ)
      else if x = some (b,false) then 0 else (amp n s b x : ℂ) := by
  rw [row _ _ _ _ (fun y => (amp n s b y : ℂ))]
  have e : a n s * length n s = Real.sqrt (quiet n) :=
    div_mul_cancel₀ _ (length_pos n s)
  have f : coeffD n s * length n s = Real.sqrt (CellGate.hidden n s) :=
    div_mul_cancel₀ _ (length_pos n s)
  have h : (a n s : ℂ)*a n s + (coeffD n s : ℂ)*coeffD n s = 1 := by exact_mod_cast norm_eq n s
  split
  · simp only [amp,ite_true,Bool.false_eq_true,ite_false,← e,← f,Complex.ofReal_mul]
    linear_combination (length n s : ℂ) * h
  split
  · simp only [amp,ite_true,Bool.false_eq_true,ite_false,← e,← f,Complex.ofReal_mul]
    ring
  rfl

def clean : Op (Pair × Slot) := Matrix.of fun x y =>
  if x.1 = y.1 then mix (a n s) (coeffD n s) x.1.1 x.2 y.2 else 0

theorem clean_adj : (clean n s)ᴴ = clean n s := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j; simp [clean,Matrix.conjTranspose_apply,adj]
  simp [clean,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem clean_square : clean n s * clean n s = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,clean,ite_mul,mul_ite,
      Matrix.one_apply] using invol _ _ (norm_eq n s) i.1 x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,clean,ite_mul,mul_ite,h]

def combined := clean n s * CellGate.gate n s

theorem combined_unitary : (combined n s)ᴴ * combined n s = 1 := by
  rw [combined,Matrix.conjTranspose_mul,clean_adj,Matrix.mul_assoc,← Matrix.mul_assoc
    (clean n s),clean_square,Matrix.one_mul,(CellGate.unitary n s).2]

def out (b : Bool) (x : Slot) : ℂ :=
  if x = none then (length n s : ℂ)
  else if x = some (b,false) then 0 else (amp n s b x : ℂ)

theorem combined_column (i j : Pair) (x : Slot) :
    combined n s (i,x) (j,none) = if i = j then out n s i.1 x else 0 := by
  by_cases h : i = j
  · subst j
    simpa [combined,Matrix.mul_apply,Fintype.sum_prod_type,clean,CellGate.gate,ite_mul,mul_ite,
      CellGate.column,out] using undo_column n s i.1 x
  simp [combined,Matrix.mul_apply,Fintype.sum_prod_type,clean,CellGate.gate,ite_mul,mul_ite,h]

def ready (M : Op Pair) := M ⊗ₖ basisStateMat (none : Slot)

def evolve (X : Op (Pair × Slot)) := unitaryConj (combined n s) X

theorem evolved (M : Op Pair) (i j : Pair) (x y : Slot) :
    evolve n s (ready M) (i,x) (j,y) =
      out n s i.1 x * M i j * star (out n s j.1 y) := by
  simp [evolve,ready,unitaryConj,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,ite_and,mul_ite,ite_mul,combined_column,apply_ite (starRingEnd ℂ)]

def privateSlot : Slot → Prop
  | none => True
  | some (_,flag) => flag = false

open Classical in
def noReport (X : Op (Pair × Slot)) : Op (Pair × Slot) :=
  Matrix.of fun x y => if privateSlot x.2 ∧ privateSlot y.2 then X x y else 0

def reported (X : Op (Pair × Slot)) (b : Bool) : Op Pair :=
  Matrix.of fun i j => X (i,some (b,true)) (j,some (b,true))

theorem private_zero (b c : Bool) : out n s b (some (c,false)) = 0 := by
  by_cases e : b = c
  · subst c; simp [out]
  simp [out,amp,e]

theorem fresh (M : Op Pair) :
    noReport (evolve n s (ready M)) =
      ready (((quiet n + CellGate.hidden n s : ℝ) : ℂ) • M) := by
  have sq : (length n s : ℂ) * (length n s : ℂ) =
      ((quiet n + CellGate.hidden n s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,length,Real.mul_self_sqrt
      (add_nonneg (CellGate.weights n s).1 (CellGate.weights n s).2.2.1)]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [noReport,Matrix.of_apply,evolved]
  simp only [ready,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,Matrix.smul_apply,smul_eq_mul]
  have z (b : Bool) : out n s b none = (length n s : ℂ) := rfl
  rcases x with _|⟨c,_|_⟩ <;> rcases y with _|⟨d,_|_⟩ <;>
    simp [privateSlot,private_zero,z]
  rw [mul_right_comm,sq,Complex.ofReal_add]

theorem same_report (M : Op Pair) (b : Bool) :
    reported (evolve n s (ready M)) b = takeBlock n s b M := by
  rw [← CellGate.hit]
  ext i j
  simp [reported,evolved,CellGate.block,CellGate.entry,out]

/-- No fresh cell enters this recursion. Only the public flag is measured. -/
def waiting (M : Op Pair) : ℕ → Op (Pair × Slot)
  | 0 => ready M
  | j+1 => noReport (evolve n (Parity.label n j) (waiting M j))

def output (M : Op Pair) (j : ℕ) (b : Bool) :=
  reported (evolve n (Parity.label n j) (waiting n M j)) b

theorem reuse (M : Op Pair) (k : ℕ) :
    waiting n M k = ready ((live (Slow.times n) n k : ℂ) • M) := by
  induction k with
  | zero => simp [waiting,live,remaining]
  | succ k ih =>
    rw [waiting,ih,fresh,Parity.survival_factor,smul_smul,advance_live,
      Complex.ofReal_mul,mul_comm]

theorem recovered (M : Op Pair) (k : ℕ) :
    (live (Slow.times n) n k : ℂ)⁻¹ • waiting n M k = ready M := by
  rw [reuse]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [ready,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,mul_assoc]
  rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Feedback.positive _ _ _).ne')]

theorem same_first (M : Op Pair) (j : ℕ) (b : Bool) :
    output n M j b = firstHit (series (Slow.times n) n) 0 j M b := by
  rw [output,reuse,same_report,firstHit,hitMap,pending_sector,Stop.symmetric,
    Nat.add_zero,series,forward_pulse]
  change hitMap (effect n (pulse (Parity.label n j).val)) b _ = _
  rw [hitMap]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,clip_entry,Parity.label,start]
  split <;> simp

theorem registered (hn : 0 < n) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun k => (∑ b, ∑ m ∈ Finset.range k, output n ρ.mat m b) i j)
      atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  simp only [same_first]
  exact Slow.registers n hn 0 ρ i j

theorem same_log (ρ : DensityMatrix Pair) (k : ℕ) (j : Fin k) (b : Bool) :
    (output n ρ.mat j b).trace.re =
      (logLaw (Slow.times n) n (blockDist Prod.fst ρ) k).prob (some (j,b)) := by
  rw [same_first,hit_probability]

/-- The measured alphabet has just two sector reports and a common miss. -/
def flag : Slot → Option Bool
  | none => none
  | some (b,f) => if f then some b else none

def projector (r : Option Bool) : Op (Pair × Slot) :=
  blockProj (fun x => flag x.2) r

theorem resolution : ∑ r, projector r = 1 :=
  sum_blockProj (fun x : Pair × Slot => flag x.2)

theorem compression (X : Op (Pair × Slot)) :
    projector none * X * projector none = noReport X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rcases x with _|⟨b,_|_⟩ <;> rcases y with _|⟨c,_|_⟩ <;>
    simp [projector,blockProj,Matrix.diagonal_mul,Matrix.mul_diagonal,flag,noReport,privateSlot]

theorem public_block (X : Op (Pair × Slot)) (b : Bool) :
    trMem (projector (some b) * X * projector (some b)) = reported X b := by
  ext i j
  cases b <;> simp [trMem,projector,blockProj,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Fintype.sum_option,Fintype.sum_prod_type,flag,reported]

theorem same_timeout (ρ : DensityMatrix Pair) (k : ℕ) :
    (waiting n ρ.mat k).trace.re =
      (logLaw (Slow.times n) n (blockDist Prod.fst ρ) k).prob none := by
  have tr : ∑ i, ρ.mat i i = 1 := ρ.trace_eq_one
  rw [reuse]
  simp [ready,Matrix.trace,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    basisStateMat,Matrix.single_apply,← Finset.mul_sum,tr,logLaw]

#print axioms resolution
#print axioms compression
#print axioms public_block
#print axioms same_timeout
#print axioms reuse
#print axioms recovered
#print axioms same_first
#print axioms registered
#print axioms same_log
#print axioms evolved
#print axioms private_zero
#print axioms fresh
#print axioms same_report
#print axioms clean_adj
#print axioms clean_square
#print axioms combined_unitary
#print axioms combined_column
#print axioms row
#print axioms adj
#print axioms invol
#print axioms length_pos
#print axioms norm_eq
#print axioms undo_column

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Reuse

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Deferred

open CellGate Filter Topology
open scoped Kronecker

/-- Only the blank and the two sector tags are used. -/
def frame (u : ℝ) : Op (Pair × Slot) := Matrix.of fun x y =>
  if x.1 = y.1 then Reuse.mix (Real.sqrt u) (Real.sqrt (1-u)) x.1.1 x.2 y.2 else 0

theorem adj (u : ℝ) : (frame u)ᴴ = frame u := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j; simp [frame,Matrix.conjTranspose_apply,Reuse.adj]
  simp [frame,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem square {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1) : frame u * frame u = 1 := by
  have norm : Real.sqrt u * Real.sqrt u + Real.sqrt (1-u) * Real.sqrt (1-u) = 1 := by
    rw [Real.mul_self_sqrt h.1,Real.mul_self_sqrt (sub_nonneg.mpr h.2)]
    ring
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,frame,ite_mul,mul_ite,
      Matrix.one_apply] using Reuse.invol _ _ norm i.1 x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,frame,ite_mul,mul_ite,e]

def state (u : ℝ) (M : Op Pair) := unitaryConj (frame u) (Reuse.ready M)

def column (u : ℝ) (b : Bool) (x : Slot) : ℂ :=
  if x = none then Real.sqrt u else if x = some (b,false) then Real.sqrt (1-u) else 0

theorem entry (u : ℝ) (M : Op Pair) (i j : Pair) (x y : Slot) :
    state u M (i,x) (j,y) = column u i.1 x * M i j * star (column u j.1 y) := by
  have col (i j : Pair) (x : Slot) :
      frame u (i,x) (j,none) = if i = j then column u i.1 x else 0 := by
    by_cases h : x = none
    · simp [frame,column,Reuse.mix,h]
    simp [frame,column,Reuse.mix,h]
  simp [state,Reuse.ready,unitaryConj,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,basisStateMat,
    Matrix.single_apply,ite_and,mul_ite,ite_mul,col,apply_ite (starRingEnd ℂ)]

theorem initial (M : Op Pair) : state 1 M = Reuse.ready M := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [entry]
  by_cases hx : x = none <;> by_cases hy : y = none <;>
    simp [column,Reuse.ready,Matrix.kroneckerMap_apply,basisStateMat,Matrix.single_apply,hx,hy] <;> grind

variable (n : ℕ)

/-- The update depends only on the current controller value, independently
of the eventual readout cutoff. -/
def step (u : ℝ) := frame (update n u) * frame u

theorem unitary {u : ℝ} (h : 0 < u ∧ u ≤ 1) : (step n u)ᴴ * step n u = 1 := by
  have v := And.intro (update_pos n h.1).le ((update_bounds n h.1).2.trans h.2)
  rw [step,Matrix.conjTranspose_mul,adj,adj,Matrix.mul_assoc,← Matrix.mul_assoc
    (frame (update n u)),square v,Matrix.one_mul,square ⟨h.1.le,h.2⟩]

theorem advance {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1) (M : Op Pair) :
    unitaryConj (step n u) (state u M) = state (update n u) M := by
  have e : step n u * frame u = frame (update n u) := by
    rw [step,Matrix.mul_assoc,square h,Matrix.mul_one]
  rw [state,state,unitaryConj,unitaryConj,unitaryConj]
  simp only [← Matrix.mul_assoc,e]
  rw [Matrix.mul_assoc,← Matrix.conjTranspose_mul,e]

def run (M : Op Pair) : ℕ → Op (Pair × Slot)
  | 0 => Reuse.ready M
  | k+1 => unitaryConj (step n ((update n)^[k] 1)) (run M k)

theorem coherent (M : Op Pair) (k : ℕ) :
    run n M k = state (live (Slow.times n) n k) M := by
  induction k with
  | zero => simp [run,live,remaining,initial]
  | succ k ih =>
    rw [run,ih,trajectory,← Slow.realized,advance n (alive _ _ _),
      Slow.realized,Slow.realized,Slow.forecast]
    rfl

def readBlock (X : Op (Pair × Slot)) (x : Slot) : Op Pair :=
  Matrix.of fun i j => X (i,x) (j,x)

theorem timeout (M : Op Pair) (k : ℕ) :
    readBlock (run n M k) none = (live (Slow.times n) n k : ℂ) • M := by
  ext i j
  simp only [readBlock,Matrix.of_apply,coherent,entry,column,ite_true,Matrix.smul_apply,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (alive _ _ _).1]

theorem pooled (M : Op Pair) (k : ℕ) (b : Bool) :
    readBlock (run n M k) (some (b,false)) =
      ∑ j ∈ Finset.range k, Reuse.output n M j b := by
  simp only [Reuse.same_first]
  change _ = collected (series (Slow.times n) n) 0 k M b
  rw [collected_eq,Stop.symmetric]
  ext i j
  simp only [readBlock,Matrix.of_apply,coherent,entry,column,reduceCtorEq,ite_false,
    Option.some.injEq,Prod.mk.injEq,and_true,Matrix.smul_apply,smul_eq_mul,clip_entry]
  by_cases hi : i.1 = b
  · by_cases hj : j.1 = b
    · simp only [hi,hj,ite_true,and_self,Complex.star_def,Complex.conj_ofReal]
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr
        (alive _ _ _).2),Complex.ofReal_sub,Complex.ofReal_one]
    · simp [hj,Ne.symm hj]
  · simp [hi,Ne.symm hi]

theorem unused (M : Op Pair) (k : ℕ) (b : Bool) :
    readBlock (run n M k) (some (b,true)) = 0 := by
  ext i j
  simp [readBlock,coherent,entry,column]

theorem registered (hn : 0 < n) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun k => (∑ b, readBlock (run n ρ.mat k) (some (b,false))) i j)
      atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  simp only [pooled]
  exact Reuse.registered n hn ρ i j

variable (p : ProbDist Bool)

def law (k : ℕ) : ProbDist (Option Bool) where
  prob
    | none => live (Slow.times n) n k
    | some b => (1-live (Slow.times n) n k) * p.prob b
  nonneg x := by
    cases x
    · exact (alive _ _ _).1
    · exact mul_nonneg (sub_nonneg.mpr (alive _ _ _).2) (p.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp only [← Finset.mul_sum,p.sum_eq_one,mul_one]
    ring

theorem sector_prob (ρ : DensityMatrix Pair) (k : ℕ) (b : Bool) :
    (readBlock (run n ρ.mat k) (some (b,false))).trace.re =
      (law n (blockDist Prod.fst ρ) k).prob (some b) := by
  rw [pooled]
  simp only [Reuse.same_first]
  change (collected (series (Slow.times n) n) 0 k ρ.mat b).trace.re = _
  rw [collected_eq,Stop.symmetric,Matrix.trace_smul,smul_eq_mul,clipSector,
    ← trace_blockProj_mul_eq_sandwich,← blockDist_prob_ofReal,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem none_prob (ρ : DensityMatrix Pair) (k : ℕ) :
    (readBlock (run n ρ.mat k) none).trace.re =
      (law n (blockDist Prod.fst ρ) k).prob none := by
  rw [timeout,Matrix.trace_smul,ρ.trace_eq_one,smul_eq_mul,mul_one,Complex.ofReal_re]
  rfl

def price (k : ℕ) := shannonEntropy (law n p k)

theorem split_price (k : ℕ) :
    price n p k = binary (live (Slow.times n) n k) +
      (1-live (Slow.times n) n k) * shannonEntropy p := by
  rw [price,shannonEntropy,Fintype.sum_option]
  simp only [law,Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,p.sum_eq_one,one_mul,binary,shannonEntropy]
  ring

def reset (B : ThermalBath) (k : ℕ) :=
  tightProcess B (law n p k) (ProbDist.pointMass none)

theorem heat (B : ThermalBath) (k : ℕ) :
    (reset n p B k).heat / B.kT = price n p k := by
  simp [reset,tightProcess,shannonEntropy_pointMass,price,mul_div_cancel_left₀ _ B.kT_pos.ne']

theorem price_limit (hn : 0 < n) :
    Tendsto (price n p) atTop (𝓝 (shannonEntropy p)) := by
  have t := Slow.eventual_hit n hn
  have cont : Continuous binary := by unfold binary; fun_prop
  have h := (cont.continuousAt.tendsto.comp t).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub t).mul_const (shannonEntropy p))
  have z : binary 0 = 0 := by simp [binary]
  simp only [Function.comp_def,z,sub_zero,one_mul,zero_add] at h
  exact h.congr (fun k => (split_price n p k).symm)

theorem heat_gap (hn : 0 < n) (B : ThermalBath) :
    Tendsto (fun j => ((resetLog (Slow.times n) n B p j).heat - (reset n p B j).heat) / B.kT)
      atTop atTop := by
  have big := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (timing_nonneg (Slow.times n) n)).mp (Slow.infinite_timing n hn)
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-Real.log 3) big)
  intro j
  rw [sub_div,reset_price,heat,split_budget,← sub_eq_add_neg]
  have bound : price n p j ≤ Real.log 3 := by
    simpa [price] using shannonEntropy_le_log_card (law n p j)
  exact sub_le_sub (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (alive _ _ _).2) (shannonEntropy_nonneg _))) bound

theorem overshoot_aux {x H : ℝ} (pos : 0 < x) (le : x ≤ 1) (low : x < Real.exp (-H)) :
    H < binary x + (1-x)*H := by
  have small := Real.log_lt_log pos low
  rw [Real.log_exp] at small
  have nn := Real.negMulLog_nonneg (sub_nonneg.mpr le) (sub_le_self _ pos.le)
  unfold binary
  rw [Real.negMulLog]
  linarith only [mul_lt_mul_of_pos_left small pos,nn]

theorem overshoot (hn : 0 < n) :
    ∀ᶠ j in atTop, shannonEntropy p < price n p j := by
  filter_upwards [(Slow.eventual_hit n hn).eventually
    (gt_mem_nhds (Real.exp_pos (-shannonEntropy p)))] with j low
  rw [split_price]
  exact overshoot_aux (Feedback.positive _ _ _) (alive _ _ _).2 low

theorem price_mono (q : ℕ → ℝ) (f : Profile) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) (fit : FitsPrice f k q) : Monotone q := by
  intro i j hij
  have le := speed_monotone f hk rayUnit fit.2 (show (i:ℝ)+1 ≤ (j:ℝ)+1 from
    add_le_add_left (Nat.cast_le.mpr hij) _)
  rw [matched_speed f hk rayUnit q fit.1,matched_speed f hk rayUnit q fit.1] at le
  exact le_of_add_le_add_right le

/-- Single-cutoff entropy cannot serve as cumulative area production
under the null convergence condition. -/
theorem no_match (hn : 0 < n) (f : Profile) {k : Vec 4}
    (hk : IsNull k) (rayUnit : k 0 = 1) : ¬ FitsPrice f k (price n p) := by
  intro fit
  obtain ⟨j,hj⟩ := (overshoot n p hn).exists
  have mono := price_mono _ f hk rayUnit fit
  exact hj.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds (price_limit n p hn)
    (eventually_atTop.2 ⟨j,fun _ le => mono le⟩))

#print axioms heat_gap
#print axioms overshoot_aux
#print axioms overshoot
#print axioms price_mono
#print axioms no_match
#print axioms unused
#print axioms registered
#print axioms sector_prob
#print axioms none_prob
#print axioms split_price
#print axioms heat
#print axioms price_limit
#print axioms adj
#print axioms square
#print axioms entry
#print axioms initial
#print axioms unitary
#print axioms advance
#print axioms coherent
#print axioms timeout
#print axioms pooled

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.Deferred

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History

open Filter Topology

abbrev Log (k : ℕ) := Option (Fin k × Bool)
abbrev Space (k : ℕ) := Pair × Log k

variable (times : ℕ → ℝ) (n k : ℕ)

/-- Existing time slots pass through untouched. Only the waiting amplitude
splits between another wait and the new sector-labelled time slot. -/
def extend (v : Space k → ℂ) : Space (k+1) → ℂ
  | (i,none) => Real.sqrt (1-hazard times n k) * v (i,none)
  | (i,some (j,b)) => Fin.lastCases
      (if i.1 = b then (Real.sqrt (hazard times n k) : ℂ) * v (i,none) else 0)
      (fun r => v (i,some (r,b))) j

theorem old (v : Space k → ℂ) (i : Pair) (r : Fin k) (b : Bool) :
    extend times n k v (i,some (r.castSucc,b)) = v (i,some (r,b)) := by
  simp [extend]

theorem newest (v : Space k → ℂ) (i : Pair) (b : Bool) :
    extend times n k v (i,some (Fin.last k,b)) =
      if i.1 = b then (Real.sqrt (hazard times n k) : ℂ) * v (i,none) else 0 := by
  simp [extend]

theorem split_inner {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (x y : ℂ) :
    star ((Real.sqrt (1-r) : ℂ)*x) * ((Real.sqrt (1-r) : ℂ)*y) +
    star ((Real.sqrt r : ℂ)*x) * ((Real.sqrt r : ℂ)*y) = star x * y := by
  have a : (Real.sqrt (1-r) : ℂ)^2 = 1 - (r : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h.2),Complex.ofReal_sub,
      Complex.ofReal_one]
  have b : (Real.sqrt r : ℂ)^2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt h.1]
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
  linear_combination (conj x * y) * a + (conj x * y) * b

theorem preserves (v w : Space k → ℂ) :
    (∑ x, star (extend times n k v x) * extend times n k w x) =
      ∑ x, star (v x) * w x := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun x : Space k => star (v x) * w x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option,Fintype.sum_option (f := fun x : Log k => star (v (i,x)) * w (i,x))]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [old,newest]
  have last : ∑ b : Bool, star (if i.1 = b then (Real.sqrt (hazard times n k) : ℂ) *
        v (i,none) else 0) * (if i.1 = b then (Real.sqrt (hazard times n k) : ℂ) *
        w (i,none) else 0) =
      star ((Real.sqrt (hazard times n k) : ℂ) * v (i,none)) *
        ((Real.sqrt (hazard times n k) : ℂ) * w (i,none)) := by
    cases hi : i.1 <;> simp
  rw [last]
  simp only [extend]
  linear_combination split_inner (limits times n k) (v (i,none)) (w (i,none))

def amplitude (b : Bool) : Log k → ℝ
  | none => Real.sqrt (live times n k)
  | some (j,c) => if b = c then Real.sqrt (mass times n j) else 0

def encode : Matrix (Space k) Pair ℂ := Matrix.of fun x i =>
  if x.1 = i then (amplitude times n k i.1 x.2 : ℂ) else 0

theorem next (i : Pair) (x : Space (k+1)) :
    encode times n (k+1) x i = extend times n k (fun y => encode times n k y i) x := by
  rcases x with ⟨z,_|⟨j,b⟩⟩
  · simp only [extend,encode,Matrix.of_apply,amplitude,advance_live,
      Real.sqrt_mul (alive times n k).1,Complex.ofReal_mul]
    split <;> ring
  · induction j using Fin.lastCases with
    | cast j => rw [old]; rfl
    | last =>
      rw [newest]
      by_cases h : z = i
      · subst z
        simp only [encode,Matrix.of_apply,ite_true,amplitude,Fin.val_last,mass,
          Real.sqrt_mul (alive times n k).1]
        split <;> simp [mul_comm]
      simp [encode,h]

theorem isometry : (encode times n k)ᴴ * encode times n k = 1 := by
  induction k with
  | zero =>
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (j,none)]
    · by_cases e : j = i
      · subst j; simp [Matrix.conjTranspose_apply,encode,amplitude,live,remaining]
      simp [Matrix.conjTranspose_apply,encode,e,Ne.symm e]
    · rintro ⟨z,_|⟨r,b⟩⟩ _ h
      · simp at h
        simp [encode,h]
      · exact Fin.elim0 r
    · simp
  | succ k ih =>
    ext i j
    rw [← ih,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,next]
    exact preserves times n k (fun y => encode times n k y i) (fun y => encode times n k y j)

def joint (M : Op Pair) := encode times n k * M * (encode times n k)ᴴ

theorem undo (M : Op Pair) :
    (encode times n k)ᴴ * joint times n k M * encode times n k = M := by
  rw [joint]
  simp only [← Matrix.mul_assoc,isometry,Matrix.one_mul]
  rw [Matrix.mul_assoc,isometry,Matrix.mul_one]

open scoped ComplexOrder in
theorem physical (ρ : DensityMatrix Pair) :
    ∃ σ : DensityMatrix (Space k), σ.mat = joint times n k ρ.mat := by
  refine ⟨⟨_,ρ.posSemidef.mul_mul_conjTranspose_same (encode times n k),?_⟩,rfl⟩
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,isometry,Matrix.one_mul,ρ.trace_eq_one]

theorem entry (M : Op Pair) (i j : Pair) (x y : Log k) :
    joint times n k M (i,x) (j,y) =
      (amplitude times n k i.1 x : ℂ) * M i j * (amplitude times n k j.1 y : ℂ) := by
  rw [joint,Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [encode,Matrix.conjTranspose_apply]
    · intro z _ h; simp [encode,Ne.symm h]
    · simp
  · intro z _ h; simp [encode,Matrix.conjTranspose_apply,Ne.symm h]
  · simp

def readBlock (M : Op Pair) (x : Log k) : Op Pair :=
  Matrix.of fun i j => joint times n k M (i,x) (j,x)

theorem waiting (M : Op Pair) :
    readBlock times n k M none = (live times n k : ℂ) • M := by
  ext i j
  simp only [readBlock,Matrix.of_apply,entry,amplitude,Matrix.smul_apply,smul_eq_mul]
  rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (alive _ _ _).1]

theorem hit (M : Op Pair) (r : Fin k) (b : Bool) :
    readBlock times n k M (some (r,b)) = firstHit (series times n) 0 r M b := by
  have pos : 0 ≤ mass times n r :=
    mul_nonneg (alive times n r).1 (limits times n r).1
  rw [firstHit,hitMap,pending_sector,Stop.symmetric,smul_smul,Nat.add_zero,series,
    chance_eq,mul_comm,← Complex.ofReal_mul]
  change _ = (mass times n r : ℂ) • clipSector b M
  ext i j
  simp only [readBlock,Matrix.of_apply,entry,amplitude,Matrix.smul_apply,smul_eq_mul,clip_entry]
  by_cases hi : i.1 = b
  · by_cases hj : j.1 = b
    · simp only [hi,hj,ite_true,and_self]
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt pos]
    · simp [hj]
  · simp [hi]

theorem law (ρ : DensityMatrix Pair) (x : Log k) :
    (readBlock times n k ρ.mat x).trace.re =
      (logLaw times n (blockDist Prod.fst ρ) k).prob x := by
  rcases x with _|⟨r,b⟩
  · rw [waiting,Matrix.trace_smul,ρ.trace_eq_one,smul_eq_mul,mul_one,Complex.ofReal_re]
    rfl
  · rw [hit,hit_probability]

theorem persistent (M : Op Pair) (r : Fin k) (b : Bool) :
    readBlock times n (k+1) M (some (r.castSucc,b)) =
      readBlock times n k M (some (r,b)) := by
  rw [hit,hit]
  rfl

theorem pooled (M : Op Pair) (b : Bool) :
    (∑ r : Fin k, readBlock (Slow.times n) n k M (some (r,b))) =
      Deferred.readBlock (Deferred.run n M k) (some (b,false)) := by
  rw [Deferred.pooled,← Fin.sum_univ_eq_sum_range (fun j => Reuse.output n M j b) k]
  simp only [hit,Reuse.same_first]

theorem timeout (M : Op Pair) :
    readBlock (Slow.times n) n k M none =
      Deferred.readBlock (Deferred.run n M k) none := by
  rw [waiting,Deferred.timeout]

theorem quantum_limit (hn : 0 < n) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun m => (∑ b, ∑ r : Fin m,
      readBlock (Slow.times n) n m ρ.mat (some (r,b))) i j)
      atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  simp only [pooled]
  exact Deferred.registered n hn ρ i j

/-- The measured laws have identical sector marginals. Keeping orthogonal
time slots changes which reset price can match the area integral. -/
theorem contrast (hn : 0 < n) (ρ : DensityMatrix Pair) (B : ThermalBath)
    {v : Vec 4} (hv : IsNull v) (unit : v 0 = 1) :
    let p := blockDist Prod.fst ρ
    Tendsto (fun j => ((resetLog (Slow.times n) n B p j).heat -
      (Deferred.reset n p B j).heat) / B.kT) atTop atTop ∧
    (∃ f, FitsPrice f v (budget (Slow.times n) n p) ∧
      Tendsto (fun t => ricciSquare f (ray v t)) atTop atTop) ∧
    ¬ ∃ g, FitsPrice g v (Deferred.price n p) := by
  let p := blockDist Prod.fst ρ
  obtain ⟨⟨f,fit⟩,all⟩ := Slow.divergence n hn p hv unit
  exact ⟨Deferred.heat_gap n p hn B,⟨f,fit,(all f fit).2⟩,
    fun ⟨g,hg⟩ => Deferred.no_match n p hn g hv unit hg⟩

/-- No uniformly bounded classical alphabet can retain the entire timing
entropy. This applies even when all observations are deferred. -/
theorem alphabet_growth (hn : 0 < n) (p : ProbDist Bool)
    (X : ℕ → Type*) [∀ m, Fintype (X m)] (records : ∀ m, ProbDist (X m))
    (faithful : ∀ m, budget (Slow.times n) n p m ≤ shannonEntropy (records m)) :
    Tendsto (fun m => Real.log (Fintype.card (X m))) atTop atTop := by
  have big := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (timing_nonneg (Slow.times n) n)).mp (Slow.infinite_timing n hn)
  apply tendsto_atTop_mono _ big
  intro m
  refine le_trans ?_ ((faithful m).trans (shannonEntropy_le_log_card _))
  rw [split_budget]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (alive _ _ _).2)
    (shannonEntropy_nonneg _))

#print axioms law
#print axioms persistent
#print axioms pooled
#print axioms timeout
#print axioms quantum_limit
#print axioms contrast
#print axioms alphabet_growth
#print axioms undo
#print axioms physical
#print axioms entry
#print axioms waiting
#print axioms hit
#print axioms old
#print axioms newest
#print axioms split_inner
#print axioms preserves
#print axioms next
#print axioms isometry

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Durable

open Filter Topology

variable {k : ℕ}

/-- The public answer after j trials, reconstructed from a terminal log. -/
def view (j : ℕ) : Log k → Option Bool
  | none => none
  | some (r,b) => if r.val < j then some b else none

def Stable (k : ℕ) (u : ℕ → Option Bool) :=
  u 0 = none ∧ ∀ j < k, ∀ b, u j = some b → u (j+1) = some b

theorem stable_view (z : Log k) : Stable k (fun j => view j z) := by
  rcases z with _|⟨r,b⟩
  · simp [Stable,view]
  refine ⟨by simp [view],?_⟩
  intro j _ c h
  by_cases e : r.val < j
  · simpa only [view,ite_eq_left (Nat.lt_succ_of_lt e)] using
      (show some b = some c by simpa [view,e] using h)
  simp [view,e] at h

theorem represent (u : ℕ → Option Bool) (h : Stable k u) :
    ∃ z : Log k, ∀ j ≤ k, view j z = u j := by
  induction k with
  | zero =>
    exact ⟨none, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact h.1.symm⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih ⟨h.1,fun j hj => h.2 j (Nat.lt_succ_of_lt hj)⟩
    rcases z with _|⟨r,b⟩
    · refine ⟨(u (k+1)).map (fun c => (Fin.last k,c)),?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with e|lt
      · subst j; cases u (k+1) <;> simp [view]
      have le := Nat.le_of_lt_succ lt
      rw [← hz j le]
      cases u (k+1) <;> simp [view,Nat.not_lt.mpr le]
    · refine ⟨some (r.castSucc,b),?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with e|lt
      · subst j
        have prev : u k = some b := by rw [← hz k le_rfl]; simp [view]
        rw [h.2 k (Nat.lt_succ_self k) b prev]
        simp [view,Nat.lt_succ_of_lt r.isLt]
      rw [← hz j (Nat.le_of_lt_succ lt)]
      rfl

theorem jump (q : ProbDist (Log k)) (r : Fin k) (b : Bool) :
    (pushDist (view (r.val+1)) q).prob (some b) - (pushDist (view r.val) q).prob (some b)
      = q.prob (some (r,b)) := by
  simp only [pushDist_prob,Finset.sum_filter,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (some (r,b))]
  · simp [view]
  · rintro (_|⟨s,c⟩) _ ne
    · simp [view]
    by_cases e : s.val = r.val
    · have eq : s = r := Fin.ext e
      subst s
      have cb : c ≠ b := by simpa using ne
      simp [view,cb]
    have same : s.val < r.val + 1 ↔ s.val < r.val := by omega
    simp [view,same]
  · simp

theorem last_none (q : ProbDist (Log k)) :
    (pushDist (view k) q).prob none = q.prob none := by
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single none]
  · simp [view]
  · rintro (_|⟨s,c⟩) _ ne
    · contradiction
    simp [view]
  · simp

variable (times : ℕ → ℝ) (n : ℕ) (p : ProbDist Bool)

/-- No timing field is required. Only snapshots and persistence are specified. -/
structure Record (k : ℕ) (X : Type*) [Fintype X] where
  dist : ProbDist X
  read : ℕ → X → Option Bool
  stable : ∀ x, Stable k (fun j => read j x)
  waiting : (pushDist (read k) dist).prob none = live times n k
  reports : ∀ j ≤ k, ∀ b, (pushDist (read j) dist).prob (some b) =
    (1-live times n j) * p.prob b

variable {times n p} {X : Type*} [Fintype X] (R : Record times n p k X)

def decode (x : X) := (represent _ (R.stable x)).choose

theorem snapshot (j : ℕ) (le : j ≤ k) :
    view j ∘ decode R = R.read j :=
  funext fun x => (represent _ (R.stable x)).choose_spec j le

theorem forced : pushDist (decode R) R.dist = logLaw times n p k := by
  ext x
  rcases x with _|⟨r,b⟩
  · rw [← last_none,pushDist_pushDist,snapshot R k le_rfl,R.waiting]
    rfl
  · rw [← jump,pushDist_pushDist,pushDist_pushDist,snapshot R _ r.isLt,
      snapshot R _ r.isLt.le,R.reports _ r.isLt,R.reports _ r.isLt.le]
    change _ = mass times n r * p.prob b
    rw [advance_live,mass]
    ring

theorem minimum : budget times n p k ≤ shannonEntropy R.dist := by
  rw [budget,← forced R]
  exact shannonEntropy_push_le _ _

theorem equality :
    budget times n p k = shannonEntropy R.dist ↔
      Set.InjOn (decode R) {x | 0 < R.dist.prob x} := by
  rw [budget,← forced R]
  exact shannonEntropy_push_eq_iff_injOn _ _

theorem reset_bound [DecidableEq X] (B : ThermalBath)
    (proc : ThermodynamicProcess (Ω := X) B) (o : X)
    (initial : proc.initial = R.dist) (final : proc.final = ProbDist.pointMass o) :
    (resetLog times n B p k).heat ≤ proc.heat := by
  have le := erasure_to_pointMass_heat_ge proc o final
  rw [initial] at le
  have eq := (div_eq_iff B.kT_pos.ne').mp (reset_price times n B p k)
  rw [eq,mul_comm]
  exact (mul_le_mul_of_nonneg_left (minimum R) B.kT_pos.le).trans le

variable (times n p k)

theorem snapshots (j : ℕ) (le : j ≤ k) (b : Bool) :
    (pushDist (view j) (logLaw times n p k)).prob (some b) =
      (1-live times n j) * p.prob b := by
  induction j with
  | zero =>
    simp [pushDist_prob,Finset.sum_filter,live,remaining,view,Fintype.sum_option]
  | succ j ih =>
    have e := jump (logLaw times n p k) ⟨j,le⟩ b
    change (pushDist (view (j+1)) (logLaw times n p k)).prob (some b) -
      (pushDist (view j) (logLaw times n p k)).prob (some b) =
      mass times n j * p.prob b at e
    rw [ih (Nat.le_of_succ_le le),mass] at e
    rw [advance_live]
    linarith only [e]

def canonical : Record times n p k (Log k) where
  dist := logLaw times n p k
  read := view
  stable := stable_view
  waiting := last_none _
  reports := snapshots k times n p

theorem attained :
    shannonEntropy (canonical k times n p).dist = budget times n p k := rfl

theorem realizable (ρ : DensityMatrix Pair) (x : Log k) :
    (canonical k times n (blockDist Prod.fst ρ)).dist.prob x =
      (readBlock times n k ρ.mat x).trace.re := (law times n k ρ x).symm

variable {times n p k}

theorem onto (full : ∀ z, (logLaw times n p k).prob z ≠ 0)
    (R : Record times n p k X) : Function.Surjective (decode R) := by
  intro z
  by_contra absent
  have h := full z
  rw [← forced R,pushDist_prob,Finset.sum_filter] at h
  have e : ∀ x, decode R x ≠ z := fun x hx => absent ⟨x,hx⟩
  simp [e] at h

theorem support_ne {a b : ℝ} (h : 0 < a ∧ 0 < b) : a ≠ 0 := h.1.ne'

#print axioms support_ne

theorem slots_aux (hp : ∀ b, 0 < p.prob b)
    (support : ∀ j, 0 < mass times n j ∧ 0 < Slow.forecast n j)
    (R : Record times n p k X) : k * 2 + 1 ≤ Fintype.card X := by
  have full : ∀ z, (logLaw times n p k).prob z ≠ 0 := by
    intro z
    cases z with
    | none => exact (Feedback.positive n times k).ne'
    | some rb =>
      change mass times n rb.1 * p.prob rb.2 ≠ 0
      exact mul_ne_zero (support_ne (support rb.1)) (hp rb.2).ne'
  simpa [Log] using Fintype.card_le_of_surjective _ (onto full R)

theorem slots (hn : 0 < n) (hp : ∀ b, 0 < p.prob b)
    (R : Record (Slow.times n) n p k X) : k * 2 + 1 ≤ Fintype.card X :=
  slots_aux hp (Parity.Price.positive_mass n hn) R

#print axioms slots_aux

variable {Y : ℕ → Type*} [∀ j, Fintype (Y j)]

theorem unbounded (hn : 0 < n) (A : ∀ j, Record (Slow.times n) n p j (Y j)) :
    Tendsto (fun j => shannonEntropy (A j).dist) atTop atTop := by
  have big := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (timing_nonneg (Slow.times n) n)).mp (Slow.infinite_timing n hn)
  apply tendsto_atTop_mono _ big
  intro j
  apply le_trans _ (minimum (A j))
  rw [split_budget]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (alive _ _ _).2)
    (shannonEntropy_nonneg _))

theorem endpoint (hn : 0 < n) (A : ∀ j, Record (Slow.times n) n p j (Y j))
    (f : Profile) {v : Vec 4} (hv : IsNull v) (unit : v 0 = 1)
    (fit : FitsPrice f v (fun j => shannonEntropy (A j).dist)) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray v t)) atTop atTop :=
  forced_endpoint f hv unit _ fit.1 (unbounded hn A) fit.2

#print axioms reset_bound
#print axioms snapshots
#print axioms attained
#print axioms realizable
#print axioms onto
#print axioms slots
#print axioms unbounded
#print axioms endpoint
#print axioms stable_view
#print axioms represent
#print axioms jump
#print axioms last_none
#print axioms snapshot
#print axioms forced
#print axioms minimum
#print axioms equality

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Durable

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Sharp

/-- Public sector projections in a common Heisenberg picture. Persistence
is imposed only between neighbours. No joint measurement is supplied. -/
structure Family (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  P : ℕ → Bool → Op ι
  adj : ∀ i ≤ k, ∀ b, (P i b)ᴴ = P i b
  square : ∀ i ≤ k, ∀ b, P i b * P i b = P i b
  apart : ∀ i ≤ k, ∀ b c, b ≠ c → P i b * P i c = 0
  stable : ∀ i < k, ∀ b, P i b * P (i+1) b = P i b

variable {k : ℕ} (F : Family ι k)

theorem nested {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) (b : Bool) :
    F.P i b * F.P j b = F.P i b := by
  induction j,ij using Nat.le_induction with
  | base => exact F.square i jk b
  | succ j _ ih =>
    have e := ih (Nat.le_of_succ_le jk)
    calc
      _ = (F.P i b * F.P j b) * F.P (j+1) b := by rw [e]
      _ = _ := by rw [Matrix.mul_assoc,F.stable j jk b,e]

theorem earlier {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) (b c : Bool) :
    F.P i b * F.P j c = if b = c then F.P i b else 0 := by
  have e := nested F ij jk b
  by_cases h : b = c
  · subst c; simpa using e
  rw [ite_eq_right h]
  calc
    _ = (F.P i b * F.P j b) * F.P j c := by rw [e]
    _ = 0 := by rw [Matrix.mul_assoc,F.apart j jk b c h,Matrix.mul_zero]

def delta (j : Fin k) (b : Bool) := F.P (j.val+1) b - F.P j.val b

theorem delta_adj (j : Fin k) (b : Bool) : (delta F j b)ᴴ = delta F j b := by
  rw [delta,Matrix.conjTranspose_sub,F.adj _ j.isLt,F.adj _ j.isLt.le]

theorem later {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) (b c : Bool) :
    F.P j c * F.P i b = if b = c then F.P i b else 0 := by
  have e := congrArg Matrix.conjTranspose (earlier F ij jk b c)
  rw [Matrix.conjTranspose_mul,F.adj _ jk,F.adj _ (ij.trans jk)] at e
  split <;> simp_all only [ite_true,ite_false,Matrix.conjTranspose_zero,F.adj _ (ij.trans jk)]

theorem different_steps (i j : Fin k) (h : i < j) (b c : Bool) :
    delta F i b * delta F j c = 0 := by
  have le : i.val+1 ≤ j.val := h
  have weak := (Nat.le_succ i.val).trans le
  rw [delta,delta,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    earlier F (le.trans (Nat.le_succ _)) j.isLt,earlier F le j.isLt.le,
    earlier F (weak.trans (Nat.le_succ _)) j.isLt,earlier F weak j.isLt.le,
    sub_self,sub_self,sub_zero]

theorem same_step (j : Fin k) (b c : Bool) :
    delta F j b * delta F j c = if b = c then delta F j b else 0 := by
  have le := Nat.le_succ j.val
  rw [delta,delta,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    earlier F le_rfl j.isLt,later F le j.isLt,earlier F le j.isLt,
    earlier F le_rfl j.isLt.le]
  by_cases e : b = c
  · subst c; simp
  simp [e,Ne.symm e]

def hit (x : Fin k × Bool) := delta F x.1 x.2

theorem orthogonal (x y : Fin k × Bool) :
    hit F x * hit F y = if x = y then hit F x else 0 := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  rcases lt_trichotomy i j with h|h|h
  · simp [hit,different_steps F i j h,h.ne]
  · subst j; simp [hit,same_step]
  have e := congrArg Matrix.conjTranspose (different_steps F j i h c b)
  rw [Matrix.conjTranspose_mul,delta_adj,delta_adj,Matrix.conjTranspose_zero] at e
  simp [hit,h.ne',e]

def measure : Log k → Op ι
  | none => 1 - ∑ x, hit F x
  | some x => hit F x

theorem complete : ∑ x, measure F x = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem hermitian (x : Log k) : (measure F x)ᴴ = measure F x := by
  cases x
  · simp [measure,Matrix.conjTranspose_sum,hit,delta_adj]
  exact delta_adj F _ _

theorem projective (x y : Log k) :
    measure F x * measure F y = if x = y then measure F x else 0 := by
  have e (z : Fin k × Bool) : measure F none * hit F z = 0 := by
    rw [measure,Matrix.sub_mul,Matrix.one_mul,Finset.sum_mul]
    simp [orthogonal]
  cases y with
  | some y =>
    cases x with
    | none => exact e y
    | some x => simpa [measure] using orthogonal F x y
  | none =>
    cases x with
    | none =>
      rw [ite_eq_left rfl]
      conv_lhs => rhs; rw [measure]
      rw [Matrix.mul_sub,Matrix.mul_one,Finset.mul_sum]
      simp [e]
    | some x =>
      simp [measure,Matrix.mul_sub,Finset.mul_sum,orthogonal]

/-- Earlier public projections are coarse readings of the timing
measurement when the initial public sectors are empty. -/
theorem past_sum (j : ℕ) (le : j ≤ k) (b : Bool) :
    ∑ r : Fin j, measure F (some (⟨r.val,r.isLt.trans_le le⟩,b)) =
      F.P j b - F.P 0 b := by
  change (∑ r : Fin j, (F.P (r.val+1) b - F.P r.val b)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => F.P (i+1) b - F.P i b) j,
    Finset.sum_range_sub (fun i => F.P i b)]

variable (times : ℕ → ℝ) (n : ℕ) (p : ProbDist Bool) (ρ : DensityMatrix ι)

def Matches :=
  ∀ j ≤ k, ∀ b, ((F.P j b * ρ.mat).trace).re = (1-live times n j) * p.prob b

theorem born (h : Matches F times n p ρ) (x : Log k) :
    ((measure F x * ρ.mat).trace).re = (logLaw times n p k).prob x := by
  have e (y : Fin k × Bool) :
      ((hit F y * ρ.mat).trace).re = (logLaw times n p k).prob (some y) := by
    rcases y with ⟨j,b⟩
    change ((delta F j b * ρ.mat).trace).re = mass times n j * p.prob b
    rw [delta,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,h _ j.isLt,h _ j.isLt.le,
      advance_live,mass]
    ring
  cases x with
  | some y => exact e y
  | none =>
    have total := (logLaw times n p k).sum_eq_one
    rw [Fintype.sum_option] at total
    rw [measure,Matrix.sub_mul,Matrix.one_mul,Finset.sum_mul,Matrix.trace_sub,
      ρ.trace_eq_one,Complex.sub_re,Complex.one_re,Matrix.trace_sum,Complex.re_sum]
    simp only [e]
    exact sub_eq_of_eq_add total.symm

open scoped ComplexOrder in
/-- A fixed finite-dimensional unitary conjugation cannot enlarge a
globally persistent sharp sector. -/
theorem rigid (j : Fin k) (b : Bool) (U : Op ι) (unit : Uᴴ * U = 1)
    (step : F.P (j.val+1) b = unitaryConj U (F.P j.val b)) :
    F.P (j.val+1) b = F.P j.val b := by
  have z : (delta F j b).trace = 0 := by
    rw [delta,step,unitaryConj,Matrix.trace_sub,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,unit,Matrix.one_mul,sub_self]
  have e : delta F j b = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [delta_adj,same_step,ite_eq_left rfl,z]
  exact sub_eq_zero.mp e

theorem obstruction (h : Matches F times n p ρ) (j : Fin k) (b : Bool)
    (positive : mass times n j * p.prob b ≠ 0) (U : Op ι) (unit : Uᴴ * U = 1) :
    F.P (j.val+1) b ≠ unitaryConj U (F.P j.val b) := by
  intro step
  have e := born F times n p ρ h (some (j,b))
  apply positive
  refine e.symm.trans ?_
  simp [measure,hit,delta,rigid F j b U unit step]

/-- A concrete family on the final coherent register. -/
def archive (m : ℕ) : Family (Space m) m where
  P j b := blockProj (fun x => Durable.view j x.2) (some b)
  adj j _ b := by
    ext x y
    by_cases h : x = y
    · subst y; simp [Matrix.conjTranspose_apply]
    simp [Matrix.conjTranspose_apply,h,Ne.symm h]
  square j _ b := by
    ext x y
    simp [blockProj,Matrix.diagonal_apply]
    grind
  apart j _ b c ne := by
    ext x y
    simp [blockProj,Matrix.diagonal_apply]
    grind
  stable j hj b := by
    ext x y
    have e := (Durable.stable_view x.2).2 j hj b
    by_cases h : x = y
    · subst y
      by_cases a : Durable.view j x.2 = some b
      · simp [blockProj,a,e a]
      simp [blockProj,a]
    simp [blockProj,h]

theorem archive_match (σ : DensityMatrix Pair) (m : ℕ) :
    ∃ τ : DensityMatrix (Space m), τ.mat = joint times n m σ.mat ∧
      Matches (archive m) times n (blockDist Prod.fst σ) τ := by
  obtain ⟨τ,eq⟩ := physical times n m σ
  refine ⟨τ,eq,?_⟩
  intro j hj b
  rw [← Durable.snapshots m times n (blockDist Prod.fst σ) j hj b,pushDist_prob,Finset.sum_filter]
  rw [eq]
  simp only [archive,blockProj,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,
    Complex.re_sum,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← law times n m σ x]
  by_cases h : Durable.view j x = some b
  · simp [h,readBlock,Matrix.trace,Complex.re_sum]
  simp [h]

#print axioms archive_match
#print axioms past_sum
#print axioms born
#print axioms rigid
#print axioms obstruction
#print axioms nested
#print axioms earlier
#print axioms delta_adj
#print axioms later
#print axioms different_steps
#print axioms same_step
#print axioms orthogonal
#print axioms complete
#print axioms hermitian
#print axioms projective

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Sharp
namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Prepared

/-- Only branches reached from this preparation must survive every later readout.
No operator inclusion on the rest of the space is required. -/
structure Trial (ι : Type*) [Fintype ι] (k : ℕ) where
  ψ : ι → ℂ
  unit : star ψ ⬝ᵥ ψ = 1
  P : ℕ → Bool → Op ι
  adj : ∀ i ≤ k, ∀ b, (P i b)ᴴ = P i b
  stays : ∀ i j, i ≤ j → j ≤ k → ∀ b c,
    P j c *ᵥ (P i b *ᵥ ψ) = if b = c then P i b *ᵥ ψ else 0

variable {k : ℕ} (T : Trial ι k)

def prepare (F : Sharp.Family ι k) (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) : Trial ι k where
  ψ := ψ
  unit := h
  P := F.P
  adj := F.adj
  stays := by
    intro i j ij jk b c
    rw [mulVec_mulVec, Sharp.later F ij jk b c]
    split <;> simp

omit [DecidableEq ι]

def v (i : ℕ) (b : Bool) := T.P i b *ᵥ T.ψ

theorem overlap {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) (b c : Bool) :
    star (v T j c) ⬝ᵥ v T i b = if b = c then star T.ψ ⬝ᵥ v T i b else 0 := by
  unfold v
  rw [star_mulVec,T.adj _ jk,← dotProduct_mulVec,T.stays i j ij jk b c]
  split <;> simp

def diff (j : Fin k) (b : Bool) := v T (j.val+1) b - v T j.val b

theorem past (j : Fin k) {i : ℕ} (ij : i ≤ j.val) (b c : Bool) :
    star (diff T j c) ⬝ᵥ v T i b = 0 := by
  rw [diff,star_sub,sub_dotProduct,overlap T (Nat.le_succ_of_le ij) j.isLt,
    overlap T ij j.isLt.le,sub_self]

theorem same (j : Fin k) (b c : Bool) :
    star (diff T j c) ⬝ᵥ diff T j b =
      if b = c then star T.ψ ⬝ᵥ diff T j b else 0 := by
  have e : star (v T j.val c) ⬝ᵥ diff T j b = 0 := by
    rw [Matrix.star_dotProduct,past T j le_rfl,star_zero]
  conv_lhs => lhs; arg 1; unfold diff
  rw [star_sub,sub_dotProduct,e,sub_zero,diff,dotProduct_sub,dotProduct_sub,
    overlap T le_rfl j.isLt,overlap T (Nat.le_succ _) j.isLt]
  split <;> simp

theorem prior (i j : Fin k) (ij : i < j) (b c : Bool) :
    star (diff T j c) ⬝ᵥ diff T i b = 0 := by
  conv_lhs => rhs; unfold diff
  rw [dotProduct_sub,past T j (show i.val+1 ≤ j.val from ij),
    past T j (show i.val ≤ j.val from ij.le),sub_self]

def residual := T.ψ - (v T k false + v T k true)

theorem silent {i : ℕ} (ik : i ≤ k) (b : Bool) : star (residual T) ⬝ᵥ v T i b = 0 := by
  rw [residual,star_sub,star_add,sub_dotProduct,add_dotProduct,overlap T ik le_rfl,
    overlap T ik le_rfl]
  cases b <;> simp

def branch : Log k → ι → ℂ
  | none => residual T
  | some (j,b) => diff T j b

theorem orth {x y : Log k} (h : x ≠ y) : star (branch T x) ⬝ᵥ branch T y = 0 := by
  have e (j : Fin k) (b : Bool) : star (residual T) ⬝ᵥ diff T j b = 0 := by
    rw [diff,dotProduct_sub,silent T j.isLt,silent T j.isLt.le,sub_self]
  rcases x with _ | ⟨i,b⟩ <;> rcases y with _ | ⟨j,c⟩
  · exact (h rfl).elim
  · exact e j c
  · change star (diff T i b) ⬝ᵥ residual T = 0
    rw [Matrix.star_dotProduct,e,star_zero]
  · change star (diff T i b) ⬝ᵥ diff T j c = 0
    rcases lt_trichotomy i j with ij|ij|ij
    · rw [Matrix.star_dotProduct,prior T i j ij,star_zero]
    · subst j
      rw [same,ite_eq_right (show c ≠ b by intro eq; subst c; exact h rfl)]
    · exact prior T j i ij c b

variable {times : ℕ → ℝ} {n : ℕ} {p : ProbDist Bool}

def Matches (s : ℕ → ℝ) (r : ℕ) (q : ProbDist Bool) :=
  ∀ j ≤ k, ∀ b, star T.ψ ⬝ᵥ v T j b = (((1-live s r j) * q.prob b : ℝ) : ℂ)

theorem born (h : Matches T times n p) (x : Log k) :
    star (branch T x) ⬝ᵥ branch T x = ((logLaw times n p k).prob x : ℂ) := by
  rcases x with _ | ⟨j,b⟩
  · change star (residual T) ⬝ᵥ residual T = (live times n k : ℂ)
    have e : star T.ψ ⬝ᵥ residual T = (live times n k : ℂ) := by
      have total : p.prob true + p.prob false = 1 := by simpa using p.sum_eq_one
      rw [residual,dotProduct_sub,T.unit,dotProduct_add,h k le_rfl,h k le_rfl,
        ← Complex.ofReal_add,← mul_add, add_comm (p.prob false),total,mul_one]
      push_cast
      ring
    conv_lhs => rhs; unfold residual
    rw [dotProduct_sub,dotProduct_add,silent T le_rfl,silent T le_rfl,
      Matrix.star_dotProduct,e]
    simp
  · change star (diff T j b) ⬝ᵥ diff T j b = ((mass times n j.val * p.prob b : ℝ) : ℂ)
    rw [same,ite_eq_left rfl,diff,dotProduct_sub,h _ j.isLt,h _ j.isLt.le,advance_live,mass]
    push_cast
    ring

theorem independent (h : Matches T times n p)
    (full : ∀ z, (logLaw times n p k).prob z ≠ 0) : LinearIndependent ℂ (branch T) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg x
  have e := congrArg (fun w => star (branch T x) ⬝ᵥ w) hg
  rw [dotProduct_sum,dotProduct_zero,Finset.sum_eq_single x] at e
  · rw [dotProduct_smul,born T h,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast full x)
  · intro y _ hy
    rw [dotProduct_smul,orth T hy.symm,smul_zero]
  · simp

theorem slots (hn : 0 < n) (hp : ∀ b, 0 < p.prob b)
    (h : Matches T (Slow.times n) n p) : k * 2 + 1 ≤ Fintype.card ι := by
  have full : ∀ z, (logLaw (Slow.times n) n p k).prob z ≠ 0 := by
    intro z
    cases z with
    | none => exact (Feedback.positive n (Slow.times n) k).ne'
    | some rb =>
      change mass (Slow.times n) n rb.1 * p.prob rb.2 ≠ 0
      exact mul_ne_zero (Durable.support_ne (Parity.Price.positive_mass n hn rb.1)) (hp rb.2).ne'
  simpa [Log] using (independent T h full).fintype_card_le_finrank

#print axioms overlap
#print axioms past
#print axioms same
#print axioms prior
#print axioms silent
#print axioms orth
#print axioms born
#print axioms independent
#print axioms slots

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Prepared

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Prepared.Rotor

open Fin.NatCast

abbrev Cell (k : ℕ) := Fin (2*k+1) × Bool
variable {k : ℕ}

/-- A common translation for both sectors, with a fixed detector arc. -/
def move (t : ℕ) : Equiv.Perm (Cell k) :=
  Equiv.prodCongr (Equiv.addRight (t : Fin (2*k+1))) (Equiv.refl Bool)

def detector (b : Bool) (x : Cell k) : ℂ :=
  if k < x.1.val ∧ x.2 = b then 1 else 0

def probe (t : ℕ) (b : Bool) : Op (Cell k) :=
  diagonal fun x => detector b (move t x)

theorem compose (s t : ℕ) (x : Cell k) : move (s+t) x = move t (move s x) := by
  change (x.1 + ((s+t : ℕ) : Fin (2*k+1)),x.2) = (x.1 + (s : Fin (2*k+1)) + t,x.2)
  have e : ((s+t : ℕ) : Fin (2*k+1)) = (s : Fin (2*k+1)) + (t : Fin (2*k+1)) :=
    Fin.ext (Nat.add_mod s t _)
  rw [e,add_assoc]

theorem returns (x : Cell k) : move (2*k+1) x = x := by
  change (x.1 + ((2*k+1 : ℕ) : Fin (2*k+1)),x.2) = x
  rw [Fin.natCast_self,add_zero]

theorem act (t : ℕ) (b : Bool) (w : Cell k → ℂ) (x : Cell k) :
    (probe t b *ᵥ w) x = detector b (move t x) * w x := by
  simp [probe,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem arc (t : ℕ) (ht : t ≤ k) (b : Bool) (x : Cell k) (hx : x.1.val ≤ k) :
    detector b (move t x) = if k < x.1.val + t ∧ x.2 = b then 1 else 0 := by
  have e : (t : Fin (2*k+1)).val = t := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  change (if k < (x.1 + (t : Fin (2*k+1))).val ∧ x.2 = b then (1:ℂ) else 0) = _
  rw [Fin.val_add_eq_of_add_lt (by omega),e]

/-- Localization, without a prescribed timing distribution, suffices. -/
def trial (ψ : Cell k → ℂ) (unit : star ψ ⬝ᵥ ψ = 1)
    (loc : ∀ x, ψ x ≠ 0 → x.1.val ≤ k) : Trial (Cell k) k where
  ψ := ψ
  unit := unit
  P := probe
  adj := by
    intro i _ b
    ext x y
    by_cases h : x = y
    · subst y
      simp [probe,Matrix.conjTranspose_apply,detector]
    · simp [probe,Matrix.conjTranspose_apply,h,Ne.symm h]
  stays := by
    intro i j ij jk b c
    funext x
    rw [act,act,ite_apply,act,Pi.zero_apply]
    by_cases hx : ψ x = 0
    · simp [hx]
    rw [arc j jk c x (loc x hx),arc i (ij.trans jk) b x (loc x hx)]
    by_cases hit : k < x.1.val + i ∧ x.2 = b
    · have late : k < x.1.val + j := by omega
      simp [late,hit.1,hit.2]
    · simp [hit]

def site : Log k → Cell k
  | none => (0,false)
  | some (r,b) => (⟨k-r.val,by omega⟩,b)

theorem distinct : Function.Injective (site (k := k)) := by
  intro x y h
  have e := congrArg (fun z : Cell k => z.1.val) h
  have f := congrArg Prod.snd h
  rcases x with _|⟨i,b⟩ <;> rcases y with _|⟨j,c⟩
  · rfl
  · change 0 = k-j.val at e
    omega
  · change k-i.val = 0 at e
    omega
  · change k-i.val = k-j.val at e
    change b = c at f
    rw [show i = j by omega,f]

variable (q : ProbDist (Log k))

def seed : Cell k → ℂ :=
  Function.extend site (fun z => (Real.sqrt (q.prob z) : ℂ)) 0

theorem localized (x : Cell k) (hx : seed q x ≠ 0) : x.1.val ≤ k := by
  by_cases h : x ∈ Set.range site
  · obtain ⟨z,rfl⟩ := h
    rcases z with _|⟨r,b⟩
    · exact Nat.zero_le _
    · exact Nat.sub_le _ _
  · exact (hx (Function.extend_apply' _ _ x h)).elim

theorem expectation (f : Cell k → ℂ) :
    star (seed q) ⬝ᵥ (fun x => f x * seed q x) =
      ∑ z, f (site z) * (q.prob z : ℂ) := by
  symm
  apply Fintype.sum_of_injective site distinct
  · intro x hx
    have e : seed q x = 0 := Function.extend_apply' _ _ x hx
    simp [e]
  · intro z
    simp only [Pi.star_apply,seed,distinct.extend_apply,Complex.star_def,Complex.conj_ofReal]
    rw [mul_left_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (q.nonneg z)]

theorem clears (b : Bool) : probe (2*k+1) b *ᵥ seed q = 0 := by
  funext x
  rw [act,returns]
  by_cases hx : seed q x = 0
  · simp [hx]
  simp [detector,Nat.not_lt.mpr (localized q x hx)]

#print axioms clears

/-- The probability of each future first hit can already be read at a
single initial site. The rotor transports the timing law supplied to it. -/
theorem initial (z : Log k) :
    star (seed q (site z)) * seed q (site z) = (q.prob z : ℂ) := by
  simp only [seed,distinct.extend_apply,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (q.nonneg z)]

#print axioms initial

theorem norm : star (seed q) ⬝ᵥ seed q = 1 := by
  simpa [← Complex.ofReal_sum,q.sum_eq_one] using expectation q (fun _ => 1)

def run := trial (seed q) (norm q) (localized q)

theorem visible (j : ℕ) (hj : j ≤ k) (b : Bool) :
    star (seed q) ⬝ᵥ v (run q) j b =
      ∑ r : Fin k, if r.val < j then (q.prob (some (r,b)) : ℂ) else 0 := by
  change star (seed q) ⬝ᵥ (probe j b *ᵥ seed q) = _
  rw [show probe j b *ᵥ seed q = fun x => detector b (move j x) * seed q x from
    funext (act j b _),expectation,Fintype.sum_option,Fintype.sum_prod_type]
  have zero : detector b (move j (site (k := k) none)) = 0 := by
    rw [arc j hj _ _ (by simp [site])]
    simp [site,Nat.not_lt.mpr hj]
  rw [zero,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro r _
  have aux (c : Bool) : detector b (move j (site (some (r,c)))) =
      if r.val < j ∧ c = b then 1 else 0 := by
    rw [arc j hj _ _ (Nat.sub_le _ _)]
    simp only [site,show k < k-r.val+j ↔ r.val < j by omega]
  cases b <;> by_cases h : r.val < j <;> simp [aux,h]

variable (times : ℕ → ℝ) (n : ℕ) (p : ProbDist Bool)

theorem realizes : Matches (run (logLaw times n p k)) times n p := by
  intro j hj b
  change star (seed _) ⬝ᵥ v (run (logLaw times n p k)) j b = _
  rw [visible _ j hj]
  induction j with
  | zero => simp [live,remaining]
  | succ j ih =>
    have step (r : Fin k) :
        (if r.val < j+1 then ((logLaw times n p k).prob (some (r,b)) : ℂ) else 0) =
        (if r.val < j then ((logLaw times n p k).prob (some (r,b)) : ℂ) else 0) +
        (if r = ⟨j,hj⟩ then ((mass times n j * p.prob b : ℝ) : ℂ) else 0) := by
      by_cases e : r = ⟨j,hj⟩
      · subst r; simp [logLaw]
      · have ne : r.val ≠ j := fun he => e (Fin.ext he)
        rw [ite_eq_right e,add_zero]
        by_cases h : r.val < j
        · rw [ite_eq_left (show r.val < j+1 by omega),ite_eq_left h]
        · rw [ite_eq_right (show ¬r.val < j+1 by omega),ite_eq_right h]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih (Nat.le_of_succ_le hj),Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _),advance_live,mass]
    push_cast
    ring

#print axioms compose
#print axioms returns
#print axioms act
#print axioms arc
#print axioms distinct
#print axioms localized
#print axioms expectation
#print axioms norm
#print axioms visible
#print axioms realizes

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Prepared.Rotor

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter

open Filter Topology

/-- Two half lines with a single scattering site between them. The
coordinates are amplitudes, with no summability needed for the inverse. -/
structure Lines where
  wait : ℂ
  feed : ℕ → ℂ
  sent : ℕ → ℂ

def readyLines : Lines := ⟨1,0,0⟩

def mix (r : ℝ) (x y : ℂ) : ℂ := Real.sqrt (1-r) * x + Real.sqrt r * y
def emit (r : ℝ) (x y : ℂ) : ℂ := Real.sqrt r * x - Real.sqrt (1-r) * y

theorem undo_pair {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (x y : ℂ) :
    mix r (mix r x y) (emit r x y) = x ∧ emit r (mix r x y) (emit r x y) = y := by
  have a : (Real.sqrt (1-r) : ℂ)^2 = 1 - (r : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h.2),Complex.ofReal_sub,
      Complex.ofReal_one]
  have b : (Real.sqrt r : ℂ)^2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt h.1]
  unfold mix emit
  constructor
  · linear_combination x * a + x * b
  · linear_combination y * a + y * b

def forward (r : ℝ) (z : Lines) : Lines :=
  ⟨mix r z.wait (z.feed 0),fun i => z.feed (i+1),
    fun i => Nat.casesOn i (emit r z.wait (z.feed 0)) z.sent⟩

def backward (r : ℝ) (z : Lines) : Lines :=
  ⟨mix r z.wait (z.sent 0),fun i => Nat.casesOn i (emit r z.wait (z.sent 0)) z.feed,
    fun i => z.sent (i+1)⟩

def scatter (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : Equiv.Perm Lines where
  toFun := forward r
  invFun := backward r
  left_inv := by
    rintro ⟨x,f,g⟩
    simp only [forward,backward]
    congr 1
    · exact (undo_pair h x (f 0)).1
    · funext i
      cases i with
      | zero => exact (undo_pair h x (f 0)).2
      | succ i => rfl
  right_inv := by
    rintro ⟨x,f,g⟩
    simp only [forward,backward]
    congr 1
    · exact (undo_pair h x (g 0)).1
    · funext i
      cases i with
      | zero => exact (undo_pair h x (g 0)).2
      | succ i => rfl

variable (n : ℕ)
abbrev Control := Set.Ioi (0 : ℝ)

def gate (u : Control) := scatter (hazard (fun _ => pulse u.val) n 0)
  (limits (fun _ => pulse u.val) n 0)

/-- A single autonomous permutation. The inverse first recovers the
old controller and uses its scattering coefficients to undo the pulse. -/
def system : Equiv.Perm (Control × Lines) where
  toFun x := (reversible n x.1,gate n x.1 x.2)
  invFun y := ((reversible n).symm y.1,(gate n ((reversible n).symm y.1)).symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def orbit (j : ℕ) := ((system n)^[j]) (⟨1,show (0:ℝ) < 1 from zero_lt_one⟩,readyLines)

theorem controller (j : ℕ) : (orbit n j).1.val = (update n)^[j] 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [orbit,Function.iterate_succ_apply',Function.iterate_succ_apply' (update n)]
    exact congrArg (update n) ih

theorem advance (j : ℕ) : (orbit n (j+1)).2 =
    forward (hazard (Slow.times n) n j) (orbit n j).2 := by
  rw [orbit,Function.iterate_succ_apply']
  change forward (weight (pulse (orbit n j).1.val) * (1-(2/3:ℝ)^n)) (orbit n j).2 = _
  rw [controller,← autonomous_pulse]
  rfl

theorem vacuum (j : ℕ) : (orbit n j).2.feed = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [advance]; simp [forward,ih]; rfl

theorem waiting (j : ℕ) :
    (orbit n j).2.wait = (Real.sqrt (live (Slow.times n) n j) : ℂ) := by
  induction j with
  | zero => change (1:ℂ) = _; simp [live,remaining]
  | succ j ih =>
    rw [advance,advance_live,Real.sqrt_mul (alive _ _ _).1]
    simp [forward,mix,vacuum,ih,mul_comm]

/-- At every later age the emitted amplitude is still present. -/
theorem carried (j age : ℕ) :
    (orbit n (j+1+age)).2.sent age = (Real.sqrt (mass (Slow.times n) n j) : ℂ) := by
  induction age with
  | zero =>
    rw [Nat.add_zero,advance,mass,Real.sqrt_mul (alive _ _ _).1]
    simp [forward,emit,vacuum,waiting,mul_comm]
  | succ age ih =>
    rw [← Nat.add_assoc,advance]
    exact ih

theorem empty_tail (j age : ℕ) (h : j ≤ age) : (orbit n j).2.sent age = 0 := by
  induction j generalizing age with
  | zero => rfl
  | succ j ih =>
    cases age with
    | zero => omega
    | succ a => rw [advance]; exact ih a (by omega)

def output (j : ℕ) (b : Bool) : Log j → ℂ
  | none => (orbit n j).2.wait
  | some (r,c) => if b = c then (orbit n j).2.sent (j-(r.val+1)) else 0

theorem amplitudes (j : ℕ) (b : Bool) (x : Log j) :
    output n j b x = (amplitude (Slow.times n) n j b x : ℂ) := by
  rcases x with _|⟨r,c⟩
  · exact waiting n j
  · have e := carried n r.val (j-(r.val+1))
    rw [Nat.add_sub_of_le r.isLt] at e
    by_cases h : b = c <;> simp [output,amplitude,h,e]

def channel (j : ℕ) : Matrix (Space j) Pair ℂ :=
  Matrix.of fun x i => if x.1 = i then output n j i.1 x.2 else 0

theorem agrees (j : ℕ) : channel n j = encode (Slow.times n) n j := by
  ext x i
  simp [channel,encode,amplitudes]

theorem normalized (j : ℕ) : (channel n j)ᴴ * channel n j = 1 := by
  rw [agrees,isometry]

def block (j : ℕ) (M : Op Pair) (x : Log j) : Op Pair :=
  Matrix.of fun a b => (channel n j * M * (channel n j)ᴴ) (a,x) (b,x)

theorem blocks (j : ℕ) (M : Op Pair) (x : Log j) :
    block n j M x = readBlock (Slow.times n) n j M x := by
  rw [block,agrees]
  rfl

theorem distribution (j : ℕ) (ρ : DensityMatrix Pair) (x : Log j) :
    (block n j ρ.mat x).trace.re = (logLaw (Slow.times n) n (blockDist Prod.fst ρ) j).prob x := by
  rw [blocks,law]

theorem dephasing (hn : 0 < n) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun m => (∑ b, ∑ r : Fin m,
      block n m ρ.mat (some (r,b))) i j)
      atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  simp only [blocks]
  exact quantum_limit n hn ρ i j

/-- Entropy of the measured outgoing positions and the waiting event.
This counts a full timing record, even when only two sectors are present. -/
def price (ρ : DensityMatrix Pair) (j : ℕ) :=
  ∑ x : Log j, Real.negMulLog (block n j ρ.mat x).trace.re

theorem cost (ρ : DensityMatrix Pair) :
    price n ρ = budget (Slow.times n) n (blockDist Prod.fst ρ) := by
  funext j
  simp only [price,distribution,budget,shannonEntropy]

theorem reset (ρ : DensityMatrix Pair) (B : ThermalBath) (j : ℕ) :
    (resetLog (Slow.times n) n B (blockDist Prod.fst ρ) j).heat / B.kT = price n ρ j := by
  rw [cost,reset_price]

theorem unbounded (hn : 0 < n) (ρ : DensityMatrix Pair) :
    Tendsto (price n ρ) atTop atTop := by
  rw [cost]
  have big := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (timing_nonneg (Slow.times n) n)).mp (Slow.infinite_timing n hn)
  apply tendsto_atTop_mono _ big
  intro j
  rw [split_budget]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (alive _ _ _).2)
    (shannonEntropy_nonneg _))

/-- The area matching condition remains an independent geometric hypothesis. -/
theorem geometry (hn : 0 < n) (ρ : DensityMatrix Pair) {v : Vec 4}
    (hv : IsNull v) (unit : v 0 = 1) :
    (∃ f, FitsPrice f v (price n ρ)) ∧
    ∀ f, FitsPrice f v (price n ρ) →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray v t)) atTop atTop := by
  rw [cost]
  exact Slow.divergence n hn _ hv unit

#print axioms cost
#print axioms reset
#print axioms unbounded
#print axioms geometry
#print axioms undo_pair
theorem rewind (j : ℕ) (x : Control × Lines) :
    ((system n).symm^[j]) (((system n)^[j]) x) = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply' (system n),
      Equiv.symm_apply_apply,ih]

#print axioms rewind
#print axioms controller
#print axioms advance
#print axioms vacuum
#print axioms waiting
#print axioms carried
#print axioms empty_tail
#print axioms amplitudes
#print axioms agrees
#print axioms normalized
#print axioms blocks
#print axioms distribution
#print axioms dephasing

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace

abbrev Site := Unit ⊕ ℕ ⊕ ℕ
abbrev Waves := lp (fun _ : Site => ℂ) 2

def unpack (w : Waves) : Lines := ⟨w (.inl ()),fun i => w (.inr (.inl i)),
  fun i => w (.inr (.inr i))⟩

def pack (z : Lines) : Site → ℂ
  | .inl _ => z.wait
  | .inr (.inl i) => z.feed i
  | .inr (.inr i) => z.sent i

theorem pair {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (x y : ℂ) :
    ‖mix r x y‖^2 + ‖emit r x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have e : conj (mix r x y) * mix r x y + conj (emit r x y) * emit r x y =
      conj x * x + conj y * y := by
    have d := undo_pair h x y
    calc
      _ = conj x * mix r (mix r x y) (emit r x y) +
          conj y * emit r (mix r x y) (emit r x y) := by
            simp only [mix,emit,map_add,map_sub,map_mul,Complex.conj_ofReal]
            ring
      _ = _ := by rw [d.1,d.2]
  simp only [Complex.conj_mul'] at e
  exact_mod_cast e

def power (z : Lines) (i : Site) := ‖pack z i‖ ^ 2
def sq (f : ℕ → ℂ) (i : ℕ) := ‖f i‖ ^ 2

theorem total {z : Lines} {a b : ℝ} (f : HasSum (sq z.feed) a) (g : HasSum (sq z.sent) b) :
    HasSum (power z) (‖z.wait‖^2 + (a+b)) := by
  apply HasSum.sum
  · simp [Function.comp_def,power,pack]
  · exact HasSum.sum (f := power z ∘ Sum.inr) f g

theorem tail (f : ℕ → ℂ) {a : ℝ} (h : HasSum (sq f) a) :
    HasSum (sq (fun i => f (i+1))) (a - ‖f 0‖^2) := by
  have e := (hasSum_nat_add_iff' (f := sq f) 1).mpr h
  rw [Finset.sum_range_one] at e
  exact e

theorem cons (x : ℂ) (f : ℕ → ℂ) {a : ℝ} (h : HasSum (sq f) a) :
    HasSum (sq (fun i => Nat.casesOn i x f)) (a + ‖x‖^2) := by
  let d : ℕ → ℂ := fun i => Nat.casesOn i x f
  have e : HasSum (fun i => sq d (i+1)) a := by
    rw [show (fun i => sq d (i+1)) = sq f by funext i; rfl]
    exact h
  have p := (hasSum_nat_add_iff (f := sq d) 1).mp e
  rw [Finset.sum_range_one] at p
  exact p

theorem finite (w : Waves) : HasSum (power (unpack w)) (‖w‖ ^ 2) := by
  have e : pack (unpack w) = ⇑w := by
    funext i
    rcases i with _|i|i <;> rfl
  unfold power
  rw [e]
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) w

theorem balance {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (w : Waves) :
    HasSum (power (forward r (unpack w))) (‖w‖ ^ 2) ∧
    HasSum (power (backward r (unpack w))) (‖w‖ ^ 2) := by
  let z := unpack w
  have hf :=
    (finite w).summable.comp_injective
      (show Function.Injective (fun i : ℕ => (Sum.inr (Sum.inl i) : Site)) by simp [Function.Injective])
  have hg :=
    (finite w).summable.comp_injective
      (show Function.Injective (fun i : ℕ => (Sum.inr (Sum.inr i) : Site)) by simp [Function.Injective])
  have f : Summable (sq z.feed) := hf
  have g : Summable (sq z.sent) := hg
  rw [(finite w).unique (total (z := z) f.hasSum g.hasSum)]
  constructor
  · have e := total (z := forward r z) (tail _ f.hasSum)
      (cons (emit r z.wait (z.feed 0)) _ g.hasSum)
    convert e using 1
    change ‖z.wait‖^2 + _ = ‖mix r z.wait (z.feed 0)‖^2 + _
    linarith only [pair h z.wait (z.feed 0)]
  · have e := total (z := backward r z) (cons (emit r z.wait (z.sent 0)) _ f.hasSum)
      (tail _ g.hasSum)
    convert e using 1
    change ‖z.wait‖^2 + _ = ‖mix r z.wait (z.sent 0)‖^2 + _
    linarith only [pair h z.wait (z.sent 0)]

def bundle (z : Lines) {a : ℝ} (s : HasSum (power z) a) : Waves :=
  ⟨pack z,memℓp_gen (by unfold power at s; simpa using s.summable)⟩

theorem injective : Function.Injective unpack := by
  intro v w h
  apply lp.ext
  funext i
  rcases i with _|i|i
  · exact congrArg Lines.wait h
  · exact congrArg (fun z => z.feed i) h
  · exact congrArg (fun z => z.sent i) h

/-- Each controller value selects a unitary on the entire amplitude
space, including coherent input from either line. -/
def unitary (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : Waves ≃ₗᵢ[ℂ] Waves where
  toFun w := bundle _ (balance h w).1
  invFun w := bundle _ (balance h w).2
  left_inv w := injective ((scatter r h).symm_apply_apply (unpack w))
  right_inv w := injective ((scatter r h).apply_symm_apply (unpack w))
  map_add' v w := by
    apply lp.ext
    funext i
    rw [lp.coeFn_add,Pi.add_apply]
    rcases i with _|i|(_|i) <;>
      simp [bundle,pack,forward,unpack,mix,emit] <;> ring
  map_smul' c w := by
    apply lp.ext
    funext i
    rcases i with _|i|(_|i) <;>
      simp [bundle,pack,forward,unpack,mix,emit,lp.coeFn_smul] <;> ring
  norm_map' w := by
    have e := (finite (bundle _ (balance h w).1)).unique (balance h w).1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

variable (n : ℕ)

def pulseUnitary (u : Control) : Waves ≃ₗᵢ[ℂ] Waves :=
  unitary _ (limits (fun _ => pulse u.val) n 0)

theorem step (u : Control) (w : Waves) :
    unpack (pulseUnitary n u w) = gate n u (unpack w) := rfl

/-- The controller follows the same orbit for every amplitude input. -/
def evolve (u : Control) : ℕ → Waves ≃ₗᵢ[ℂ] Waves
  | 0 => LinearIsometryEquiv.refl ℂ Waves
  | j+1 => (pulseUnitary n u).trans (evolve (reversible n u) j)

theorem trajectory_eq (u : Control) (j : ℕ) (w : Waves) :
    unpack (evolve n u j w) = (((system n)^[j]) (u,unpack w)).2 := by
  induction j generalizing u w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (reversible n u) (pulseUnitary n u w)

theorem separation (u : Control) (j : ℕ) (v w : Waves) :
    dist (evolve n u j v) (evolve n u j w) = dist v w :=
  (evolve n u j).isometry.dist_eq v w

def start : Waves := by
  have z : HasSum (sq (0 : ℕ → ℂ)) 0 := by
    rw [show sq (0 : ℕ → ℂ) = (fun _ => (0:ℝ)) by funext i; simp [sq]]
    exact hasSum_zero
  exact bundle readyLines (total (z := readyLines) z z)

theorem record (j : ℕ) :
    unpack (evolve n ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩ j start) = (orbit n j).2 := by
  rw [trajectory_eq]
  rfl

#print axioms trajectory_eq
#print axioms separation
#print axioms record
#print axioms pair
#print axioms total
#print axioms tail
#print axioms cons
#print axioms finite
#print axioms balance
#print axioms injective
#print axioms step

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint

open Filter Topology

/-- Controller labels are orthogonal with counting measure. This is a
choice of quantum encoding, including for arbitrarily close labels. -/
abbrev State := lp (fun _ : Control => Waves) 2

def transport (e : Equiv.Perm Control) (U : Control → Waves ≃ₗᵢ[ℂ] Waves)
    (w : State) : State :=
  ⟨fun v => U v (w (e v)),memℓp_gen (by
    simp only [LinearIsometryEquiv.norm_map]
    exact ((lp.memℓp w).summable (by norm_num)).comp_injective e.injective)⟩

theorem transport_norm (e : Equiv.Perm Control) (U : Control → Waves ≃ₗᵢ[ℂ] Waves)
    (w : State) : ‖transport e U w‖ = ‖w‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have s := (e.hasSum_iff).mpr (lp.hasSum_norm hp w)
  have t := lp.hasSum_norm hp (transport e U w)
  change HasSum (fun v => ‖U v (w (e v))‖ ^ (2 : ENNReal).toReal) _ at t
  simp only [LinearIsometryEquiv.norm_map] at t
  have a := t.unique s
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa using a

variable (n : ℕ)

/-- Apply the pulse selected by the old label, then move the label.
The same operator acts at every step, without measuring the label. -/
def tick : State ≃ₗᵢ[ℂ] State where
  toFun := transport (reversible n).symm (fun v => pulseUnitary n ((reversible n).symm v))
  invFun := transport (reversible n) (fun u => (pulseUnitary n u).symm)
  left_inv w := by
    apply lp.ext
    funext u
    simp [transport]
  right_inv w := by
    apply lp.ext
    funext v
    simp [transport]
  map_add' v w := by
    apply lp.ext
    funext u
    rw [lp.coeFn_add,Pi.add_apply]
    simp [transport]
  map_smul' c w := by
    apply lp.ext
    funext u
    simp [transport,lp.coeFn_smul]
  norm_map' := transport_norm _ _

theorem follow (w : State) (u : Control) :
    tick n w (reversible n u) = pulseUnitary n u (w u) := by
  change pulseUnitary n ((reversible n).symm (reversible n u))
    (w ((reversible n).symm (reversible n u))) = _
  rw [Equiv.symm_apply_apply]

theorem path (w : State) (u : Control) (j : ℕ) :
    ((tick n)^[j]) w (((reversible n)^[j]) u) = evolve n u j (w u) := by
  induction j generalizing u w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (tick n),Function.iterate_succ_apply (reversible n),ih,follow]
    rfl

def origin : Control := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

def launch : State := lp.single 2 origin start

theorem observed (j : ℕ) :
    unpack (((tick n)^[j]) launch (((reversible n)^[j]) origin)) = (orbit n j).2 := by
  rw [path,launch,lp.single_apply_self]
  exact record n j

theorem support (j : ℕ) (u : Control) (h : u ≠ ((reversible n)^[j]) origin) :
    ((tick n)^[j]) launch u = 0 := by
  obtain ⟨v,rfl⟩ := (reversible n).surjective.iterate j u
  have ne : v ≠ origin := fun e => h (congrArg _ e)
  rw [path,launch,lp.single_apply_ne _ _ _ ne,map_zero]

theorem drift (hn : 0 < n) (u : Control) :
    StrictMono (fun j : ℕ => ((reversible n).symm^[j]) u) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Function.iterate_succ_apply']
  generalize ((reversible n).symm^[j]) u = v
  have h : reversible n ((reversible n).symm v) < (reversible n).symm v :=
    update_lt n hn ((reversible n).symm v).property
  rwa [Equiv.apply_symm_apply] at h

theorem local_power (w : State) (u : Control) (j : ℕ) :
    ‖((tick n)^[j]) w u‖ = ‖w (((reversible n).symm^[j]) u)‖ := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (reversible n).symm]
    change ‖pulseUnitary n ((reversible n).symm u)
      (((tick n)^[j]) w ((reversible n).symm u))‖ = _
    rw [LinearIsometryEquiv.norm_map,ih]

/-- Every fixed controller label loses all probability asymptotically,
although the norm on the whole Hilbert space is constant. -/
theorem fades (hn : 0 < n) (w : State) (u : Control) :
    Tendsto (fun j : ℕ => ‖((tick n)^[j]) w u‖ ^ 2) atTop (𝓝 0) := by
  have s : Summable (fun v => ‖w v‖ ^ 2) := by
    simpa using (lp.memℓp w).summable (by norm_num)
  simp only [local_power]
  exact (s.comp_injective (drift n hn u).injective).tendsto_atTop_zero

theorem window (hn : 0 < n) (w : State) (s : Finset Control) :
    Tendsto (fun j : ℕ => ∑ u ∈ s, ‖((tick n)^[j]) w u‖ ^ 2) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum s (fun u _ => fades n hn w u)

#print axioms window

theorem no_mode (hn : 0 < n) (w : State) (c : ℂ) (hc : ‖c‖ = 1)
    (e : tick n w = c • w) : w = 0 := by
  apply lp.ext
  funext u
  have k (j : ℕ) : ‖((tick n)^[j]) w u‖ = ‖w u‖ := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih =>
      have a : ‖w ((reversible n).symm u)‖ = ‖w u‖ := by
        have b := local_power n w u 1
        change ‖tick n w u‖ = _ at b
        rw [e,lp.coeFn_smul,Pi.smul_apply,norm_smul,hc,one_mul] at b
        exact b.symm
      rw [local_power,Function.iterate_succ_apply,← local_power,ih,a]
  have t := fades n hn w u
  simp only [k] at t
  have z : ‖w u‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds t
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)

#print axioms transport_norm
#print axioms follow
#print axioms path
#print axioms observed
#print axioms support
#print axioms drift
#print axioms local_power
#print axioms fades
#print axioms no_mode

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum

open MeasureTheory AddCircle
open scoped InnerProductSpace

variable (n : ℕ)

theorem start_norm : ‖start‖ = 1 := by
  have z : HasSum (sq (0 : ℕ → ℂ)) 0 := by
    rw [show sq (0 : ℕ → ℂ) = (fun _ => (0:ℝ)) by funext i; simp [sq]]
    exact hasSum_zero
  have e := (finite start).unique (total (z := readyLines) z z)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [readyLines] using e

theorem departing (hn : 0 < n) :
    StrictAnti (fun j : ℕ => ((reversible n)^[j]) origin) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  rw [Function.iterate_succ_apply']
  exact update_lt n hn (((reversible n)^[j]) origin).property

def correlation (j : ℕ) : ℂ := ⟪launch,((tick n)^[j]) launch⟫_ℂ

theorem moments (hn : 0 < n) (j : ℕ) :
    correlation n j = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · subst j
    rw [correlation,Function.iterate_zero_apply,inner_self_eq_norm_sq_to_K,
      launch,lp.norm_single (by norm_num),start_norm]
    simp
  have ne : origin ≠ ((reversible n)^[j]) origin :=
    fun e => h ((departing n hn).injective (show
      ((reversible n)^[j]) origin = ((reversible n)^[0]) origin from e.symm))
  rw [correlation,ite_eq_right h]
  change ⟪lp.single 2 origin start,((tick n)^[j]) launch⟫_ℂ = _
  rw [lp.inner_single_left,support n j origin ne,inner_zero_right]

variable {T : ℝ} [Fact (0 < T)]
abbrev Law (T : ℝ) := C(AddCircle T, ℂ) →L[ℂ] ℂ

/-- Two-sided spectral moments, using conjugate symmetry at negative lags. -/
def Represents (L : Law T) : Prop :=
  ∀ k : ℤ, L (fourier k) =
    if k < 0 then conj (correlation n k.natAbs) else correlation n k.natAbs

def uniform : Law T :=
  (innerSL ℂ (fourierLp (T := T) 2 0)).comp
    (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ)

theorem integral (f : C(AddCircle T, ℂ)) :
    uniform f = ∫ x, f x ∂haarAddCircle := by
  change ⟪ContinuousMap.toLp 2 haarAddCircle ℂ (fourier 0),
    ContinuousMap.toLp 2 haarAddCircle ℂ f⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  simp

theorem coefficient (k : ℤ) :
    uniform (T := T) (fourier k) = if k = 0 then 1 else 0 := by
  change ⟪fourierLp (T := T) 2 0,fourierLp 2 k⟫_ℂ = _
  rw [orthonormal_iff_ite.mp (orthonormal_fourier (T := T)) 0 k]
  simp [eq_comm]

theorem determined (hn : 0 < n) (L : Law T) : Represents n L ↔ L = uniform := by
  have e (k : ℤ) : (if k < 0 then conj (correlation n k.natAbs) else
      correlation n k.natAbs) = uniform (T := T) (fourier k) := by
    rw [coefficient,moments n hn]
    by_cases h : k = 0
    · simp [h]
    · simp [h]
  constructor
  · intro h
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_fourier_closure_eq_top (T := T)))
    rintro _ ⟨k,rfl⟩
    exact (h k).trans (e k)
  · rintro rfl k
    exact (e k).symm

/-- The two sectors may carry any integer frequencies. The cut only
detects whether their frequencies coincide. -/
def observe (L : Law T) (freq : Bool → ℤ) (M : Op Pair) : Op Pair :=
  Matrix.of fun i j => L (fourier (freq i.1 - freq j.1)) * M i j

theorem phase_cut (hn : 0 < n) (L : Law T) (h : Represents n L)
    (freq : Bool → ℤ) (sep : Function.Injective freq) (M : Op Pair) :
    observe L freq M = average phase 2 M := by
  rw [(determined n hn L).mp h,dephase]
  ext i j
  simp only [observe,Matrix.of_apply,coefficient,sub_eq_zero,sep.eq_iff,pinch_apply]
  split <;> simp

theorem degenerate (hn : 0 < n) (L : Law T) (h : Represents n L)
    (a : ℤ) (M : Op Pair) : observe L (fun _ => a) M = M := by
  rw [(determined n hn L).mp h]
  ext i j
  simp [observe,coefficient]

theorem measured_limit (hn : 0 < n) (L : Law T) (h : Represents n L)
    (freq : Bool → ℤ) (sep : Function.Injective freq) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun m => (∑ b, ∑ r : Fin m,
      block n m ρ.mat (some (r,b))) i j)
      atTop (𝓝 (observe L freq ρ.mat i j)) := by
  rw [phase_cut n hn L h freq sep]
  exact dephasing n hn ρ i j

#print axioms degenerate
#print axioms measured_limit
#print axioms start_norm
#print axioms departing
#print axioms moments
#print axioms integral
#print axioms coefficient
#print axioms determined
#print axioms phase_cut

namespace Shared

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {B : ℕ}

theorem digit (h : 0 < B) (a b : Fin B) (r : ℤ) :
    r * B + (a.val : ℤ) - b.val = 0 ↔ r = 0 ∧ a = b := by
  constructor
  · intro e
    have eq : a = b := by
      apply Fin.ext
      have m := congrArg (fun z : ℤ => z % B) (show r * B + a.val = (b.val : ℤ) by omega)
      have ha : (a.val : ℤ) < B := by exact_mod_cast a.isLt
      have hb : (b.val : ℤ) < B := by exact_mod_cast b.isLt
      simpa [Int.add_emod,Int.emod_eq_of_lt (by positivity) ha,
        Int.emod_eq_of_lt (by positivity) hb] using m
    subst b
    have z : r * B = 0 := by omega
    exact ⟨(mul_eq_zero.mp z).resolve_right (by positivity),rfl⟩
  · rintro ⟨rfl,rfl⟩; simp

/-- All stages see the same point of the circle. No intermediate
observation is performed. The coupling at stage k has weight B^k. -/
def path (M : Matrix V V ℂ) (U : ℕ → Matrix V V ℂ) (f : ℕ → V → Fin B) :
    ℕ → V → V → C(AddCircle T, ℂ)
  | 0,i,j => M i j • fourier 0
  | k+1,i,j => fourier (((f k i).val - ((f k j).val : ℤ)) * (B : ℤ)^k) *
      ∑ b, ∑ a, (U k i b * conj (U k j a)) • path M U f k b a

theorem shift (m a : ℤ) (c : ℂ) (g : C(AddCircle T, ℂ)) :
    uniform (fourier m * (fourier a * (c • g))) =
      c * uniform (fourier (m + a) * g) := by
  have e : fourier m * (fourier a * (c • g)) = c • (fourier (m + a) * g) := by
    ext x
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,fourier_add]
    ring
  rw [e,map_smul,smul_eq_mul]

theorem moment (h : 0 < B) (H : QuantumHistory V D) (f : ℕ → V → Fin B)
    (classes : ∀ k i j, f k i = f k j ↔ H.blk k i = H.blk k j)
    (k : ℕ) (i j : V) (r : ℤ) :
    uniform (T := T) (fourier (r * (B : ℤ)^k) * path H.ρ₀.mat H.U f k i j) =
      if r = 0 then (H.state k).mat i j else 0 := by
  induction k generalizing i j r with
  | zero =>
    have e : fourier (T := T) r * (H.ρ₀.mat i j • fourier 0) = H.ρ₀.mat i j • fourier r := by
      ext x
      simp [mul_comm]
    rw [path,pow_zero,mul_one,e,map_smul,smul_eq_mul,coefficient]
    split <;> simp
    rfl
  | succ k ih =>
    let s := r * B + (f k i).val - (f k j).val
    have eq : r * (B : ℤ)^(k+1) + ((f k i).val - ((f k j).val : ℤ)) * (B : ℤ)^k =
        s * (B : ℤ)^k := by unfold s; ring
    have z : s = 0 ↔ r = 0 ∧ H.blk k i = H.blk k j := by
      rw [← classes]; exact digit h _ _ r
    simp only [path,Finset.mul_sum,map_sum,shift,eq,ih]
    change _ = if r = 0 then pinch (H.blk k) (unitaryConj (H.U k) (H.state k).mat) i j else 0
    by_cases hr : r = 0 <;> by_cases he : H.blk k i = H.blk k j <;>
      simp [z,hr,he,pinch_apply,unitaryConj,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

def phaseAt (f : ℕ → V → Fin B) (k : ℕ) (x : AddCircle T) (i : V) :=
  fourier (((f k i).val : ℤ) * (B : ℤ)^k) x

omit [Fact (0 < T)] in
theorem phase_unit (f : ℕ → V → Fin B) (k : ℕ) (x : AddCircle T) :
    (PhaseOrbit.turn (phaseAt f k x) 1)ᴴ * PhaseOrbit.turn (phaseAt f k x) 1 = 1 :=
  PhaseOrbit.reversible _ (fun _ => Circle.norm_coe _) _

def snapshot (M : Matrix V V ℂ) (U : ℕ → Matrix V V ℂ) (f : ℕ → V → Fin B)
    (k : ℕ) (x : AddCircle T) := Matrix.of fun i j => path M U f k i j x

omit [Fact (0 < T)] [DecidableEq V] in
theorem initial_snapshot (M : Matrix V V ℂ) (U : ℕ → Matrix V V ℂ) (f : ℕ → V → Fin B)
    (x : AddCircle T) : snapshot M U f 0 x = M := by
  ext i j
  simp [snapshot,path]

#print axioms initial_snapshot

omit [Fact (0 < T)] in
theorem advance (M : Matrix V V ℂ) (U : ℕ → Matrix V V ℂ) (f : ℕ → V → Fin B)
    (k : ℕ) (x : AddCircle T) :
    snapshot M U f (k+1) x = unitaryConj (PhaseOrbit.turn (phaseAt f k x) 1)
      (unitaryConj (U k) (snapshot M U f k x)) := by
  ext i j
  rw [tick_entry]
  simp only [snapshot,Matrix.of_apply,path,phaseAt,ContinuousMap.mul_apply,
    add_mul,neg_mul,sub_eq_add_neg,fourier_add,fourier_neg]
  congr 1
  simp [unitaryConj,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,
    mul_assoc,mul_comm,mul_left_comm]
  rw [Finset.sum_comm]

theorem shared_readout (h : 0 < B) (H : QuantumHistory V D) (f : ℕ → V → Fin B)
    (classes : ∀ k i j, f k i = f k j ↔ H.blk k i = H.blk k j)
    (k : ℕ) (i j : V) :
    uniform (T := T) (path H.ρ₀.mat H.U f k i j) = (H.state k).mat i j := by
  have e : (fourier (T := T) 0) = 1 := by ext x; simp
  simpa only [zero_mul,e,one_mul,ite_true] using moment (T := T) h H f classes k i j 0

/-- Choose one integer digit for each sector. The extra slot keeps
the base positive even when the label type is empty. -/
def digits (H : QuantumHistory V D) (k : ℕ) (i : V) : Fin (Fintype.card D + 1) :=
  ((Fintype.equivFin D) (H.blk k i)).castSucc

def reduced (L : Law T) (H : QuantumHistory V D) (k : ℕ) :=
  Matrix.of fun i j => L (path H.ρ₀.mat H.U (digits H) k i j)

theorem from_spectrum {m : ℕ} (hm : 0 < m) (L : Law T) (law : Represents m L)
    (H : QuantumHistory V D) (k : ℕ) : reduced L H k = (H.state k).mat := by
  rw [(determined m hm L).mp law]
  ext i j
  exact shared_readout (Nat.succ_pos _) H (digits H) (by intros; simp [digits]) k i j

def state {m : ℕ} (hm : 0 < m) (L : Law T) (law : Represents m L)
    (H : QuantumHistory V D) (k : ℕ) : DensityMatrix V where
  mat := reduced L H k
  posSemidef := by rw [from_spectrum hm L law]; exact (H.state k).posSemidef
  trace_eq_one := by rw [from_spectrum hm L law]; exact (H.state k).trace_eq_one

theorem state_eq {m : ℕ} (hm : 0 < m) (L : Law T) (law : Represents m L)
    (H : QuantumHistory V D) (k : ℕ) : state hm L law H k = H.state k := by
  unfold state
  simp only [from_spectrum hm L law]

theorem heat_bound {m : ℕ} (hm : 0 < m) (L : Law T) (law : Represents m L)
    {d : ℕ} {G : HorizonGeometry d} {A : Type*} {R : LostRegistrars G A}
    {C : CrossSection G} {c : HorizonCut R C} (q : QuantumHorizonStretch c)
    {k : Fin d → ℝ} (hk : IsNull k) :
    let S := state hm L law (q.quantum k).hist
    vonNeumannEntropy (S (c.pencil k).q) - vonNeumannEntropy (S (c.pencil k).p) ≤
      Real.log 2 * R.bits k ∧ Real.log 2 * R.bits k ≤ accounted c k := by
  dsimp only
  simp only [state_eq]
  exact ⟨q.entropy_le_bits hk,(PhaseOrbit.squeeze q hk).2⟩

#print axioms heat_bound
#print axioms from_spectrum
#print axioms state_eq
#print axioms phase_unit
#print axioms advance
#print axioms shared_readout
#print axioms digit
#print axioms shift
#print axioms moment

end Shared

namespace Shared

/-- A word specifies one sector at each stage. The weight is the
spacing between consecutive sector harmonics at that stage. -/
def tone {B k : ℕ} (w : ℕ → ℕ) (x : Fin k → Fin B) :=
  ∑ t, (x t).val * w t.val

def width (B : ℕ) (w : ℕ → ℕ) (k : ℕ) :=
  ∑ t ∈ Finset.range k, (B - 1) * w t

/-- This tests all pairs of histories, including histories that may
have zero amplitude for a particular choice of the mixing matrices. -/
def separates (L : Law T) (B : ℕ) (w : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ x y : Fin k → Fin B, x ≠ y →
    L (fourier ((tone w x : ℤ) - tone w y)) = 0

variable {B k m : ℕ} {L : Law T} {w : ℕ → ℕ}

theorem criterion (hm : 0 < m) (law : Represents m L) :
    separates L B w k ↔ Function.Injective (tone (B := B) (k := k) w) := by
  rw [(determined m hm L).mp law]
  constructor
  · intro test x y e
    by_contra ne
    simpa [e,coefficient] using test x y ne
  · intro inj x y ne
    simp [coefficient,sub_eq_zero,inj.eq_iff,ne]

theorem capacity (hm : 0 < m) (law : Represents m L) (test : separates L B w k) :
    B ^ k ≤ width B w k + 1 := by
  have bound (x : Fin k → Fin B) : tone w x ≤ width B w k := by
    unfold width
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by have := (x t).isLt; omega)
  let tag : (Fin k → Fin B) → Fin (width B w k + 1) :=
    fun x => ⟨tone w x,Nat.lt_succ_of_le (bound x)⟩
  have inj : Function.Injective tag := fun _ _ e =>
    (criterion hm law).mp test (congrArg Fin.val e)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective tag inj

theorem powers (hm : 0 < m) (law : Represents m L) (B k : ℕ) :
    separates L B (fun t => B ^ t) k := by
  rw [criterion hm law]
  intro x y e
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  simpa only [tone,finFunctionFinEquiv_apply] using e

theorem powers_width (h : 0 < B) (k : ℕ) :
    width B (fun t => B ^ t) k + 1 = B ^ k := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    rw [width,Finset.sum_range_succ,← width,pow_succ]
    have e : B - 1 + 1 = B := by omega
    nlinarith [congrArg (fun x => x * B ^ k) e]

/-- At every prefix, the occupied harmonics must fit in the smallest
possible interval. Minimality at just one terminal depth does not
distinguish permutations of the stages. -/
theorem forced (h : 1 < B) (hm : 0 < m) (law : Represents m L) :
    (∀ k, separates L B w k ∧ width B w k + 1 ≤ B ^ k) ↔ w = fun t => B ^ t := by
  constructor
  · intro ok
    have e (k : ℕ) := le_antisymm (ok k).2 (capacity hm law (ok k).1)
    funext k
    have a := (e (k+1)).trans (powers_width (by omega : 0 < B) (k+1)).symm
    have b := (e k).trans (powers_width (by omega : 0 < B) k).symm
    simp only [width,Finset.sum_range_succ] at a b
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B - 1) (by omega)
  · rintro rfl k
    exact ⟨powers hm law _ _,(powers_width (by omega) _).le⟩

/-- Along a single branch, each label contributes one phase factor.
The same circle coordinate is used in every factor. -/
def amplitude (w : ℕ → ℕ) (x : Fin k → Fin B) (u : AddCircle T) :=
  ∏ t, fourier (((x t).val : ℤ) * w t.val) u

omit [Fact (0 < T)] in
theorem accumulated (x : Fin k → Fin B) (u : AddCircle T) :
    amplitude w x u = fourier (tone w x) u := by
  let a : Fin k → ℤ := fun t => (x t).val * (w t.val : ℤ)
  have e (s : Finset (Fin k)) : (∏ t ∈ s, fourier (a t) u) = fourier (∑ t ∈ s, a t) u := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_add]
  simpa [amplitude,tone,a] using e Finset.univ

def probe (w : ℕ → ℕ) (x y : Fin k → Fin B) (u : AddCircle T) :=
  PhaseOrbit.turn (fun b : Bool => amplitude w (if b then x else y) u) 1

omit [Fact (0 < T)] in
theorem probe_unit (x y : Fin k → Fin B) (u : AddCircle T) :
    (probe w x y u)ᴴ * probe w x y u = 1 := by
  apply PhaseOrbit.reversible
  intro b
  simp only [amplitude,norm_prod]
  exact Finset.prod_eq_one fun _ _ => Circle.norm_coe _

/-- A balanced two-mode input has off-diagonal entry 1/2.
A collision leaves the full coherence visible after the phase average. -/
def fringe (w : ℕ → ℕ) (x y : Fin k → Fin B) : C(AddCircle T, ℂ) :=
  (1/2 : ℂ) • fourier ((tone w x : ℤ) - tone w y)

omit [Fact (0 < T)] in
theorem probe_entry (x y : Fin k → Fin B) (u : AddCircle T) :
    unitaryConj (probe w x y u) (Matrix.of fun _ _ => 1/2) true false =
      fringe w x y u := by
  rw [probe,PhaseOrbit.tick_entry,fringe,ContinuousMap.smul_apply,smul_eq_mul,sub_eq_add_neg,
    fourier_add,fourier_neg]
  simp [accumulated,mul_comm]

theorem probe_test (hm : 0 < m) (law : Represents m L) :
    separates L B w k ↔ ∀ x y : Fin k → Fin B,
      L (fringe w x y) = if x = y then 1/2 else 0 := by
  constructor
  · intro test x y
    rw [fringe,map_smul,smul_eq_mul]
    split
    · next e => rw [e,sub_self,(determined m hm L).mp law,coefficient]; simp
    · next ne => rw [test _ _ ne,mul_zero]
  · intro correct x y ne
    have e := correct x y
    rw [fringe,map_smul,smul_eq_mul,ite_eq_right ne] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)

#print axioms probe_test
#print axioms accumulated
#print axioms probe_unit
#print axioms probe_entry

theorem visible_collision (hm : 0 < m) (law : Represents m L)
    (small : width B w k + 1 < B ^ k) :
    ∃ x y : Fin k → Fin B, x ≠ y ∧ L (fringe w x y) = 1/2 := by
  have bad : ¬ separates L B w k := fun test => small.not_ge (capacity hm law test)
  rw [criterion hm law,Function.Injective] at bad
  push Not at bad
  obtain ⟨x,y,e,ne⟩ := bad
  refine ⟨x,y,ne,?_⟩
  rw [(determined m hm L).mp law,fringe,map_smul,e,sub_self,coefficient]
  simp

theorem log_capacity (h : 0 < B) (hm : 0 < m) (law : Represents m L)
    (test : separates L B w k) :
    (k : ℝ) * Real.log B ≤ Real.log ((width B w k : ℝ) + 1) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast capacity hm law test)

variable {d : ℕ} {G : HorizonGeometry d} {A : Type*} {R : LostRegistrars G A}
  {C : CrossSection G} (c : HorizonCut R C) {v : Fin d → ℝ}

/-- Count only label choices, independently of the number of internal
modes in each sector. The encoder starts at the pencil's first step. -/
theorem information (hv : IsNull v) :
    Real.log 2 * R.bits v ≤
      (((c.pencil v).q - (c.pencil v).p : ℕ) : ℝ) *
        Real.log (Fintype.card (c.pencil v).β : ℝ) := by
  rw [← c.labels_are_lost v hv]
  let P := c.pencil v
  change (∑ j ∈ Finset.Ico P.p P.q, condEntropy (P.hist.joint j)) ≤ _
  calc
    _ ≤ ∑ _j ∈ Finset.Ico P.p P.q, Real.log (Fintype.card P.β : ℝ) :=
      Finset.sum_le_sum fun _ _ => (condEntropy_le _).trans (shannonEntropy_le_log_card _)
    _ = _ := by rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]

/-- At saturation without merging, area growth supplies a lower bound
on the spectral width of an encoder separating every label history. -/
theorem area_width (hv : IsNull v) (start : c.SaturatedStart v) (stop : c.SaturatedStop v)
    (free : c.MergeFree v) (hm : 0 < m) (law : Represents m L)
    (h : 0 < Fintype.card (c.pencil v).β)
    (test : separates L (Fintype.card (c.pencil v).β) w ((c.pencil v).q - (c.pencil v).p)) :
    Real.log 2 * (C.σ * G.deltaA v) ≤ Real.log
      ((width (Fintype.card (c.pencil v).β) w ((c.pencil v).q - (c.pencil v).p) : ℝ) + 1) := by
  rw [← c.growth_eq hv, (c.pencil v).hist.growth_eq_info_of_saturated_mergeFree
    (c.pencil v).hpq start stop free,c.labels_are_lost v hv]
  exact (information c hv).trans (log_capacity h hm law test)

#print axioms visible_collision
#print axioms information
#print axioms log_capacity
#print axioms area_width
#print axioms criterion
#print axioms capacity
#print axioms powers
#print axioms powers_width
#print axioms forced

end Shared

namespace Shared.Ladder

variable {B k m : ℕ} {L : Law T} {w : ℕ → ℕ}

/-- The harmonic memory has energies index times one energy quantum.
Each word contributes its probability to the corresponding level. -/
def pop (w : ℕ → ℕ) (μ : ProbDist (Fin k → Fin B)) (i : ℕ) :=
  ∑ x, if tone w x = i then μ.prob x else 0

/-- Only these two terms in the mean energy change under the swap. -/
def pairEnergy (i j : ℕ) (p q : ℝ) := i * p + j * q

def Passive (w : ℕ → ℕ) (μ : ProbDist (Fin k → Fin B)) : Prop :=
  ∀ i j : ℕ, i < j → pairEnergy i j (pop w μ i) (pop w μ j) ≤
    pairEnergy i j (pop w μ j) (pop w μ i)

theorem ordered (μ : ProbDist (Fin k → Fin B)) :
    Passive w μ ↔ Antitone (pop w μ) := by
  constructor
  · intro test i j le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    have e := test i j lt
    unfold pairEnergy at e
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr (show (i : ℝ) < j by exact_mod_cast lt)) (sub_pos.mpr h)]
  · intro h i j lt
    unfold pairEnergy
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (i : ℝ) ≤ j by exact_mod_cast lt.le))
      (sub_nonneg.mpr (h lt.le))]

theorem occupied (μ : ProbDist (Fin k → Fin B)) (x : Fin k → Fin B) :
    μ.prob x ≤ pop w μ (tone w x) := by
  unfold pop
  refine le_trans ?_ (Finset.single_le_sum (f := fun y => if tone w y = tone w x then μ.prob y else 0)
    (fun y _ => by split; exact μ.nonneg _; exact le_rfl) (Finset.mem_univ x))
  simp

/-- Full support and passivity exclude unused harmonics below the
highest word, independently of any separation hypothesis. -/
theorem no_holes (h : 0 < B) (μ : ProbDist (Fin k → Fin B))
    (full : ∀ x, 0 < μ.prob x) (stable : Passive w μ) :
    width B w k + 1 ≤ B ^ k := by
  let top : Fin k → Fin B := fun _ => ⟨B - 1,by omega⟩
  have eq : tone w top = width B w k := by
    exact Fin.sum_univ_eq_sum_range (fun t => (B-1) * w t) k
  have sub : Finset.range (width B w k + 1) ⊆
      Finset.univ.image (tone (B := B) (k := k) w) := by
    intro i hi
    have le : i ≤ tone w top := by rw [eq]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have pos := (full top).trans_le ((occupied (w := w) μ top).trans ((ordered μ).mp stable le))
    by_contra bad
    have empty : pop w μ i = 0 := by
      apply Finset.sum_eq_zero
      exact fun x hx => ite_eq_right (fun e => bad (Finset.mem_image.mpr ⟨x,hx,e⟩))
    exact pos.ne empty.symm
  simpa [Fintype.card_fun] using (Finset.card_le_card sub).trans Finset.card_image_le

theorem selected (h : 1 < B) (hm : 0 < m) (law : Represents m L)
    (μ : ∀ k : ℕ, ProbDist (Fin k → Fin B)) (full : ∀ k x, 0 < (μ k).prob x)
    (test : ∀ k, separates L B w k) (stable : ∀ k, Passive w (μ k)) :
    w = fun t => B ^ t :=
  (forced h hm law).mp fun k => ⟨test k,no_holes (by omega) _ (full k) (stable k)⟩

theorem at_word (μ : ProbDist (Fin k → Fin B)) (x : Fin k → Fin B) :
    pop (fun t => B ^ t) μ (tone (fun t => B ^ t) x) = μ.prob x := by
  have inj : Function.Injective (tone (B := B) (k := k) (fun t => B ^ t)) := by
    intro a b e
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    simpa only [tone,finFunctionFinEquiv_apply] using e
  simp [pop,inj.eq_iff]

def iid (p : ProbDist (Fin B)) (k : ℕ) : ProbDist (Fin k → Fin B) where
  prob x := ∏ i, p.prob (x i)
  nonneg x := Finset.prod_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Fin B) => p.prob b)]
    simp [ProbDist.sum_eq_one]

theorem comparison (p : ProbDist (Fin B)) (stable : Passive (fun t => B ^ t) (iid p k))
    (x y : Fin k → Fin B) (le : tone (fun t => B ^ t) x ≤ tone (fun t => B ^ t) y) :
    (iid p k).prob y ≤ (iid p k).prob x := by
  simpa only [at_word] using (ordered _).mp stable le

/-- At three stages the word (a,a,0) has lower energy than (0,0,a)
for a positive digit. At one stage 0 has lower energy than a. -/
theorem flat (h : 1 < B) (p : ProbDist (Fin B)) (hp : ∀ a, 0 < p.prob a)
    (one : Passive (fun t => B ^ t) (iid p 1))
    (three : Passive (fun t => B ^ t) (iid p 3)) :
    ∀ a b, p.prob a = p.prob b := by
  let z : Fin B := ⟨0,by omega⟩
  have eq (a : Fin B) : p.prob a = p.prob z := by
    apply le_antisymm
    · have e := comparison p one (fun _ => z) (fun _ => a) (by simp [tone,z])
      simpa [iid] using e
    · have q : 1 + B ≤ B ^ 2 := by nlinarith
      have e := comparison p three ![a,a,z] ![z,z,a] (by
        simp [tone,z,Fin.sum_univ_succ]
        nlinarith [Nat.mul_le_mul_left a.val q])
      simp [iid,Fin.prod_univ_succ] at e
      apply le_of_mul_le_mul_left _ (mul_pos (hp a) (hp z))
      convert e using 1 <;> ring
  exact fun a b => (eq a).trans (eq b).symm

theorem flat_passive (p : ProbDist (Fin B)) (eq : ∀ a b, p.prob a = p.prob b) (k : ℕ) :
    Passive (fun t => B ^ t) (iid p k) := by
  apply (ordered _).mpr
  intro i j le
  by_cases hj : j < B ^ k
  · let x : Fin k → Fin B := finFunctionFinEquiv.symm (⟨i,le.trans_lt hj⟩ : Fin (B ^ k))
    let y : Fin k → Fin B := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin (B ^ k))
    have a : tone (fun t => B ^ t) x = i := by
      rw [tone,← finFunctionFinEquiv_apply]; simp [x]
    have b : tone (fun t => B ^ t) y = j := by
      rw [tone,← finFunctionFinEquiv_apply]; simp [y]
    rw [← a,← b,at_word,at_word]
    simp only [iid]
    exact le_of_eq (Finset.prod_congr rfl fun t _ => eq (y t) (x t))
  · have empty : pop (fun t => B ^ t) (iid p k) j = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      apply ite_eq_right
      rw [tone,← finFunctionFinEquiv_apply]
      exact fun e => hj (e ▸ (finFunctionFinEquiv x).isLt)
    rw [empty]
    apply Finset.sum_nonneg
    intro x _
    split
    · exact (iid p k).nonneg _
    · exact le_rfl

theorem equilibrium (h : 1 < B) (hm : 0 < m) (law : Represents m L)
    (p : ProbDist (Fin B)) (hp : ∀ a, 0 < p.prob a) :
    (∀ k, separates L B w k ∧ Passive w (iid p k)) ↔
      w = (fun t => B ^ t) ∧ ∀ a b, p.prob a = p.prob b := by
  constructor
  · intro ok
    have e := selected h hm law (iid p) (fun _ x => by simp only [iid]; exact Finset.prod_pos fun i _ => hp (x i))
      (fun k => (ok k).1) (fun k => (ok k).2)
    subst w
    exact ⟨rfl,flat h p hp (ok 1).2 (ok 3).2⟩
  · rintro ⟨rfl,eq⟩ k
    exact ⟨powers hm law _ _,flat_passive p eq k⟩

theorem maximal (h : 1 < B) (p : ProbDist (Fin B)) (eq : ∀ a b, p.prob a = p.prob b) :
    shannonEntropy p = Real.log B := by
  let _ : NeZero B := ⟨by omega⟩
  have e : p = ProbDist.uniform := by
    ext a
    have mass := p.sum_eq_one
    rw [show p.prob = fun _ => p.prob a from funext fun b => eq b a] at mass
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at mass
    simp [ProbDist.uniform]
    exact eq_inv_of_mul_eq_one_right mass
  rw [e,shannonEntropy_uniform,Fintype.card_fin]

/-- The passive product ensemble calibrates the memory. On the actual
pencil only the individual label marginals must match this calibration.
Earlier records may carry information about the arriving labels. -/
theorem area_balance (h : 1 < B) (hm : 0 < m) (law : Represents m L)
    (p : ProbDist (Fin B)) (hp : ∀ a, 0 < p.prob a)
    (ok : ∀ k, separates L B w k ∧ Passive w (iid p k))
    {d : ℕ} {G : HorizonGeometry d} {A : Type*} {R : LostRegistrars G A}
    {C : CrossSection G} (c : HorizonCut R C) {v : Fin d → ℝ} (hv : IsNull v)
    (labels : Fin B ≃ (c.pencil v).β)
    (matchLaw : ∀ j ∈ Finset.Ico (c.pencil v).p (c.pencil v).q,
      (c.pencil v).hist.toCorrRecordHistory.label j = pushDist labels p) :
    let P := c.pencil v
    Real.log 2 * (C.σ * G.deltaA v) =
      Real.log ((width B w (P.q - P.p) : ℝ) + 1) -
      P.hist.toCorrRecordHistory.sharedInfo P.p P.q - P.hist.mergedInfo P.p P.q +
      (P.hist.deficit P.q - P.hist.deficit P.p) := by
  obtain ⟨rfl,eq⟩ := (equilibrium h hm law p hp).mp ok
  let P := c.pencil v
  have raw : P.hist.toCorrRecordHistory.labelInfo P.p P.q =
      Real.log ((width B (fun t => B ^ t) (P.q - P.p) : ℝ) + 1) := by
    have size : (width B (fun t => B ^ t) (P.q - P.p) : ℝ) + 1 = (B : ℝ) ^ (P.q - P.p) := by
      exact_mod_cast powers_width (by omega : 0 < B) (P.q - P.p)
    rw [size,Real.log_pow,← nsmul_eq_mul,← Nat.card_Ico,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro j hj
    rw [matchLaw j hj,(shannonEntropy_push_eq_iff_injOn _ _).mpr labels.injective.injOn]
    exact maximal h p eq
  dsimp only
  rw [← c.growth_eq hv,← raw,P.hist.toCorrRecordHistory.labelInfo_eq]
  have growth := P.hist.growth_sub_info_eq P.hpq
  dsimp only [P] at growth ⊢
  linarith

#print axioms maximal
#print axioms area_balance
#print axioms comparison
#print axioms flat
#print axioms flat_passive
#print axioms equilibrium
#print axioms ordered
#print axioms occupied
#print axioms no_holes
#print axioms selected
#print axioms at_word

end Shared.Ladder

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay

open MeasureTheory AddCircle
open scoped InnerProductSpace

variable (n : ℕ)

def atStep (j : ℕ) := ((tick n)^[j]) launch

theorem gram (hn : 0 < n) (i j : ℕ) :
    ⟪atStep n i,atStep n j⟫_ℂ = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    change correlation n j = _
    rw [moments n hn]
    simp [eq_comm]
  | succ i ih =>
    cases j with
    | zero =>
      rw [← inner_conj_symm]
      change conj (correlation n (i+1)) = _
      rw [moments n hn]
      simp
    | succ j =>
      unfold atStep
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (tick n) j,
        LinearIsometryEquiv.inner_map_map]
      simpa [atStep] using ih j

/-- Equal coherent weights. The normalization is performed on the
correlation, with the denominator proved below. -/
def source (d : ℕ) := launch + atStep n d

theorem propagated (d j : ℕ) :
    ((tick n)^[j]) (source n d) = atStep n j + atStep n (j+d) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,map_add,Nat.succ_add]
    simp only [atStep,Function.iterate_succ_apply']

theorem overlap (hn : 0 < n) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    ⟪source n d,((tick n)^[j]) (source n d)⟫_ℂ =
      if j = 0 then 2 else if j = d then 1 else 0 := by
  rw [propagated]
  change ⟪atStep n 0 + atStep n d, _⟫_ℂ = _
  rw [inner_add_left,inner_add_right,inner_add_right,gram n hn,gram n hn,
    gram n hn,gram n hn]
  split_ifs <;> first | omega | norm_num

theorem weight_two (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    ⟪source n d,source n d⟫_ℂ = 2 := overlap n hn hd 0

variable {T : ℝ} [Fact (0 < T)]

def component (k : ℤ) : Law T :=
  (innerSL ℂ (fourierLp (T := T) 2 k)).comp
    (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ)

theorem value (k m : ℤ) :
    component (T := T) k (fourier m) = if k = m then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_fourier (T := T)) k m

def response (d : ℕ) : Law T :=
  uniform + (2 : ℂ)⁻¹ • (component (d : ℤ) + component (-(d : ℤ)))

theorem harmonic {d : ℕ} (hd : 0 < d) (m : ℤ) :
    response (T := T) d (fourier m) =
      if m = 0 then 1 else if m.natAbs = d then (2 : ℂ)⁻¹ else 0 := by
  change uniform (T := T) (fourier m) + (2 : ℂ)⁻¹ *
    (component (T := T) d (fourier m) + component (T := T) (-(d : ℤ)) (fourier m)) = _
  rw [coefficient,value,value]
  split_ifs <;> first | omega | ring

def RepresentsPair (d : ℕ) (L : Law T) : Prop :=
  ∀ m : ℤ, L (fourier m) =
    let c := ⟪source n d,((tick n)^[m.natAbs]) (source n d)⟫_ℂ /
      ⟪source n d,source n d⟫_ℂ
    if m < 0 then conj c else c

theorem unique (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T) :
    RepresentsPair n d L ↔ L = response d := by
  have eq (m : ℤ) : (
    let c := ⟪source n d,((tick n)^[m.natAbs]) (source n d)⟫_ℂ /
      ⟪source n d,source n d⟫_ℂ
    if m < 0 then conj c else c) = response (T := T) d (fourier m) := by
    rw [harmonic hd,overlap n hn hd,weight_two n hn hd]
    simp only [Int.natAbs_eq_zero]
    split_ifs <;> norm_num
    rw [one_div,show (starRingEnd ℂ) 2 = 2 by rw [map_ofNat]]
  constructor
  · intro h
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_fourier_closure_eq_top (T := T)))
    rintro _ ⟨m,rfl⟩
    exact (h m).trans (eq m)
  · rintro rfl m
    exact (eq m).symm

theorem entry (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T)
    (h : RepresentsPair n d L) (freq : Bool → ℤ) (sep : Function.Injective freq)
    (M : Op Pair) (i j : Pair) (cross : i.1 ≠ j.1) :
    observe L freq M i j =
      if (freq i.1 - freq j.1).natAbs = d then (2 : ℂ)⁻¹ * M i j else 0 := by
  rw [(unique n hn hd L).mp h,observe,Matrix.of_apply,harmonic hd,
    ite_eq_right (sub_ne_zero.mpr (sep.ne cross)),ite_mul,zero_mul]

#print axioms entry

/-- One nonzero cross-sector matrix entry identifies the absolute
integer gap when the delay can be varied. -/
theorem detects (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T)
    (h : RepresentsPair n d L) (freq : Bool → ℤ) (sep : Function.Injective freq)
    (M : Op Pair) (i j : Pair) (cross : i.1 ≠ j.1) (signal : M i j ≠ 0) :
    observe L freq M i j ≠ average phase 2 M i j ↔
      (freq i.1 - freq j.1).natAbs = d := by
  rw [(unique n hn hd L).mp h,dephase,pinch_apply,observe,Matrix.of_apply,harmonic hd]
  have ne : freq i.1 - freq j.1 ≠ 0 := sub_ne_zero.mpr (sep.ne cross)
  by_cases e : (freq i.1 - freq j.1).natAbs = d <;> simp [e,ne,cross,signal]

#print axioms gram
#print axioms propagated
#print axioms overlap
#print axioms weight_two
#print axioms value
#print axioms harmonic
#print axioms unique
#print axioms detects

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector

open Filter Topology
open scoped InnerProductSpace

variable (n : ℕ)

def label (j : ℕ) := ((reversible n)^[j]) origin
def incoming (d k : ℕ) := ((tick n)^[k]) (source n d)

theorem resolved (hn : 0 < n) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    unpack (incoming n d k (label n k)) = (orbit n k).2 ∧
    unpack (incoming n d k (label n (k+d))) = (orbit n (k+d)).2 ∧
    ∀ u, u ≠ label n k → u ≠ label n (k+d) → incoming n d k u = 0 := by
  have ne : label n k ≠ label n (k+d) :=
    fun e => (show k ≠ k+d by omega) ((departing n hn).injective e)
  unfold incoming
  rw [propagated,lp.coeFn_add]
  simp only [Pi.add_apply,atStep]
  refine ⟨?_,?_,?_⟩
  · rw [support n (k+d) _ ne,add_zero]
    exact observed n k
  · rw [support n k _ ne.symm,zero_add]
    exact observed n (k+d)
  · intro u hu hv
    rw [support n k u hu,support n (k+d) u hv,zero_add]

/-- At a given label the outgoing position and sector are retained
as separate orthogonal records. Waiting amplitudes are excluded. -/
def hits (k : ℕ) (z : Lines) (M : Op Pair) : Op Pair :=
  ∑ b : Bool, ∑ r : Fin k, Matrix.of fun i j =>
    let a (c : Bool) : ℂ := if c = b then z.sent (k-(r.val+1)) else 0
    a i.1 * M i j * star (a j.1)

theorem single (k : ℕ) (M : Op Pair) :
    hits k (orbit n k).2 M =
      ∑ b, ∑ r : Fin k, block n k M (some (r,b)) := by
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  ext i j
  rw [blocks,readBlock,Matrix.of_apply,Matrix.of_apply,History.entry]
  change output n k i.1 (some (r,b)) * M i j * star (output n k j.1 (some (r,b))) = _
  rw [amplitudes,amplitudes,Complex.star_def,Complex.conj_ofReal]

/-- Trace over the two occupied controller labels. The denominator
is the squared norm of the unnormalized coherent source. -/
def traced (d k : ℕ) (M : Op Pair) (i j : Pair) :=
  (hits k (unpack (incoming n d k (label n k))) M i j +
   hits (k+d) (unpack (incoming n d k (label n (k+d)))) M i j) /
    ⟪source n d,source n d⟫_ℂ

theorem limit (hn : 0 < n) {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix Pair) (i j : Pair) :
    Tendsto (fun k => traced n d k ρ.mat i j) atTop (𝓝 (average phase 2 ρ.mat i j)) := by
  have e := dephasing n hn ρ i j
  have a := (e.add (e.comp (tendsto_add_atTop_nat d))).div_const (2 : ℂ)
  have half (x : ℂ) : (x+x)/2 = x := by ring
  rw [half] at a
  simp only [traced,(fun k => (resolved n hn hd k).1),
    (fun k => (resolved n hn hd k).2.1),weight_two n hn hd,single]
  exact a

variable {T : ℝ} [Fact (0 < T)]

theorem mismatch (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T)
    (h : RepresentsPair n d L) (freq : Bool → ℤ) (sep : Function.Injective freq)
    (ρ : DensityMatrix Pair) (i j : Pair) (cross : i.1 ≠ j.1) (signal : ρ.mat i j ≠ 0) :
    ¬ Tendsto (fun k => traced n d k ρ.mat i j) atTop (𝓝 (observe L freq ρ.mat i j)) ↔
      (freq i.1 - freq j.1).natAbs = d := by
  rw [← detects n hn hd L h freq sep ρ.mat i j cross signal]
  have e := limit n hn hd ρ i j
  exact not_congr ⟨fun a => tendsto_nhds_unique a e,fun a => a.symm ▸ e⟩

/-- An alternative coupling advances the same joint unitary by a
sector-dependent number of steps. Trace out the resulting environment
using the inner product of the two conditional states. -/
def controlled (d : ℕ) (steps : Bool → ℕ) (M : Op Pair) : Op Pair :=
  Matrix.of fun i j =>
    (⟪incoming n d (steps j.1),incoming n d (steps i.1)⟫_ℂ /
      ⟪source n d,source n d⟫_ℂ) * M i j

theorem lag (hn : 0 < n) {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    ⟪incoming n d b,incoming n d a⟫_ℂ =
      if a = b then 2 else if ((a : ℤ) - b).natAbs = d then 1 else 0 := by
  unfold incoming
  rw [propagated,propagated,inner_add_left,inner_add_right,inner_add_right,
    gram n hn,gram n hn,gram n hn,gram n hn]
  split_ifs <;> first | omega | norm_num

theorem realizes (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T)
    (h : RepresentsPair n d L) (steps : Bool → ℕ) (M : Op Pair) :
    controlled n d steps M = observe L (fun c => (steps c : ℤ)) M := by
  rw [(unique n hn hd L).mp h]
  ext i j
  rw [controlled,observe,Matrix.of_apply,Matrix.of_apply,lag n hn hd,weight_two n hn hd,
    harmonic hd]
  simp only [sub_eq_zero,Int.natCast_inj]
  split_ifs <;> ring

/-- A common frequency offset is unobservable. Subtract the smaller
label so both branches can be implemented with forward steps only. -/
def delays (f : Bool → ℤ) (b : Bool) :=
  (f b - min (f true) (f false)).toNat

theorem implements (hn : 0 < n) {d : ℕ} (hd : 0 < d) (L : Law T)
    (h : RepresentsPair n d L) (freq : Bool → ℤ) (M : Op Pair) :
    controlled n d (delays freq) M = observe L freq M := by
  have shift (b : Bool) :
      (delays freq b : ℤ) = freq b - min (freq true) (freq false) := by
    unfold delays
    cases b <;> omega
  rw [realizes n hn hd L h]
  ext i j
  simp only [observe,Matrix.of_apply,shift,sub_sub_sub_cancel_right]

#print axioms implements
#print axioms resolved
#print axioms single
#print axioms limit
#print axioms mismatch
#print axioms lag
#print axioms realizes

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary

open scoped InnerProductSpace

/-- A signed two-outcome observable. Its expectation on a unit vector
is the probability of reporting the first sector minus the second. -/
structure Test where
  A : State →ₗ[ℂ] State
  symmetric : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ
  bound : ∀ x, ‖A x‖ ≤ ‖x‖

/-- Equal priors, with conditional vectors of squared norm two. -/
def risk (R : Test) (x y : State) : ℝ :=
  (4 - ((⟪x,R.A x⟫_ℂ).re - (⟪y,R.A y⟫_ℂ).re)) / 8

theorem score (R : Test) (x y : State) :
    (⟪x,R.A x⟫_ℂ).re - (⟪y,R.A y⟫_ℂ).re = (⟪x-y,R.A (x+y)⟫_ℂ).re := by
  have e : (⟪x,R.A y⟫_ℂ).re = (⟪y,R.A x⟫_ℂ).re := by
    rw [← R.symmetric,← inner_conj_symm y (R.A x),Complex.conj_re]
  rw [map_add,inner_sub_left,inner_add_right,inner_add_right,
    Complex.sub_re,Complex.add_re,Complex.add_re,e]
  ring

theorem lower (R : Test) (x y : State) :
    (4 - ‖x-y‖ * ‖x+y‖) / 8 ≤ risk R x y := by
  rw [risk,score]
  have e : (⟪x-y,R.A (x+y)⟫_ℂ).re ≤ ‖x-y‖ * ‖x+y‖ :=
    (re_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (R.bound _) (norm_nonneg _))
  linarith

def mirror (z : State) : Test where
  A := (Submodule.reflection (Submodule.span ℂ {z})).toLinearEquiv.toLinearMap
  symmetric := by
    intro x y
    let U := Submodule.reflection (Submodule.span ℂ {z})
    change ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ
    have e := U.inner_map_map x (U y)
    have inv : U (U y) = y := Submodule.reflection_reflection _ _
    rwa [inv] at e
  bound := by
    intro x
    exact (LinearIsometryEquiv.norm_map _ x).le

theorem bisect (u v : State) (hu : ⟪u,u⟫_ℂ = 6) (hv : ⟪v,v⟫_ℂ = 6)
    (huv : ⟪u,v⟫_ℂ = 0) : (mirror (u+v)).A u = v := by
  have hvu : ⟪v,u⟫_ℂ = 0 := by rw [← inner_conj_symm,huv,map_zero]
  have e : ⟪u+v,u+v⟫_ℂ = 12 := by
    rw [inner_add_left,inner_add_right,inner_add_right,hu,hv,huv,hvu]
    norm_num
  change Submodule.reflection (Submodule.span ℂ {u+v}) u = v
  rw [Submodule.reflection_singleton_apply,← inner_self_eq_norm_sq_to_K,e,
    inner_add_left,hu,hvu,add_zero,two_smul,← add_smul]
  norm_num

theorem sharp (x y : State) (xx : ⟪x,x⟫_ℂ = 2) (yy : ⟪y,y⟫_ℂ = 2)
    (xy : ⟪x,y⟫_ℂ = 1) :
    (∀ R, (2-Real.sqrt 3)/4 ≤ risk R x y) ∧
    ∃ R, risk R x y = (2-Real.sqrt 3)/4 := by
  have yx : ⟪y,x⟫_ℂ = 1 := by rw [← inner_conj_symm,xy,map_one]
  have plus : ⟪x+y,x+y⟫_ℂ = 6 := by
    rw [inner_add_left,inner_add_right,inner_add_right,xx,yy,xy,yx]
    norm_num
  have minus : ⟪x-y,x-y⟫_ℂ = 2 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,xx,yy,xy,yx]
    norm_num
  have sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro R
    have a : ‖x+y‖^2 = 6 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),plus]; norm_num
    have b : ‖x-y‖^2 = 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),minus]; norm_num
    have eq : ‖x-y‖ * ‖x+y‖ = 2 * Real.sqrt 3 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,a,b,sq3]
      norm_num
    have h := lower R x y
    rw [eq] at h
    linarith
  · let v := (Real.sqrt 3 : ℂ) • (x-y)
    have vv : ⟪v,v⟫_ℂ = 6 := by
      have c : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast sq3
      unfold v
      rw [inner_smul_left,inner_smul_right,minus,Complex.conj_ofReal]
      linear_combination 2 * c
    have uv : ⟪x+y,v⟫_ℂ = 0 := by
      unfold v
      rw [inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,xx,yy,xy,yx]
      ring
    refine ⟨mirror ((x+y)+v),?_⟩
    rw [risk,score,bisect _ _ plus vv uv]
    unfold v
    rw [inner_smul_right,minus]
    simp
    ring

variable (n : ℕ)

theorem matched (hn : 0 < n) {d : ℕ} (hd : 0 < d) (a b : ℕ)
    (gap : ((a : ℤ)-b).natAbs = d) :
    let x := incoming n d a
    let y := incoming n d b
    (∀ R, (2-Real.sqrt 3)/4 ≤ risk R x y) ∧
    ∃ R, risk R x y = (2-Real.sqrt 3)/4 := by
  apply sharp
  · rw [lag n hn hd,ite_eq_left rfl]
  · rw [lag n hn hd,ite_eq_left rfl]
  · rw [lag n hn hd,ite_eq_right (show b ≠ a by omega),
      ite_eq_left (show ((b : ℤ)-a).natAbs = d by omega)]

theorem perfect (x y : State) (xx : ⟪x,x⟫_ℂ = 2) (yy : ⟪y,y⟫_ℂ = 2)
    (xy : ⟪x,y⟫_ℂ = 0) : risk (mirror x) x y = 0 := by
  have a : (mirror x).A x = x :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)
  have b : (mirror x).A y = -y := by
    change Submodule.reflection (Submodule.span ℂ {x}) y = -y
    rw [Submodule.reflection_singleton_apply,xy]
    simp
  rw [risk,a,b,inner_neg_right,xx,yy]
  norm_num

theorem readable (hn : 0 < n) {d : ℕ} (hd : 0 < d) {a b : ℕ} (ne : a ≠ b) :
    (∃ R, risk R (incoming n d a) (incoming n d b) = 0) ↔
      ((a : ℤ)-b).natAbs ≠ d := by
  constructor
  · rintro ⟨R,hR⟩ gap
    have le := (matched n hn hd a b gap).1 R
    rw [hR] at le
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · intro h
    refine ⟨_,perfect _ _ ?_ ?_ ?_⟩
    · rw [lag n hn hd,ite_eq_left rfl]
    · rw [lag n hn hd,ite_eq_left rfl]
    · rw [lag n hn hd,ite_eq_right ne.symm,
        ite_eq_right (show ((b : ℤ)-a).natAbs ≠ d by omega)]

/-- With distinct delays, perfect sector recovery is equivalent to
complete removal of any chosen nonzero cross-sector entry. -/
theorem record_iff (hn : 0 < n) {d : ℕ} (hd : 0 < d) (steps : Bool → ℕ)
    (M : Op Pair) (i j : Pair) (ne : steps i.1 ≠ steps j.1) (signal : M i j ≠ 0) :
    (∃ R, risk R (incoming n d (steps i.1)) (incoming n d (steps j.1)) = 0) ↔
      controlled n d steps M i j = 0 := by
  rw [readable n hn hd ne,controlled,Matrix.of_apply,lag n hn hd,weight_two n hn hd,
    ite_eq_right ne]
  split <;> simp_all

#print axioms record_iff
#print axioms perfect
#print axioms readable
#print axioms score
#print axioms lower
#print axioms bisect
#print axioms sharp
#print axioms matched

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed

open Filter Topology
open scoped InnerProductSpace

/-- A single test reads both sectors without access to the age. -/
def Tracks (R : Test) (x : ℕ → State) (g k : ℕ) :=
  ∀ j ≤ k, R.A (x j) = x j ∧ R.A (x (g+j)) = -x (g+j)

theorem separate (x : ℕ → State) (g : ℕ) (P : ℕ → Prop) :
    (∃ R : Test, ∀ j, P j → R.A (x j) = x j ∧ R.A (x (g+j)) = -x (g+j)) ↔ ∀ i, P i → ∀ j, P j → ⟪x i,x (g+j)⟫_ℂ = 0 := by
  constructor
  · rintro ⟨R,h⟩ i hi j hj
    have e := R.symmetric (x i) (x (g+j))
    rw [(h i hi).1,(h j hj).2,inner_neg_right] at e
    linear_combination e / 2
  · intro h
    let V := Submodule.span ℂ {z | ∃ j, P j ∧ z = x (g+j)}
    let U := Submodule.reflection Vᗮ
    have inv (y : State) : U (U y) = y := Submodule.reflection_reflection _ _
    let R : Test := {
      A := U.toLinearEquiv.toLinearMap
      symmetric := by
        intro a b
        change ⟪U a,b⟫_ℂ = ⟪a,U b⟫_ℂ
        have e := U.inner_map_map a (U b)
        rwa [inv] at e
      bound := fun a => (U.norm_map a).le }
    refine ⟨R,fun i hi => ⟨?_,?_⟩⟩
    · change Vᗮ.reflection (x i) = x i
      apply Submodule.reflection_mem_subspace_eq_self
      have sub : V ≤ (Submodule.span ℂ {x i})ᗮ := by
        apply Submodule.span_le.mpr
        rintro z ⟨j,hj,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h i hi j hj)
      exact fun z hz => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub hz)
    · change Vᗮ.reflection (x (g+i)) = -x (g+i)
      apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      exact V.le_orthogonal_orthogonal (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem criterion (x : ℕ → State) (g k : ℕ) :
    (∃ R, Tracks R x g k) ↔ ∀ i ≤ k, ∀ j ≤ k, ⟪x i,x (g+j)⟫_ℂ = 0 := by
  exact separate x g (fun j => j ≤ k)

#print axioms separate

variable (n : ℕ)

theorem window_iff (hn : 0 < n) {d : ℕ} (hd : 0 < d) (g k : ℕ) :
    (∃ R, Tracks R (incoming n d) g k) ↔ k < g ∧ k < ((g : ℤ)-d).natAbs := by
  rw [criterion]
  have zero (i j : ℕ) : ⟪incoming n d i,incoming n d (g+j)⟫_ℂ = 0 ↔
      i ≠ g+j ∧ ((g : ℤ)+j-i).natAbs ≠ d := by
    rw [lag n hn hd]
    push_cast
    split_ifs <;> simp_all [eq_comm]
  simp only [zero]
  constructor
  · intro h
    have a : k < g := by
      by_contra! e
      exact (h g e 0 (Nat.zero_le _)).1 rfl
    refine ⟨a,?_⟩
    by_contra! e
    rcases le_total d g with dg|gd
    · exact (h (g-d) (by omega) 0 (by omega)).2 (by omega)
    · exact (h 0 (by omega) (d-g) (by omega)).2 (by omega)
  · intro h i hi j hj
    constructor <;> omega

/-- The expected signed output on a conditional vector of squared norm two. -/
def bias (R : Test) (d j : ℕ) := (⟪incoming n d j,R.A (incoming n d j)⟫_ℂ).re

theorem bounded (hn : 0 < n) {d : ℕ} (hd : 0 < d) (R : Test) (j : ℕ) :
    |bias n R d j| ≤ 2 := by
  let z := incoming n d j
  have sq : ‖z‖^2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have e : ⟪z,z⟫_ℂ = 2 := by unfold z; rw [lag n hn hd,ite_eq_left rfl]
    rw [e]
    norm_num
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) z (R.A z)).trans
    ((mul_le_mul_of_nonneg_left (R.bound z) (norm_nonneg _)).trans (by rw [← pow_two,sq])))

def excess (R : Test) (d g m : ℕ) :=
  ∑ j ∈ Finset.range m, (risk R (incoming n d j) (incoming n d (g+j)) - 1/2)

theorem endpoint (R : Test) (d g m : ℕ) :
    excess n R d g m = ((∑ i ∈ Finset.range g, bias n R d (m+i)) -
      ∑ i ∈ Finset.range g, bias n R d i) / 8 := by
  have e := Finset.sum_range_add (bias n R d) m g
  rw [Nat.add_comm m g,Finset.sum_range_add] at e
  have f (j : ℕ) : risk R (incoming n d j) (incoming n d (g+j)) - 1/2 =
      (bias n R d (g+j) - bias n R d j)/8 := by unfold risk bias; ring
  simp only [excess,f,← Finset.sum_div,Finset.sum_sub_distrib]
  linarith only [e]

theorem bound (hn : 0 < n) {d : ℕ} (hd : 0 < d) (R : Test) (g m : ℕ) :
    |excess n R d g m| ≤ (g : ℝ)/2 := by
  rw [endpoint,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have aux (a : ℕ → ℕ) : |∑ i ∈ Finset.range g, bias n R d (a i)| ≤ (g : ℝ)*2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range g) (fun i _ => bounded n hn hd R (a i))
  have e := abs_sub (∑ i ∈ Finset.range g, bias n R d (m+i))
    (∑ i ∈ Finset.range g, bias n R d i)
  linarith only [e,aux (fun i => m+i),aux (fun i => i)]

theorem chance (hn : 0 < n) {d : ℕ} (hd : 0 < d) (R : Test) (g : ℕ) :
    Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m,
      risk R (incoming n d j) (incoming n d (g+j))) / (m : ℝ)) atTop (𝓝 (1/2)) := by
  have lim : Tendsto (fun m : ℕ => excess n R d g m / (m : ℝ)) atTop (𝓝 0) := by
    have small : Tendsto (fun m : ℕ => ((g : ℝ)/2) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ small
    filter_upwards with m
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ m from Nat.cast_nonneg m)]
    exact div_le_div_of_nonneg_right (bound n hn hd R g m) (Nat.cast_nonneg m)
  have h := lim.add_const (1/2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have nz : (m : ℝ) ≠ 0 := by positivity
  simp only [excess,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

/-- A periodic age tag with period greater than g + d separates
all potentially conflicting ages, without storing the cycle number. -/
theorem tagged (hn : 0 < n) {d : ℕ} (hd : 0 < d) {g : ℕ} (hg : 0 < g) (off : g ≠ d)
    {p : ℕ} (hp : g+d < p) :
    ∃ readout : Fin p → Test, ∀ j : ℕ,
      let R := readout ⟨j%p,Nat.mod_lt _ (by omega)⟩
      R.A (incoming n d j) = incoming n d j ∧
      R.A (incoming n d (g+j)) = -incoming n d (g+j) := by
  have each (t : Fin p) : ∃ R : Test, ∀ j : ℕ, j%p = t.val →
      R.A (incoming n d j) = incoming n d j ∧
      R.A (incoming n d (g+j)) = -incoming n d (g+j) := by
    apply (separate (incoming n d) g (fun j => j%p = t.val)).mpr
    intro i hi j hj
    rw [← hi] at hj
    have sep : i = j ∨ i+p ≤ j ∨ j+p ≤ i := by
      have a := Nat.mod_add_div i p
      have b := Nat.mod_add_div j p
      rcases lt_trichotomy (i/p) (j/p) with h|h|h
      · have e := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at e
        omega
      · rw [h] at a
        omega
      · have e := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at e
        omega
    rw [lag n hn hd,ite_eq_right (show g+j ≠ i by omega),
      ite_eq_right (show (((g+j : ℕ) : ℤ)-i).natAbs ≠ d by omega)]
  choose R h using each
  exact ⟨R,fun i => h ⟨i%p,Nat.mod_lt _ (by omega)⟩ i rfl⟩

#print axioms tagged
#print axioms criterion
#print axioms window_iff
#print axioms bounded
#print axioms endpoint
#print axioms bound
#print axioms chance

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference

open scoped InnerProductSpace

variable (n : ℕ) {p : ℕ} [NeZero p]

/-- A second launch under the same evolution, synchronized at preparation.
Its detector bins orthogonal controller labels into finitely many classes. -/
def bin (p : ℕ) [NeZero p] (u : Control) : Fin p :=
  ⟨Function.invFun (label n) u % p,Nat.mod_lt _ (NeZero.pos p)⟩

def reading (p : ℕ) [NeZero p] (j : ℕ) : Fin p := bin n p (label n j)

theorem residue (hn : 0 < n) (j : ℕ) : (reading n p j).val = j % p := by
  have inj : Function.Injective (label n) := (departing n hn).injective
  simp only [reading,bin,Function.leftInverse_invFun inj j]

theorem synchronized (hn : 0 < n) (j : ℕ) (u : Control) (h : atStep n j u ≠ 0) :
    (bin n p u).val = j % p := by
  have e : u = label n j := by
    by_contra ne
    exact h (support n j u ne)
  subst u
  exact residue n hn j

theorem occupied (j : ℕ) : ‖atStep n j (label n j)‖ = 1 := by
  rw [atStep,label,path,LinearIsometryEquiv.norm_map,launch,lp.single_apply_self,start_norm]

def Accurate (d g p : ℕ) [NeZero p] :=
  ∃ R : Fin p → Test, ∀ j,
    (R (reading n p j)).A (incoming n d j) = incoming n d j ∧
    (R (reading n p j)).A (incoming n d (g+j)) = -incoming n d (g+j)

def Allowed (d g p : ℕ) :=
  g % p ≠ 0 ∧ (g+d) % p ≠ 0 ∧ g % p ≠ d % p

theorem phase_test (hn : 0 < n) (d g : ℕ) :
    Accurate n d g p ↔ ∀ i j : ℕ, i%p = j%p →
      ⟪incoming n d i,incoming n d (g+j)⟫_ℂ = 0 := by
  constructor
  · rintro ⟨R,h⟩ i j he
    have e : reading n p i = reading n p j := Fin.ext (by rw [residue n hn,residue n hn,he])
    have sym := (R (reading n p j)).symmetric (incoming n d i) (incoming n d (g+j))
    have hi := (h i).1
    rw [e] at hi
    rw [hi,(h j).2,inner_neg_right] at sym
    linear_combination sym / 2
  · intro h
    have each (t : Fin p) : ∃ R : Test, ∀ j, reading n p j = t →
        R.A (incoming n d j) = incoming n d j ∧
        R.A (incoming n d (g+j)) = -incoming n d (g+j) := by
      apply (separate (incoming n d) g (fun j => reading n p j = t)).mpr
      intro i hi j hj
      exact h i j (by rw [← residue n hn,← residue n hn j,hi,hj])
    choose R hr using each
    exact ⟨R,fun j => hr _ j rfl⟩

theorem periods (hn : 0 < n) {d : ℕ} (hd : 0 < d) (g : ℕ) :
    Accurate n d g p ↔ Allowed d g p := by
  rw [phase_test n hn]
  have zero (i j : ℕ) : ⟪incoming n d i,incoming n d (g+j)⟫_ℂ = 0 ↔
      g+j ≠ i ∧ g+j ≠ d+i ∧ g+d+j ≠ i := by
    rw [lag n hn hd]
    split_ifs <;> first | omega | (norm_num; omega)
  simp only [zero]
  constructor
  · intro h
    refine ⟨fun e => (h g 0 (by simpa using e)).1 rfl,
      fun e => (h (g+d) 0 (by simpa using e)).2.2 rfl,
      fun e => (h g d e).2.1 (Nat.add_comm g d)⟩
  · rintro ⟨a,b,c⟩ i j he
    have sep (s t : ℕ) (h : s+j = t+i) : s%p = t%p :=
      Nat.ModEq.add_right_cancel (show Nat.ModEq p j i from he.symm)
        (show Nat.ModEq p (s+j) (t+i) by rw [h])
    exact ⟨fun e => a (by simpa using sep g 0 (by omega)),
      fun e => c (sep g d e),fun e => b (by simpa using sep (g+d) 0 (by omega))⟩

/-- Only the sampled phase is erased. Uniform sampling is over one period. -/
def sampled (p : ℕ) [NeZero p] : ProbDist (Fin p) :=
  pushDist (fun j : Fin p => reading n p j.val) ProbDist.uniform

theorem flat (hn : 0 < n) : sampled n p = ProbDist.uniform := by
  have e : (fun j : Fin p => reading n p j.val) = id := by
    funext j
    apply Fin.ext
    rw [residue n hn,Nat.mod_eq_of_lt j.isLt]
    rfl
  rw [sampled,e]
  exact pushDist_id' _

theorem minimum (hn : 0 < n) (B : ThermalBath)
    (proc : ThermodynamicProcess (Ω := Fin p) B) (o : Fin p)
    (initial : proc.initial = sampled n p) (final : proc.final = ProbDist.pointMass o) :
    B.kT * Real.log p ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc o final
  rw [initial,flat n hn,shannonEntropy_uniform,Fintype.card_fin] at h
  exact h

theorem tight (hn : 0 < n) (B : ThermalBath) (o : Fin p) :
    (tightProcess B (sampled n p) (ProbDist.pointMass o)).heat =
      B.kT * Real.log p := by
  simp [tightProcess,flat n hn,shannonEntropy_pointMass,shannonEntropy_uniform]

/-- Optimize over periodic residues. The infimum is attained within
the thermodynamic process model, for a uniformly sampled reading. -/
theorem optimal (hn : 0 < n) {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (off : g ≠ d)
    (B : ThermalBath) :
    ∃ (m : ℕ) (inst : NeZero m), letI := inst; Accurate n d g m ∧
      (tightProcess B (sampled n m) (ProbDist.pointMass 0)).heat = B.kT * Real.log m ∧
      ∀ (q : ℕ) [NeZero q], Accurate n d g q →
        ∀ (proc : ThermodynamicProcess (Ω := Fin q) B) (o : Fin q),
          proc.initial = sampled n q → proc.final = ProbDist.pointMass o →
          m ≤ q ∧ B.kT * Real.log m ≤ proc.heat := by
  classical
  have ex : ∃ q, 0 < q ∧ Allowed d g q := by
    refine ⟨g+d+1,by omega,?_⟩
    unfold Allowed
    rw [Nat.mod_eq_of_lt (show g < g+d+1 by omega),
      Nat.mod_eq_of_lt (show g+d < g+d+1 by omega),
      Nat.mod_eq_of_lt (show d < g+d+1 by omega)]
    exact ⟨hg.ne',by omega,off⟩
  let m := Nat.find ex
  have hm : 0 < m ∧ Allowed d g m := Nat.find_spec ex
  let _ : NeZero m := ⟨hm.1.ne'⟩
  refine ⟨m,inferInstance,(periods n hn hd g).mpr hm.2,tight n hn B 0,?_⟩
  intro q inst hq proc o initial final
  have le : m ≤ q := Nat.find_min' ex ⟨NeZero.pos q,(periods n hn hd g).mp hq⟩
  have cost := minimum n hn B proc o initial final
  refine ⟨le,le_trans ?_ cost⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm.1)
    (by exact_mod_cast le)) B.kT_pos.le

#print axioms optimal
#print axioms residue
#print axioms synchronized
#print axioms occupied
#print axioms phase_test
#print axioms periods
#print axioms flat
#print axioms minimum
#print axioms tight

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset

open scoped InnerProductSpace

variable {X : Type*} {p : ℕ} [NeZero p] (n : ℕ)

/-- The same detector must work without being told which offset occurred. -/
def Robust (d g : ℕ) (s : X → Fin p) :=
  ∃ R : Fin p → Test, ∀ j x,
    (R (reading n p (j+(s x).val))).A (incoming n d j) = incoming n d j ∧
    (R (reading n p (j+(s x).val))).A (incoming n d (g+j)) = -incoming n d (g+j)

def Clear (d g : ℕ) (s : X → Fin p) :=
  ∀ x y, (g+(s x).val)%p ≠ (s y).val ∧
    (g+d+(s x).val)%p ≠ (s y).val ∧
    (g+(s x).val)%p ≠ (d+(s y).val)%p

theorem test (hn : 0 < n) (d g : ℕ) (s : X → Fin p) :
    Robust n d g s ↔ ∀ i j x y, (i+(s x).val)%p = (j+(s y).val)%p →
      ⟪incoming n d i,incoming n d (g+j)⟫_ℂ = 0 := by
  constructor
  · rintro ⟨R,h⟩ i j x y e
    have same : reading n p (i+(s x).val) = reading n p (j+(s y).val) :=
      Fin.ext (by rw [residue n hn,residue n hn,e])
    have sym := (R (reading n p (j+(s y).val))).symmetric (incoming n d i) (incoming n d (g+j))
    have hi := (h i x).1
    rw [same] at hi
    rw [hi,(h j y).2,inner_neg_right] at sym
    linear_combination sym / 2
  · intro h
    let P (t : Fin p) (j : ℕ) := ∃ x, reading n p (j+(s x).val) = t
    have each (t : Fin p) : ∃ R : Test, ∀ j, P t j →
        R.A (incoming n d j) = incoming n d j ∧
        R.A (incoming n d (g+j)) = -incoming n d (g+j) := by
      apply (separate (incoming n d) g (P t)).mpr
      rintro i ⟨x,hx⟩ j ⟨y,hy⟩
      exact h i j x y (by rw [← residue n hn,← residue n hn (j+(s y).val),hx,hy])
    choose R hr using each
    exact ⟨R,fun j x => hr _ j ⟨x,rfl⟩⟩

theorem criterion (hn : 0 < n) {d : ℕ} (hd : 0 < d) (g : ℕ) (s : X → Fin p) :
    Robust n d g s ↔ Clear d g s := by
  rw [test n hn]
  have zero (i j : ℕ) : ⟪incoming n d i,incoming n d (g+j)⟫_ℂ = 0 ↔
      g+j ≠ i ∧ g+j ≠ d+i ∧ g+d+j ≠ i := by
    rw [lag n hn hd]
    split_ifs <;> first | omega | (norm_num; omega)
  simp only [zero]
  constructor
  · intro h x y
    refine ⟨fun e => (h g 0 x y ?_).1 rfl,
      fun e => (h (g+d) 0 x y ?_).2.2 rfl,
      fun e => (h g d x y e).2.1 (Nat.add_comm g d)⟩ <;>
      rw [zero_add,Nat.mod_eq_of_lt (s y).isLt,e]
  · intro h i j x y he
    have sep (a b : ℕ) (e : a+j = b+i) :
        (a+(s x).val)%p = (b+(s y).val)%p := by
      apply Nat.ModEq.add_left_cancel' j
      rw [show j+(a+(s x).val) = b+(i+(s x).val) by omega,
        show j+(b+(s y).val) = b+(j+(s y).val) by omega]
      exact Nat.ModEq.add_left b he
    exact ⟨fun e => (h x y).1 (by simpa [Nat.mod_eq_of_lt (s y).isLt] using sep g 0 (by omega)),
      fun e => (h x y).2.2 (sep g d e),
      fun e => (h x y).2.1 (by simpa [Nat.mod_eq_of_lt (s y).isLt] using sep (g+d) 0 (by omega))⟩

variable [Fintype X]

theorem packing (hn : 0 < n) {d g : ℕ} (hd : 0 < d) {s : X → Fin p}
    (inj : Function.Injective s) (ok : Robust n d g s) :
    2 * Fintype.card X ≤ p := by
  have clear := (criterion n hn hd g s).mp ok
  let f : Bool × X → Fin p := fun z =>
    if z.1 then ⟨(g+(s z.2).val)%p,Nat.mod_lt _ (NeZero.pos p)⟩ else s z.2
  have one : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have eq := congrArg Fin.val e
    cases a <;> cases b
    · exact Prod.ext rfl (inj e)
    · exact ((clear y x).1 eq.symm).elim
    · exact ((clear x y).1 eq).elim
    · have h : Nat.ModEq p (s x).val (s y).val := Nat.ModEq.add_left_cancel' g eq
      unfold Nat.ModEq at h
      rw [Nat.mod_eq_of_lt (s x).isLt,Nat.mod_eq_of_lt (s y).isLt] at h
      exact Prod.ext rfl (inj (Fin.ext h))
  simpa using Fintype.card_le_of_injective f one

/-- Preparing a robust phase from a uniform register, without side information.
The output law can be arbitrary on the allowed offsets. -/
theorem preparation (hn : 0 < n) {d g : ℕ} (hd : 0 < d) {s : X → Fin p}
    (inj : Function.Injective s) (ok : Robust n d g s) (q : ProbDist X)
    (B : ThermalBath) (proc : ThermodynamicProcess (Ω := Fin p) B)
    (initial : proc.initial = ProbDist.uniform) (final : proc.final = pushDist s q) :
    B.kT * Real.log 2 ≤ proc.heat := by
  have le := heat_ge_of_second_law proc
  rw [initial,final,shannonEntropy_uniform,Fintype.card_fin] at le
  have pos : 0 < Fintype.card X := by
    by_contra! h
    have emp := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have e := q.sum_eq_one
    simp at e
  have cap : (2:ℝ) * Fintype.card X ≤ p := by exact_mod_cast packing n hn hd inj ok
  have h := Real.log_le_log (by positivity) cap
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ B.kT_pos.le) le
  linarith only [h,shannonEntropy_push_le s q,shannonEntropy_le_log_card q]

/-- With period and source delay twice the sector separation, the
entire first half of the cycle can remain unresolved. -/
def half (g : ℕ) (i : Fin g) : Fin (2*g) := ⟨i.val,by omega⟩

theorem half_injective (g : ℕ) : Function.Injective (half g) := by
  intro i j h
  have e := congrArg Fin.val h
  exact Fin.ext e

theorem half_works (hn : 0 < n) (g : ℕ) [NeZero g] :
    Robust n (2*g) g (half g) := by
  have pos := NeZero.pos g
  apply (criterion n hn (show 0 < 2*g by omega) g (half g)).mpr
  intro i j
  simp only [half]
  rw [show g+2*g+i.val = (g+i.val)+2*g by omega,Nat.add_mod_right,
    Nat.add_mod_left,Nat.mod_eq_of_lt (show g+i.val < 2*g by omega),
    Nat.mod_eq_of_lt (show j.val < 2*g by omega)]
  omega

theorem sharp_cost (g : ℕ) [NeZero g] (B : ThermalBath) :
    (tightProcess B ProbDist.uniform (pushDist (half g) ProbDist.uniform)).heat =
      B.kT * Real.log 2 := by
  have ent := (shannonEntropy_push_eq_iff_injOn (half g) ProbDist.uniform).mpr
    (half_injective g).injOn
  have pos := NeZero.pos g
  change B.kT * (shannonEntropy (ProbDist.uniform : ProbDist (Fin (2*g))) -
    shannonEntropy (pushDist (half g) ProbDist.uniform)) = _
  rw [ent,shannonEntropy_uniform,shannonEntropy_uniform,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),add_sub_cancel_right]

#print axioms half_injective
#print axioms half_works
#print axioms sharp_cost
#print axioms test
#print axioms criterion
#print axioms packing
#print axioms preparation

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip

open Filter Topology

variable {X : Type*} {p : ℕ} [NeZero p] (n : ℕ) {d g : ℕ} {s : X → Fin p}

/-- Couple an emitted hit to an offset jump by the sector separation.
The choice of this displacement is a model input. -/
def shift (g : ℕ) (s : X → Fin p) (z : Bool × X) : Fin p :=
  if z.1 then ⟨(g+(s z.2).val)%p,Nat.mod_lt _ (NeZero.pos p)⟩ else s z.2

theorem distinct (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) : Function.Injective (shift g s) := by
  have clear := (criterion n hn hd g s).mp ok
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  have eq := congrArg Fin.val e
  cases a <;> cases b
  · exact Prod.ext rfl (inj e)
  · exact ((clear y x).1 eq.symm).elim
  · exact ((clear x y).1 eq).elim
  · have h : Nat.ModEq p (s x).val (s y).val := Nat.ModEq.add_left_cancel' g eq
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt (s x).isLt,Nat.mod_eq_of_lt (s y).isLt] at h
    exact Prod.ext rfl (inj (Fin.ext h))

theorem ambiguous (hn : 0 < n) (hd : 0 < d) (g : ℕ) (s : X → Fin p) (x : X) :
    ¬ Robust n d g (shift g s) := by
  intro h
  exact ((criterion n hn hd g _).mp h (false,x) (true,x)).1 rfl

def event (j : ℕ) : ProbDist Bool where
  prob b := if b then hazard (Slow.times n) n j else 1-hazard (Slow.times n) n j
  nonneg b := by
    have h := limits (Slow.times n) n j
    cases b
    · exact sub_nonneg.mpr h.2
    · exact h.1
  sum_eq_one := by simp

theorem active (j : ℕ) : ‖(orbit n j).2.wait‖^2 = live (Slow.times n) n j := by
  rw [waiting,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (alive _ _ _).1]

theorem conditional (j : ℕ) :
    (event n j).prob true =
      ‖(orbit n (j+1)).2.sent 0‖^2 / ‖(orbit n j).2.wait‖^2 := by
  have h := carried n j 0
  rw [Nat.add_zero] at h
  have pos := Feedback.positive n (Slow.times n) j
  have nn : 0 ≤ mass (Slow.times n) n j := mul_nonneg pos.le (limits _ _ _).1
  rw [active,h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt nn,
    mass,mul_comm,mul_div_cancel_right₀ _ pos.ne']
  rfl

variable [Fintype X]

def disturbed (g : ℕ) (s : X → Fin p) (q : ProbDist X) (j : ℕ) :=
  pushDist (shift g s) ((event n j).prod q)

theorem drop (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (j : ℕ) :
    shannonEntropy (disturbed n g s q j) - shannonEntropy (pushDist s q) =
      binary (hazard (Slow.times n) n j) := by
  rw [disturbed,(shannonEntropy_push_eq_iff_injOn _ _).mpr
    (distinct n hn hd inj ok).injOn,(shannonEntropy_push_eq_iff_injOn s q).mpr inj.injOn,
    shannonEntropy_prod,add_sub_cancel_right]
  simp [shannonEntropy,event,binary]

variable (B : ThermalBath)

def repair (g : ℕ) (s : X → Fin p) (q : ProbDist X) (j : ℕ) :=
  tightProcess B (disturbed n g s q j) (pushDist s q)

/-- Expected heat in bath units, charging a repair only while the
trial is active, including the step on which it first emits. -/
def cost (P : ℕ → ThermodynamicProcess (Ω := Fin p) B) (k : ℕ) :=
  ∑ j ∈ Finset.range k, ‖(orbit n j).2.wait‖^2 * ((P j).heat / B.kT)

theorem exact_cost (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) :
    cost n B (repair n B g s q) = budget (Slow.times n) n (ProbDist.pointMass false) := by
  funext k
  rw [split_budget,shannonEntropy_pointMass,mul_zero,add_zero,cost]
  apply Finset.sum_congr rfl
  intro j _
  rw [active,repair,tightProcess]
  simp only [mul_div_cancel_left₀ _ B.kT_pos.ne',drop n hn hd inj ok,timing]

theorem least (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X)
    (P : ℕ → ThermodynamicProcess (Ω := Fin p) B)
    (initial : ∀ j, (P j).initial = disturbed n g s q j)
    (final : ∀ j, (P j).final = pushDist s q) (k : ℕ) :
    budget (Slow.times n) n (ProbDist.pointMass false) k ≤ cost n B P k := by
  rw [← exact_cost n B hn hd inj ok q,cost,cost]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ B.kT_pos.le
  have h := heat_ge_of_second_law (P j)
  rw [initial,final] at h
  exact h

theorem geometry (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) {v : Vec 4}
    (hv : IsNull v) (unit : v 0 = 1) :
    let Q := cost n B (repair n B g s q)
    (∃ f, FitsPrice f v Q) ∧
    ∀ f, FitsPrice f v Q →
      (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray v t)) atTop atTop := by
  rw [exact_cost n B hn hd inj ok q]
  exact Slow.divergence n hn _ hv unit

theorem rare (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, ‖(orbit n (j+1)).2.sent 0‖^2)
      atTop (𝓝 1) ∧
    Tendsto (fun j => (repair n B g s q j).heat) atTop (𝓝 0) ∧
    Tendsto (cost n B (repair n B g s q)) atTop atTop := by
  have mass_eq (j : ℕ) : ‖(orbit n (j+1)).2.sent 0‖^2 = mass (Slow.times n) n j := by
    have e := carried n j 0
    rw [Nat.add_zero] at e
    rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
    exact mul_nonneg (alive _ _ _).1 (limits _ _ _).1
  refine ⟨?_,?_,?_⟩
  · simp only [mass_eq,mass_sum]
    simpa using (Slow.eventual_hit n hn).const_sub 1
  · have h : Tendsto (hazard (Slow.times n) n) atTop (𝓝 0) := by
      unfold hazard
      simpa using (Slow.weak_limit n hn).mul_const (1-(2/3:ℝ)^n)
    have c : Continuous binary := by
      unfold binary
      exact Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    have t := (c.continuousAt.tendsto.comp h).const_mul B.kT
    have z : binary 0 = 0 := by simp [binary]
    simp only [Function.comp_def,z,mul_zero] at t
    simp only [repair,tightProcess,drop n hn hd inj ok]
    exact t
  · rw [exact_cost n B hn hd inj ok q]
    have e : budget (Slow.times n) n (ProbDist.pointMass false) =
        fun k => ∑ j ∈ Finset.range k, timing (Slow.times n) n j := by
      funext k
      rw [split_budget,shannonEntropy_pointMass,mul_zero,add_zero]
    rw [e]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (timing_nonneg (Slow.times n) n)).mp (Slow.infinite_timing n hn)

#print axioms rare
#print axioms distinct
#print axioms ambiguous
#print axioms active
#print axioms conditional
#print axioms drop
#print axioms exact_cost
#print axioms least
#print axioms geometry

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side

open Filter Topology

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  {p k : ℕ} [NeZero p] (n : ℕ) {d g : ℕ} {s : X → Fin p}

abbrev Bits (k : ℕ) := Fin k → Bool

def prefixBits (m : ℕ) (z : Log k) (i : Fin k) : Bool :=
  decide (i.val < m ∧ z = some (i,false))

def law (k : ℕ) := logLaw (Slow.times n) n (ProbDist.pointMass false) k

/-- The tag is available as side information throughout. It may depend
on the entire stopping log, so this is a conditional accounting model. -/
def info (tag : Log k → Y) (m : ℕ) :=
  pushDist (fun z => (tag z,prefixBits m z)) (law n k)

theorem early (tag : Log k → Y) :
    shannonEntropy (info n tag 0) = shannonEntropy (pushDist tag (law n k)) := by
  let f : Y → Y × Bits k := fun y => (y,fun _ => false)
  have e : info n tag 0 = pushDist f (pushDist tag (law n k)) := by
    rw [info,pushDist_pushDist]
    congr 1
  rw [e]
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  exact (show Function.Injective f from fun _ _ h => congrArg Prod.fst h).injOn

theorem late (tag : Log k → Y) :
    shannonEntropy (info n tag k) = budget (Slow.times n) n (ProbDist.pointMass false) k := by
  have recover (z : Log k) (h : 0 < (law n k).prob z) :
      z = none ∨ ∃ i, z = some (i,false) := by
    rcases z with _|⟨i,_|_⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
    · simp [law,logLaw,ProbDist.pointMass] at h
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  intro x hx y hy e
  have a (i : Fin k) : x = some (i,false) ↔ y = some (i,false) := by
    have u := congrArg (fun z : Y × Bits k => z.2 i) e
    simpa [prefixBits,i.isLt] using u
  rcases recover x hx with rfl|⟨i,rfl⟩
  · rcases recover y hy with rfl|⟨i,rfl⟩
    · rfl
    · exact (a i).mpr rfl
  · exact ((a i).mp rfl).symm

def remove (m : ℕ) (w : Bits k) : Bits k :=
  fun i => if i.val = m then false else w i

def pulseBit (m : ℕ) (w : Bits k) : Bool :=
  if h : m < k then w ⟨m,h⟩ else false

theorem restore (m : ℕ) {w v : Bits k} (bit : pulseBit m w = pulseBit m v)
    (tail : remove m w = remove m v) : w = v := by
  funext i
  by_cases e : i.val = m
  · subst m
    simpa [pulseBit,i.isLt] using bit
  · simpa [remove,e] using congrFun tail i

theorem shorten (m : ℕ) (z : Log k) :
    remove m (prefixBits (m+1) z) = prefixBits m z := by
  funext i
  by_cases e : i.val = m
  · simp [remove,e,prefixBits]
  · have h : i.val < m+1 ↔ i.val < m := by omega
    simp only [remove,e,ite_false,prefixBits,h]

def loadBit (g : ℕ) (s : X → Fin p) (m : ℕ) (z : X × Y × Bits k) :
    Fin p × Y × Bits k :=
  (shift g s (pulseBit m z.2.2,z.1),z.2.1,remove m z.2.2)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem faithful (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (m : ℕ) :
    Function.Injective (loadBit (Y := Y) (k := k) g s m) := by
  rintro ⟨x,y,w⟩ ⟨x',y',v⟩ e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨c,f⟩ := Prod.mk.inj (distinct n hn hd inj ok a)
  exact Prod.ext f (Prod.ext (Prod.mk.inj b).1 (restore m c (Prod.mk.inj b).2))

variable (B : ThermalBath)

def prior (g : ℕ) (s : X → Fin p) (q : ProbDist X) (tag : Log k → Y) (m : ℕ) :=
  pushDist (loadBit g s m) (q.prod (info n tag (m+1)))

def after (s : X → Fin p) (q : ProbDist X) (tag : Log k → Y) (m : ℕ) :=
  pushDist (fun z : X × Y × Bits k => (s z.1,z.2)) (q.prod (info n tag m))

def clear (g : ℕ) (s : X → Fin p) (q : ProbDist X) (tag : Log k → Y) (m : ℕ) :=
  tightProcess B (prior n g s q tag m) (after n s q tag m)

theorem step (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Log k → Y) (m : ℕ) :
    (clear n B g s q tag m).heat / B.kT =
      shannonEntropy (info n tag (m+1)) - shannonEntropy (info n tag m) := by
  have f : Function.Injective (fun z : X × Y × Bits k => (s z.1,z.2)) :=
    fun _ _ h => Prod.ext (inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  simp only [clear,tightProcess,mul_div_cancel_left₀ _ B.kT_pos.ne',prior,after]
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr (faithful n hn hd inj ok m).injOn,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr f.injOn,shannonEntropy_prod,shannonEntropy_prod]
  ring

def charge (g : ℕ) (s : X → Fin p) (q : ProbDist X) (tag : Log k → Y) :=
  ∑ m ∈ Finset.range k, (clear n B g s q tag m).heat / B.kT

theorem balance (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Log k → Y) :
    charge n B g s q tag + shannonEntropy (pushDist tag (law n k)) =
      cost n B (repair n B g s q) k := by
  simp only [charge,step n B hn hd inj ok,exact_cost n B hn hd inj ok q]
  rw [Finset.sum_range_sub (fun m => shannonEntropy (info n tag m)),late,early,
    sub_add_cancel]

theorem free_iff (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Log k → Y) :
    charge n B g s q tag = 0 ↔ Set.InjOn tag {z | 0 < (law n k).prob z} := by
  rw [← shannonEntropy_push_eq_iff_injOn]
  have e := balance n B hn hd inj ok q tag
  rw [exact_cost n B hn hd inj ok q] at e
  change _ + _ = shannonEntropy (law n k) at e
  exact ⟨fun h => by rwa [h,zero_add] at e,fun h => by linarith⟩

theorem nonnegative (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Log k → Y) (m : ℕ) :
    0 ≤ (clear n B g s q tag m).heat / B.kT := by
  let f : Y × Bits k → Y × Bits k := fun z => (z.1,remove m z.2)
  have e : pushDist f (info n tag (m+1)) = info n tag m := by
    rw [info,pushDist_pushDist,info]
    simp only [Function.comp_def,f,shorten]
  rw [step n B hn hd inj ok,sub_nonneg,← e]
  exact shannonEntropy_push_le _ _

theorem lower (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Log k → Y)
    (P : ℕ → ThermodynamicProcess (Ω := Fin p × Y × Bits k) B)
    (initial : ∀ j < k, (P j).initial = prior n g s q tag j)
    (final : ∀ j < k, (P j).final = after n s q tag j) :
    cost n B (repair n B g s q) k ≤
      (∑ j ∈ Finset.range k, (P j).heat / B.kT) + shannonEntropy (pushDist tag (law n k)) := by
  rw [← balance n B hn hd inj ok q tag]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  have h := heat_ge_of_second_law (P j)
  rw [initial j (Finset.mem_range.mp hj),final j (Finset.mem_range.mp hj)] at h
  exact div_le_div_of_nonneg_right h B.kT_pos.le

theorem finite_memory (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tags : ∀ m, Log m → Y) :
    Tendsto (fun m => charge n B g s q (tags m)) atTop atTop := by
  have big := (rare n B hn hd inj ok q).2.2
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-Real.log (Fintype.card Y)) big)
  intro m
  have e := balance n B hn hd inj ok q (tags m)
  have le := shannonEntropy_le_log_card (pushDist (tags m) (law n m))
  linarith only [e,le]

theorem endpoint (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tags : ∀ m, Log m → Y)
    (f : Profile) {v : Vec 4} (hv : IsNull v) (unit : v 0 = 1)
    (fit : FitsPrice f v (fun m => charge n B g s q (tags m))) :
    (∃ L, Tendsto (affineClock f) atTop (𝓝 L)) ∧
      Tendsto (fun t => ricciSquare f (ray v t)) atTop atTop :=
  forced_endpoint f hv unit _ fit.1 (finite_memory n B hn hd inj ok q tags) fit.2

#print axioms nonnegative
#print axioms lower
#print axioms finite_memory
#print axioms endpoint
#print axioms early
#print axioms late
#print axioms restore
#print axioms shorten
#print axioms faithful
#print axioms step
#print axioms balance
#print axioms free_iff

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream

variable {k : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]

abbrev Time (k : ℕ) := Option (Fin k)

/-- None is still waiting. Some y is the first label, frozen after a hit. -/
def cell (tag : Time k → Y) (m : ℕ) : Time k → Option Y
  | none => none
  | some i => if i.val < m then some (tag (some i)) else none

/-- None is a miss while waiting. Some none is the current hit.
Some (some y) is an old record. -/
def input (tag : Time k → Y) (m : ℕ) : Time k → Option (Option Y)
  | none => none
  | some i => if i.val < m then some (some (tag (some i)))
      else if i.val = m then some none else none

def write (tag : Time k → Y) (m : ℕ) : Option (Option Y) → Option Y
  | none => none
  | some none => if h : m < k then some (tag (some ⟨m,h⟩)) else none
  | some (some y) => some y

omit [Fintype Y] [DecidableEq Y] in
theorem causal (tag : Time k → Y) (m : ℕ) (z : Time k) :
    write tag m (input tag m z) = cell tag (m+1) z := by
  cases z with
  | none => rfl
  | some i =>
    rcases lt_trichotomy i.val m with h|h|h
    · simp [input,cell,h,Nat.lt_succ_of_lt h,write]
    · subst m
      simp [input,cell,write,i.isLt]
    · simp [input,cell,h.not_gt,h.ne',show ¬i.val < m+1 by omega,write]

variable (μ : ProbDist (Time k))

def stored (tag : Time k → Y) (m : ℕ) := pushDist (cell tag m) μ
def available (tag : Time k → Y) (m : ℕ) := pushDist (input tag m) μ

theorem evolves (tag : Time k → Y) (m : ℕ) :
    pushDist (write tag m) (available μ tag m) = stored μ tag (m+1) := by
  rw [available,stored,pushDist_pushDist,show write tag m ∘ input tag m =
    cell tag (m+1) by funext z; exact causal tag m z]

theorem blank_entropy (tag : Time k → Y) : shannonEntropy (stored μ tag 0) = 0 := by
  have e : cell tag 0 = fun _ => none := by funext z; cases z <;> simp [cell]
  rw [stored,e,pushDist_const,shannonEntropy_pointMass]

theorem lossless (m : ℕ) :
    shannonEntropy (available μ id m) = shannonEntropy (stored μ id (m+1)) := by
  rw [← evolves]
  symm
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  have range_in (x : Option (Option (Time k))) (h : 0 < (available μ id m).prob x) :
      ∃ z, input id m z = x := by
    by_contra! ne
    simp [available,pushDist_prob,ne] at h
  intro x hx y hy e
  obtain ⟨u,rfl⟩ := range_in x hx
  obtain ⟨v,rfl⟩ := range_in y hy
  rw [causal,causal] at e
  have factor (z : Time k) :
      input id m z = (cell id (m+1) z).bind (input id m) := by
    cases z with
    | none => rfl
    | some i =>
      by_cases h : i.val < m+1
      · simp [cell,h]
      · simp [cell,h,input,show ¬ i.val < m by omega,show i.val ≠ m by omega]
  rw [factor u,factor v,e]

theorem old (m : ℕ) (f : Time k → Y) (y : Y) :
      (available μ f m).prob (some (some y)) = (stored μ f m).prob (some y) := by
    rw [available,stored,pushDist_prob,pushDist_prob]
    congr 1
    apply Finset.filter_congr
    rintro (_|i) _
    · simp [input,cell]
    · simp only [input,cell]; split_ifs <;> simp

theorem split (tag : Time k → Y) (m : ℕ) :
    shannonEntropy (available μ tag m) - shannonEntropy (stored μ tag m) =
      shannonEntropy (available μ id m) - shannonEntropy (stored μ id m) := by
  have miss : (available μ tag m).prob none = (available μ id m).prob none := by
    rw [available,available,pushDist_prob,pushDist_prob]
    congr 1
    apply Finset.filter_congr
    rintro (_|i) _
    · simp [input]
    · simp only [input]; split_ifs <;> simp
  have hit : (available μ tag m).prob (some none) = (available μ id m).prob (some none) := by
    rw [available,available,pushDist_prob,pushDist_prob]
    congr 1
    apply Finset.filter_congr
    rintro (_|i) _
    · simp [input]
    · simp only [input]; split_ifs <;> simp
  have wait : (stored μ tag m).prob none = (stored μ id m).prob none := by
    rw [stored,stored,pushDist_prob,pushDist_prob]
    congr 1
    apply Finset.filter_congr
    rintro (_|i) _
    · simp [cell]
    · simp only [cell]; split_ifs <;> simp
  simp only [shannonEntropy,Fintype.sum_option,old,miss,hit,wait]
  ring

def loss (tag : Time k → Y) (m : ℕ) :=
  shannonEntropy (available μ tag m) - shannonEntropy (stored μ tag (m+1))

theorem nonnegative (tag : Time k → Y) (m : ℕ) : 0 ≤ loss μ tag m := by
  rw [loss,sub_nonneg,← evolves]
  exact shannonEntropy_push_le _ _

theorem full : shannonEntropy (stored μ id k) = shannonEntropy μ := by
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  have e (z : Time k) : (cell id k z).join = z := by
    cases z with
    | none => rfl
    | some i => simp [cell,i.isLt]
  intro x _ y _ eq
  exact (e x).symm.trans ((congrArg Option.join eq).trans (e y))

def finish (tag : Time k → Y) (z : Option Y) := z.getD (tag none)

theorem final_law (tag : Time k → Y) :
    pushDist (finish tag) (stored μ tag k) = pushDist tag μ := by
  rw [stored,pushDist_pushDist]
  congr 1
  funext z
  cases z with
  | none => rfl
  | some i => simp [cell,i.isLt,finish]

theorem total (tag : Time k → Y) :
    (∑ j ∈ Finset.range k, loss μ tag j) +
      (shannonEntropy (stored μ tag k) - shannonEntropy (pushDist tag μ)) =
      shannonEntropy μ - shannonEntropy (pushDist tag μ) := by
  let F (i : ℕ) := shannonEntropy (stored μ id i) - shannonEntropy (stored μ tag i)
  have e (i : ℕ) : loss μ tag i = F (i+1) - F i := by
    have h := split μ tag i
    rw [lossless] at h
    unfold F loss
    linarith only [h]
  simp only [e]
  rw [Finset.sum_range_sub F]
  simp only [F,full,blank_entropy]
  ring

variable {X : Type*} [Fintype X] {p : ℕ} [NeZero p] (n : ℕ)
  {d g : ℕ} {s : X → Fin p} (B : ThermalBath)

def frame (g : ℕ) (s : X → Fin p) (z : X × Option (Option Y)) : Fin p × Option Y :=
  (shift g s (decide (z.2 = some none),z.1),z.2.join)

omit [Fintype X] [Fintype Y] in
theorem decode (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) : Function.Injective (frame (Y := Y) g s) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨u,v⟩ := Prod.mk.inj (distinct n hn hd inj ok e)
  apply Prod.ext v
  change a = b
  rcases a with _|(_|a) <;> rcases b with _|(_|b) <;> simp_all

def raw (g : ℕ) (s : X → Fin p) (q : ProbDist X) (tag : Time k → Y) (m : ℕ) :=
  pushDist (frame g s) (q.prod (available μ tag m))

def clean (s : X → Fin p) (q : ProbDist X) (tag : Time k → Y) (m : ℕ) :=
  pushDist (fun z : X × Option Y => (s z.1,z.2)) (q.prod (stored μ tag m))

def process (g : ℕ) (s : X → Fin p) (q : ProbDist X) (tag : Time k → Y) (m : ℕ) :=
  tightProcess B (raw μ g s q tag m) (clean μ s q tag (m+1))

theorem heat (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Time k → Y) (m : ℕ) :
    (process μ B g s q tag m).heat / B.kT = loss μ tag m := by
  have f : Function.Injective (fun z : X × Option Y => (s z.1,z.2)) :=
    fun _ _ h => Prod.ext (inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  simp only [process,tightProcess,mul_div_cancel_left₀ _ B.kT_pos.ne',raw,clean]
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr (decode n hn hd inj ok).injOn,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr f.injOn,shannonEntropy_prod,shannonEntropy_prod]
  unfold loss
  ring

def timeLaw (k : ℕ) := pushDist (Option.map Prod.fst) (law n k)

theorem timing_entropy :
    shannonEntropy (timeLaw n k) = shannonEntropy (law n k) := by
  apply (shannonEntropy_push_eq_iff_injOn _ _).mpr
  have e (z : Log k) (h : 0 < (law n k).prob z) :
      Option.map (fun i => (i,false)) (Option.map Prod.fst z) = z := by
    rcases z with _|⟨i,_|_⟩
    · rfl
    · rfl
    · simp [law,logLaw,ProbDist.pointMass] at h
  intro x hx y hy eq
  exact (e x hx).symm.trans ((congrArg (Option.map (fun i => (i,false))) eq).trans (e y hy))

/-- The deadline merges a timeout with any hit assigned the same label. -/
def close (tag : Time k → Y) :=
  tightProcess B (stored μ tag k) (pushDist (fun z => some (tag z)) μ)

theorem close_heat (tag : Time k → Y) :
    (close μ B tag).heat / B.kT =
      shannonEntropy (stored μ tag k) - shannonEntropy (pushDist tag μ) := by
  have e : pushDist (fun z => some (tag z)) μ = pushDist some (pushDist tag μ) := by
    rw [pushDist_pushDist]; rfl
  simp only [close,tightProcess,mul_div_cancel_left₀ _ B.kT_pos.ne',e]
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr (show Function.Injective (@some Y) from fun _ _ h => Option.some.inj h).injOn]

theorem online (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (q : ProbDist X) (tag : Time k → Y) :
    (∑ j ∈ Finset.range k, (process (timeLaw n k) B g s q tag j).heat / B.kT) +
      (close (timeLaw n k) B tag).heat / B.kT =
      charge n B g s q (tag ∘ Option.map Prod.fst) := by
  simp only [heat _ n B hn hd inj ok,close_heat]
  rw [total,timing_entropy]
  have e := balance n B hn hd inj ok q (tag ∘ Option.map Prod.fst)
  rw [exact_cost n B hn hd inj ok q] at e
  rw [timeLaw,pushDist_pushDist]
  exact sub_eq_of_eq_add e.symm

/-- A single deterministic update per step works for every input law.
It reads only the disturbed phase and the previously stored cell. -/
theorem transition (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (tag : Time k → Y) (m : ℕ) [Nonempty X] :
    ∃ F : Fin p × Option Y → Fin p × Option Y,
      (∀ x u, F (frame g s (x,u)) = (s x,write tag m u)) ∧
      ∀ (ν : ProbDist (Time k)) (q : ProbDist X),
        pushDist F (raw ν g s q tag m) = clean ν s q tag (m+1) := by
  classical
  let F (z : Fin p × Option Y) :=
    let a := Function.invFun (frame (Y := Y) g s) z
    (s a.1,write tag m a.2)
  have e (x : X) (u : Option (Option Y)) :
      F (frame g s (x,u)) = (s x,write tag m u) := by
    simp only [F,Function.leftInverse_invFun (decode n hn hd inj ok) (x,u)]
  refine ⟨F,e,fun ν q => ?_⟩
  rw [raw,pushDist_pushDist,clean,← evolves,← pushDist_prod_map_snd,pushDist_pushDist]
  congr 1
  funext z
  exact e z.1 z.2

#print axioms transition
#print axioms decode
#print axioms heat
#print axioms timing_entropy
#print axioms close_heat
#print axioms online
#print axioms old
#print axioms causal
#print axioms evolves
#print axioms blank_entropy
#print axioms lossless
#print axioms split
#print axioms nonnegative
#print axioms full
#print axioms final_law
#print axioms total

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Bath

open scoped BigOperators

/-- A finite unitary acting on a classical register and an independent
bath diagonal in the chosen basis. No extra blank workspace is supplied. -/
structure Device (A D : Type*) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] where
  ν : ProbDist D
  U : Op (A × D)
  rows : U * Uᴴ = 1
  cols : Uᴴ * U = 1

variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  (W : Device A D)

def success (z : A) (j : A × D) := ∑ b, ‖W.U (z,b) j‖^2

def error (x z : A) := ∑ b, W.ν.prob b * (1-success W z (x,b))

theorem capacity (z : A) : ∑ j, success W z j = (Fintype.card D : ℝ) := by
  have row (i : A × D) : ∑ j, ‖W.U i j‖ ^ 2 = 1 := by
    have e := congrArg (fun M : Op (A × D) => (M i i).re) W.rows
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
      Complex.re_sum,Complex.ofReal_re,Complex.sq_norm,Matrix.one_apply_eq,Complex.one_re] using e
  unfold success
  rw [Finset.sum_comm]
  simp [row]

theorem bounded (z : A) (j : A × D) : success W z j ≤ 1 := by
  have e := congrArg (fun M : Op (A × D) => (M j j).re) W.cols
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_mul',
    Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re,
    Fintype.sum_prod_type] at e
  rw [← e]
  exact Finset.single_le_sum (f := fun a : A => ∑ b, ‖W.U (a,b) j‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ z)

theorem floor (x z : A) {r : ℝ} (low : ∀ b, r ≤ W.ν.prob b) :
    r * ((Fintype.card D : ℝ) - ∑ b, success W z (x,b)) ≤ error W x z := by
  have e : (Fintype.card D : ℝ) = ∑ _ : D, (1:ℝ) := by simp
  rw [e,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (low b) (sub_nonneg.mpr (bounded W z _))

/-- If two register inputs share a target, their conditional errors
sum to at least the mass of the uniform component of the bath. -/
theorem collision {x y : A} (ne : x ≠ y) (z : A) {r : ℝ} (hr : 0 ≤ r)
    (low : ∀ b, r ≤ W.ν.prob b) :
    r * Fintype.card D ≤ error W x z + error W y z := by
  have cap := capacity W z
  rw [Fintype.sum_prod_type] at cap
  have h : (∑ b, success W z (x,b)) + (∑ b, success W z (y,b)) ≤ (Fintype.card D : ℝ) := by
    rw [← cap,← Finset.sum_pair (f := fun a => ∑ b, success W z (a,b)) ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h hr,floor W x z low,floor W y z low]

/-- Reliability is required only on the support of the input law. -/
def Reliable {Z : Type*} [Fintype Z] (μ : ProbDist Z) (src dst : Z → A) (r : ℝ) :=
  0 ≤ r ∧ (∀ b, r ≤ W.ν.prob b) ∧
  ∀ z, 0 < μ.prob z → error W (src z) (dst z) < r * Fintype.card D / 2

theorem faithful {Z : Type*} [Fintype Z] {μ : ProbDist Z} {src dst : Z → A}
    (inj : Function.Injective src) {r : ℝ} (ok : Reliable W μ src dst r) :
    Set.InjOn dst {z | 0 < μ.prob z} := by
  intro x hx y hy e
  by_contra h
  have a := ok.2.2 x hx
  rw [e] at a
  linarith only [a,ok.2.2 y hy,collision W (inj.ne h) (dst y) ok.1 ok.2.1]

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {k p : ℕ} [NeZero p]
  (n : ℕ) {d g : ℕ} {s : X → Fin p}

def Reads (g : ℕ) (s : X → Fin p) (x : X) (μ : ProbDist (Time k)) (tag : Time k → Y)
    (m : ℕ) (U : Device (Fin p × Option Y) D) (r : ℝ) :=
  Reliable U (available μ tag m) (fun u => frame g s (x,u))
    (fun u => (s x,write tag m u)) r

theorem step_zero (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) (μ : ProbDist (Time k)) (tag : Time k → Y)
    (m : ℕ) (U : Device (Fin p × Option Y) D) {r : ℝ}
    (run : Reads g s x μ tag m U r) : loss μ tag m = 0 := by
  have f : Function.Injective (fun u : Option (Option Y) => frame g s (x,u)) :=
    fun _ _ h => (Prod.mk.inj (decode n hn hd inj ok h)).2
  rw [loss,sub_eq_zero,← evolves,eq_comm,shannonEntropy_push_eq_iff_injOn]
  intro a ha b hb e
  exact faithful U f run ha hb (Prod.ext rfl e)

theorem no_compression (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) (μ : ProbDist (Time k)) (tag : Time k → Y)
    (U : ℕ → Device (Fin p × Option Y) D) (V : Device (Option Y) D)
    (r : ℕ → ℝ) (run : ∀ m < k, Reads g s x μ tag m (U m) (r m))
    (last : Reliable V (stored μ tag k) id (fun y => some (finish tag y)) (r k)) :
    Set.InjOn tag {z | 0 < μ.prob z} := by
  have zero : (∑ j ∈ Finset.range k, loss μ tag j) = 0 :=
    Finset.sum_eq_zero fun j hj =>
      step_zero n hn hd inj ok x μ tag j (U j) (run j (Finset.mem_range.mp hj))
  have same : shannonEntropy (pushDist tag μ) = shannonEntropy (stored μ tag k) := by
    rw [← final_law,shannonEntropy_push_eq_iff_injOn]
    intro a ha b hb e
    exact faithful V Function.injective_id last ha hb (congrArg some e)
  rw [← shannonEntropy_push_eq_iff_injOn]
  have e := total μ tag
  linarith only [e,same,zero]

def Exact {Z : Type*} [Fintype Z] (μ : ProbDist Z) (src dst : Z → A) :=
  (∀ b, 0 < W.ν.prob b) ∧ ∀ z, 0 < μ.prob z → error W (src z) (dst z) = 0

theorem reliable [Nonempty D] {Z : Type*} [Fintype Z] {μ : ProbDist Z} {src dst : Z → A}
    (h : Exact W μ src dst) : ∃ r, Reliable W μ src dst r := by
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ W.ν.prob Finset.univ_nonempty
  refine ⟨W.ν.prob b,(h.1 b).le,fun y => hb y (Finset.mem_univ _),fun z hz => ?_⟩
  rw [h.2 z hz]
  exact div_pos (mul_pos (h.1 b) (by exact_mod_cast Fintype.card_pos)) (by norm_num)

theorem exact_requires_memory [Nonempty D] (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) (μ : ProbDist (Time k)) (tag : Time k → Y)
    (U : ℕ → Device (Fin p × Option Y) D) (V : Device (Option Y) D)
    (run : ∀ m < k, Exact (U m) (available μ tag m) (fun u => frame g s (x,u))
      (fun u => (s x,write tag m u)))
    (last : Exact V (stored μ tag k) id (fun y => some (finish tag y))) :
    Set.InjOn tag {z | 0 < μ.prob z} := by
  obtain ⟨a,ha⟩ := reliable V last
  have each (m : ℕ) : ∃ r, (m < k → Reads g s x μ tag m (U m) r) ∧ (m = k → r = a) := by
    by_cases h : m < k
    · obtain ⟨r,hr⟩ := reliable (U m) (run m h)
      exact ⟨r,fun _ => hr,fun e => (h.ne e).elim⟩
    · exact ⟨a,fun e => (h e).elim,fun _ => rfl⟩
  choose r hr using each
  apply no_compression n hn hd inj ok x μ tag U V r (fun m h => (hr m).1 h)
  rwa [(hr k).2 rfl]

theorem positive_projection (q : ProbDist (Log k)) (h : 0 < q.prob none)
    (pos : ∀ i, q.prob (some (i,false)) ≠ 0) (t : Time k) :
    0 < (pushDist (Option.map Prod.fst) q).prob t := by
  cases t with
  | none => exact h.trans_le (le_pushDist_prob (Option.map Prod.fst) q none)
  | some i =>
    have e := lt_of_le_of_ne (q.nonneg (some (i,false))) (pos i).symm
    exact e.trans_le (le_pushDist_prob (Option.map Prod.fst) q (some (i,false)))

theorem all_times (hn : 0 < n) (t : Time k) : 0 < (timeLaw n k).prob t := by
  refine positive_projection (law n k) (Feedback.positive n (Slow.times n) k) ?_ t
  intro i
  change mass (Slow.times n) n i.val * (ProbDist.pointMass false).prob false ≠ 0
  exact mul_ne_zero (Durable.support_ne (Parity.Price.positive_mass n hn i.val))
    (by simp [ProbDist.pointMass])

#print axioms positive_projection

theorem slots (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) (tag : Time k → Y)
    (U : ℕ → Device (Fin p × Option Y) D) (V : Device (Option Y) D)
    (r : ℕ → ℝ) (run : ∀ m < k, Reads g s x (timeLaw n k) tag m (U m) (r m))
    (last : Reliable V (stored (timeLaw n k) tag k) id (fun y => some (finish tag y)) (r k)) :
    k + 1 ≤ Fintype.card Y := by
  have e := no_compression n hn hd inj ok x (timeLaw n k) tag U V r run last
  have mono : Function.Injective tag := fun a b h => e (all_times n hn a) (all_times n hn b) h
  simpa [Time] using Fintype.card_le_of_injective tag mono

#print axioms slots
#print axioms all_times
#print axioms reliable
#print axioms exact_requires_memory
#print axioms capacity
#print axioms bounded
#print axioms floor
#print axioms collision
#print axioms faithful
#print axioms step_zero
#print axioms no_compression

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Bath

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Workspace

variable {X Y D : Type*} {k p : ℕ} [NeZero p]

def code (tag : Time k → Y) (aux : Time k → D) (t : Time k) := (tag t,aux t)

def held (tag : Time k → Y) (aux : Time k → D) (o : D) : Time k → Option Y × D
  | none => (none,o)
  | some i => (some (tag (some i)),aux (some i))

theorem held_inj {tag : Time k → Y} {aux : Time k → D} (o : D)
    (h : Function.Injective (code tag aux)) : Function.Injective (held tag aux o) := by
  rintro (_|i) (_|j) e
  · rfl
  · simp [held] at e
  · simp [held] at e
  · apply h
    simpa [code,held] using e

abbrev Register (p : ℕ) (Y D : Type*) := Fin p × Option Y × D

/-- At stage i, a hit arrives as a shifted phase with a blank cell.
All other cells, including previous hits, are left alone. -/
def before (g : ℕ) (s : X → Fin p) (tag : Time k → Y) (aux : Time k → D)
    (o : D) (i : Fin k) (z : X × Time k) : Register p Y D :=
  if z.2 = some i then (shift g s (true,z.1),none,o)
  else (s z.1,held tag aux o z.2)

def ready (s : X → Fin p) (tag : Time k → Y) (aux : Time k → D) (o : D)
    (z : X × Time k) : Register p Y D := (s z.1,held tag aux o z.2)

def done (s : X → Fin p) (tag : Time k → Y) (aux : Time k → D)
    (z : X × Time k) : Register p Y D := (s z.1,some (tag z.2),aux z.2)

def Runs (g : ℕ) (s : X → Fin p) (tag : Time k → Y) (aux : Time k → D) (o : D) :=
  (∀ i : Fin k, ∃ U : Equiv.Perm (Register p Y D),
    ∀ z, U (before g s tag aux o i z) = ready s tag aux o z) ∧
  ∃ V : Equiv.Perm (Register p Y D), ∀ z, V (ready s tag aux o z) = done s tag aux z

variable (n : ℕ) {g d : ℕ} {s : X → Fin p} {tag : Time k → Y} {aux : Time k → D}

theorem before_inj (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (o : D) (i : Fin k) (h : Function.Injective (code tag aux)) :
    Function.Injective (before g s tag aux o i) := by
  have f := distinct n hn hd inj ok
  rintro ⟨x,t⟩ ⟨y,u⟩ e
  simp only [before] at e
  split_ifs at e with a b b
  · exact Prod.ext (Prod.mk.inj (f (Prod.mk.inj e).1)).2 (a.trans b.symm)
  · have eq : shift g s (true,x) = shift g s (false,y) := (Prod.mk.inj e).1
    exact (by have := (Prod.mk.inj (f eq)).1; contradiction)
  · have eq : shift g s (false,x) = shift g s (true,y) := (Prod.mk.inj e).1
    exact (by have := (Prod.mk.inj (f eq)).1; contradiction)
  · exact Prod.ext (inj (Prod.mk.inj e).1) (held_inj o h (Prod.mk.inj e).2)

theorem construct [Finite X] (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (o : D) (h : Function.Injective (code tag aux)) :
    Runs g s tag aux o := by
  have a : Function.Injective (ready s tag aux o) := by
    intro x y e
    exact Prod.ext (inj (Prod.mk.inj e).1) (held_inj o h (Prod.mk.inj e).2)
  have b : Function.Injective (done s tag aux) := by
    intro x y e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨c,f⟩ := Prod.mk.inj v
    exact Prod.ext (inj u) (h (Prod.ext (Option.some.inj c) f))
  exact ⟨fun i => Equiv.Perm.exists_extending_pair _ _ (before_inj n hn hd inj ok o i h) a,
    Equiv.Perm.exists_extending_pair _ _ a b⟩

theorem necessary (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) {o : D} (run : Runs g s tag aux o) :
    Function.Injective (code tag aux) := by
  have f := distinct n hn hd inj ok
  obtain ⟨V,hV⟩ := run.2
  have sep (i : Fin k) (t : Time k) (ne : t ≠ some i) :
      code tag aux (some i) ≠ code tag aux t := by
    intro e
    have same : done s tag aux (x,some i) = done s tag aux (x,t) := by
      exact Prod.ext rfl (Prod.ext (congrArg some (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    rw [← hV,← hV] at same
    have a := V.injective same
    obtain ⟨U,hU⟩ := run.1 i
    rw [← hU,← hU] at a
    have b := U.injective a
    simp only [before,ne,ite_true,ite_false] at b
    have eq : shift g s (true,x) = shift g s (false,x) := (Prod.mk.inj b).1
    have := (Prod.mk.inj (f eq)).1
    contradiction
  rintro (_|i) (_|j) e
  · rfl
  · exact (sep j none (by simp) e.symm).elim
  · exact (sep i none (by simp) e).elim
  · by_contra ne
    exact sep i (some j) (Ne.symm ne) e

theorem size [Finite X] [Fintype D] [DecidableEq Y] (hn : 0 < n) (hd : 0 < d)
    (inj : Function.Injective s) (ok : Robust n d g s) (x : X) (o : D) (label : Time k → Y) :
    (∃ a : Time k → D, Runs g s label a o) ↔
      ∀ y, Fintype.card {t // label t = y} ≤ Fintype.card D := by
  constructor
  · rintro ⟨a,ha⟩ y
    apply Fintype.card_le_of_injective (fun t : {t // label t = y} => a t.val)
    intro u v e
    exact Subtype.ext (necessary n hn hd inj ok x ha (Prod.ext (u.property.trans v.property.symm) e))
  · intro h
    let f (y : Y) : {t // label t = y} ↪ D :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (h y))
    let a (t : Time k) := f (label t) ⟨t,rfl⟩
    refine ⟨a,construct n hn hd inj ok o ?_⟩
    intro u v e
    obtain ⟨eq,b⟩ := Prod.mk.inj e
    have rep (t : Time k) (y : Y) (he : label t = y) : a t = f y ⟨t,he⟩ := by
      subst y; rfl
    change a u = a v at b
    rw [rep u (label v) eq,rep v (label v) rfl] at b
    exact congrArg Subtype.val ((f (label v)).injective b)

variable [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]

def erase (B : ThermalBath) (μ : ProbDist (Time k)) (label : Time k → Y)
    (a : Time k → D) (o : D) :=
  tightProcess B (pushDist (code label a) μ) (pushDist (fun t => (label t,o)) μ)

theorem clean_entropy (μ : ProbDist (Time k)) (label : Time k → Y) (o : D) :
    shannonEntropy (pushDist (fun t => (label t,o)) μ) = shannonEntropy (pushDist label μ) := by
  let f (y : Y) := (y,o)
  have e : pushDist (fun t => (label t,o)) μ = pushDist f (pushDist label μ) := by
    rw [pushDist_pushDist]; rfl
  rw [e,shannonEntropy_push_eq_iff_injOn]
  exact (show Function.Injective f from fun _ _ h => (Prod.mk.inj h).1).injOn

/-- This is the entropy-drop price for clearing the auxiliary index
jointly with the visible label while leaving the latter intact. -/
theorem price (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) {o : D} (run : Runs g s tag aux o)
    (B : ThermalBath) (μ : ProbDist (Time k)) :
    (erase B μ tag aux o).heat / B.kT =
      shannonEntropy μ - shannonEntropy (pushDist tag μ) := by
  simp only [erase,tightProcess,mul_div_cancel_left₀ _ B.kT_pos.ne',clean_entropy]
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr (necessary n hn hd inj ok x run).injOn]

theorem minimum [Fintype X] [DecidableEq X] (hn : 0 < n) (hd : 0 < d) (inj : Function.Injective s)
    (ok : Robust n d g s) (x : X) {o : D} (run : Runs g s tag aux o)
    (B : ThermalBath) (P : ThermodynamicProcess (Ω := Y × D) B)
    (initial : P.initial = pushDist (code tag aux) (timeLaw n k))
    (final : P.final = pushDist (fun t => (tag t,o)) (timeLaw n k)) :
    charge n B g s (ProbDist.pointMass x) (tag ∘ Option.map Prod.fst) ≤ P.heat / B.kT := by
  have e := heat_ge_of_second_law P
  rw [initial,final,clean_entropy,(shannonEntropy_push_eq_iff_injOn _ _).mpr
    (necessary n hn hd inj ok x run).injOn,timing_entropy] at e
  have h := balance n B hn hd inj ok (ProbDist.pointMass x) (tag ∘ Option.map Prod.fst)
  rw [exact_cost n B hn hd inj ok (ProbDist.pointMass x)] at h
  change _ + _ = shannonEntropy (law n k) at h
  rw [timeLaw,pushDist_pushDist,← h,add_sub_cancel_right,mul_comm] at e
  exact (le_div_iff₀ B.kT_pos).mpr e

#print axioms clean_entropy
#print axioms price
#print axioms minimum
#print axioms held_inj
#print axioms before_inj
#print axioms construct
#print axioms necessary
#print axioms size

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Workspace

namespace Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Workspace.Swap

open Filter Topology

variable {A : Type*} [Fintype A]

def Full (q : ProbDist A) := ∀ i, 0 < q.prob i

/-- Dimensionless cell energy. A fresh cell with these levels has
Gibbs law q at the chosen temperature. -/
def level (q : ProbDist A) (i : A) := -Real.log (q.prob i)

theorem thermal {q : ProbDist A} (h : Full q) (i : A) :
    Real.exp (-level q i) = q.prob i := by
  rw [level,neg_neg,Real.exp_log (h i)]

/-- The system and fresh cell exchange their basis labels. -/
def swap : Equiv.Perm (A × A) := Equiv.prodComm _ _

theorem exchange [DecidableEq A] (p q : ProbDist A) :
    pushDist swap (p.prod q) = q.prod p := by
  ext z
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single (swap.symm z)]
  · simp [swap,ProbDist.prod,mul_comm]
  · intro j _ ne
    rw [ite_eq_right (fun e => ne (swap.eq_symm_apply.mpr e))]
  · simp

/-- Mean energy deposited into this cell in bath units. -/
def heat (p q : ProbDist A) :=
  ∑ i, (p.prob i - q.prob i) * level q i

theorem lower (p q : ProbDist A) (hq : Full q) :
    shannonEntropy p - shannonEntropy q ≤ heat p q := by
  have point (i : A) :
      Real.negMulLog (p.prob i) - Real.negMulLog (q.prob i) + p.prob i - q.prob i ≤
        (p.prob i - q.prob i) * level q i := by
    rcases (p.nonneg i).eq_or_lt with h|h
    · rw [← h,Real.negMulLog,Real.negMulLog,level]
      linarith [hq i]
    have e := Real.log_le_sub_one_of_pos (div_pos (hq i) h)
    rw [Real.log_div (hq i).ne' h.ne'] at e
    have a := mul_le_mul_of_nonneg_right e h.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at a
    unfold Real.negMulLog level
    linarith
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_eq_one,q.sum_eq_one,
    add_sub_cancel_right,shannonEntropy,heat] using b

variable (p q : ProbDist A)

def mix (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : ProbDist A where
  prob i := (1-t) * p.prob i + t * q.prob i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (p.nonneg i))
    (mul_nonneg ht.1 (q.nonneg i))
  sum_eq_one := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    p.sum_eq_one,q.sum_eq_one]; ring

variable (N : ℕ)

def line (j : ℕ) :=
  if h : 0 < N ∧ j ≤ N then
    mix p q (j/N : ℝ) ⟨by positivity,
      (div_le_one (by exact_mod_cast h.1 : (0:ℝ) < N)).mpr (by exact_mod_cast h.2)⟩
  else q

theorem at_index (hN : 0 < N) {j : ℕ} (hj : j ≤ N) (i : A) :
    (line p q N j).prob i = (1-(j:ℝ)/N) * p.prob i + (j:ℝ)/N * q.prob i := by
  rw [line,dite_eq_left ⟨hN,hj⟩]
  rfl

theorem ends (hN : 0 < N) : line p q N 0 = p ∧ line p q N N = q := by
  have nz : (N:ℝ) ≠ 0 := by positivity
  constructor
  · ext i; simp [at_index p q N hN (Nat.zero_le _)]
  · ext i; simp [at_index p q N hN le_rfl,nz]

theorem positive (hp : Full p) (hq : Full q) (j : ℕ) : Full (line p q N j) := by
  intro i
  unfold line
  split
  next h =>
    simp only [mix]
    have le : (j:ℝ)/N ≤ 1 :=
      (div_le_one (by exact_mod_cast h.1 : (0:ℝ) < N)).mpr (by exact_mod_cast h.2)
    by_cases z : j = 0
    · simpa [z] using hp i
    have hn := h.1
    have hj := Nat.pos_of_ne_zero z
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr le) (p.nonneg i))
      (mul_pos (by positivity) (hq i))
  · exact hq i

def slope (r : ProbDist A) := ∑ i, (p.prob i - q.prob i) * level r i

theorem pair (hN : 0 < N) {j : ℕ} (hj : j < N) :
    let a := line p q N j
    let b := line p q N (j+1)
    heat a b + heat b a = (slope p q b - slope p q a) / N := by
  dsimp only [heat,slope]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [at_index p q N hN hj.le,at_index p q N hN hj,Nat.cast_succ]
  ring

def total (N : ℕ) := ∑ j ∈ Finset.range N, heat (line p q N j) (line p q N (j+1))

theorem estimate (hp : Full p) (hq : Full q) (hN : 0 < N) :
    0 ≤ total p q N - (shannonEntropy p - shannonEntropy q) ∧
    total p q N - (shannonEntropy p - shannonEntropy q) ≤ (slope p q q - slope p q p) / N := by
  let a := line p q N
  let H (j : ℕ) := shannonEntropy (a j)
  let S (j : ℕ) := slope p q (a j)
  let gap (j : ℕ) := heat (a j) (a (j+1)) + (H (j+1) - H j)
  have both (j : ℕ) (hj : j ∈ Finset.range N) : 0 ≤ gap j ∧ gap j ≤ (S (j+1) - S j)/N := by
    have e := pair p q N hN (Finset.mem_range.mp hj)
    change heat (a j) (a (j+1)) + heat (a (j+1)) (a j) = (S (j+1) - S j)/N at e
    have pos := positive p q N hp hq
    have f : H j - H (j+1) ≤ heat (a j) (a (j+1)) := lower _ _ (pos _)
    have b : H (j+1) - H j ≤ heat (a (j+1)) (a j) := lower _ _ (pos _)
    unfold gap
    constructor <;> linarith only [e,f,b]
  have low := Finset.sum_nonneg (s := Finset.range N) (fun j hj => (both j hj).1)
  have high := Finset.sum_le_sum (s := Finset.range N) (fun j hj => (both j hj).2)
  rw [← Finset.sum_div,Finset.sum_range_sub S] at high
  have eq : ∑ j ∈ Finset.range N, gap j = total p q N - (shannonEntropy p - shannonEntropy q) := by
    unfold gap
    rw [Finset.sum_add_distrib,Finset.sum_range_sub H]
    change total p q N + (shannonEntropy (line p q N N) - shannonEntropy (line p q N 0)) = _
    rw [(ends p q N hN).1,(ends p q N hN).2]
    ring
  rw [eq] at low high
  unfold S a at high
  rw [(ends p q N hN).1,(ends p q N hN).2] at high
  exact ⟨low,high⟩

theorem limit (hp : Full p) (hq : Full q) :
    Tendsto (total p q) atTop (𝓝 (shannonEntropy p - shannonEntropy q)) := by
  have small : Tendsto (fun m : ℕ => (slope p q q - slope p q p) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds small ((eventually_gt_atTop 0).mono fun m h => (estimate p q m hp hq h).1)
      ((eventually_gt_atTop 0).mono fun m h => (estimate p q m hp hq h).2)

variable [Nonempty A]

def soft (m : ℕ) := mix p ProbDist.uniform (1 / ((m:ℝ)+1))
  ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

theorem soft_full (m : ℕ) : Full (soft p m) := by
  intro i
  have a : 0 ≤ 1 - 1 / ((m:ℝ)+1) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by simp))
  exact add_pos_of_nonneg_of_pos (mul_nonneg a (p.nonneg i))
    (mul_pos (by positivity) (by simp [ProbDist.uniform]; positivity))

theorem approx (i : A) : Tendsto (fun m => (soft p m).prob i) atTop (𝓝 (p.prob i)) := by
  have t : Tendsto (fun m : ℕ => 1 / ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := ((t.const_sub 1).mul_const (p.prob i)).add
    (t.mul_const ((ProbDist.uniform : ProbDist A).prob i))
  simpa [soft,mix] using h

theorem entropy_limit : Tendsto (fun m => shannonEntropy (soft p m)) atTop
    (𝓝 (shannonEntropy p)) := by
  unfold shannonEntropy
  apply tendsto_finsetSum
  intro i _
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp (approx p i)

theorem first_limit : Tendsto (fun m => heat p (soft p m)) atTop (𝓝 0) := by
  have e (m : ℕ) : heat p (soft p m) =
      (∑ i, p.prob i * level (soft p m) i) - shannonEntropy (soft p m) := by
    unfold heat shannonEntropy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold level Real.negMulLog
    ring
  have a : Tendsto (fun m => ∑ i, p.prob i * level (soft p m) i)
      atTop (𝓝 (shannonEntropy p)) := by
    unfold shannonEntropy
    apply tendsto_finsetSum
    intro i _
    by_cases h : p.prob i = 0
    · simp [h]
    have b := (((approx p i).log h).neg).const_mul (p.prob i)
    simpa [level,Real.negMulLog] using b
  simp only [e]
  simpa only [sub_self] using a.sub (entropy_limit p)

/-- First swap into a smoothed input law, then follow a positive
path between the smoothed endpoints. The final law is soft q m. -/
def protocol (m j : ℕ) := heat p (soft p m) + total (soft p m) (soft q m) j

theorem reversible_limit :
    Tendsto (fun m => heat p (soft p m) +
      (shannonEntropy (soft p m) - shannonEntropy (soft q m))) atTop
      (𝓝 (shannonEntropy p - shannonEntropy q)) := by
  simpa using (first_limit p).add ((entropy_limit p).sub (entropy_limit q))

theorem attainable {ε : ℝ} (hε : 0 < ε) :
    ∃ m j : ℕ, 0 < j ∧ (∀ i, |(soft q m).prob i - q.prob i| < ε) ∧
      |protocol p q m j - (shannonEntropy p - shannonEntropy q)| < ε := by
  have near : ∀ᶠ m : ℕ in atTop, ∀ i, |(soft q m).prob i - q.prob i| < ε := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (approx q i) ε hε)
  obtain ⟨m,hm,hm'⟩ := (near.and (Metric.tendsto_nhds.mp
    (reversible_limit p q) (ε/2) (half_pos hε))).exists
  have h := (limit _ _ (soft_full p m) (soft_full q m)).const_add (heat p (soft p m))
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and
    (Metric.tendsto_nhds.mp h (ε/2) (half_pos hε))).exists
  refine ⟨m,j,hj,hm,?_⟩
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hj' hm').trans_eq (add_halves ε))

variable {Y D : Type*} [Fintype Y] [DecidableEq Y] [Fintype D] [Nonempty D]

def givenLaw (J : ProbDist (Y × D)) (y : Y) : ProbDist D where
  prob i := if (fstDist J).prob y = 0 then ProbDist.uniform.prob i
    else J.prob (y,i) / (fstDist J).prob y
  nonneg i := by
    split
    · exact ProbDist.nonneg _ _
    exact div_nonneg (J.nonneg _) ((fstDist J).nonneg _)
  sum_eq_one := by
    by_cases h : (fstDist J).prob y = 0
    · simp only [h,ite_true]; exact ProbDist.sum_eq_one _
    simp only [ite_eq_right h,← Finset.sum_div]
    have e : (fstDist J).prob y = ∑ i, J.prob (y,i) := by
      simp only [fstDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ ne; simp [ne]
      · simp
    rw [← e,div_self h]

variable [DecidableEq D]

omit [DecidableEq D] in
theorem conditional_entropy (J : ProbDist (Y × D)) :
    ∑ y, (fstDist J).prob y * shannonEntropy (givenLaw J y) = condEntropy J := by
  simp only [condEntropy,Fintype.sum_prod_type,shannonEntropy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (fstDist J).prob y = 0
  · have z : J.prob (y,i) = 0 := le_antisymm ((le_fstDist_prob J (y,i)).trans_eq h) (J.nonneg _)
    simp [h,z]
  simp only [givenLaw,ite_eq_right h,Real.negMulLog]
  field_simp

/-- The visible label selects the protocol. Only the auxiliary coordinate
is swapped. Heat is averaged over the original label distribution. -/
theorem conditional_reset (J : ProbDist (Y × D)) (o : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ m j : Y → ℕ, (∀ y, 0 < j y) ∧ (∀ y, 1 - (soft (ProbDist.pointMass o) (m y)).prob o < ε) ∧
      |(∑ y, (fstDist J).prob y * protocol (givenLaw J y) (ProbDist.pointMass o) (m y) (j y)) -
        condEntropy J| ≤ ε := by
  choose m j h using fun y => attainable (givenLaw J y) (ProbDist.pointMass o) hε
  refine ⟨m,j,fun y => (h y).1,?_,?_⟩
  · intro y
    have a := (abs_lt.mp ((h y).2.1 o)).1
    simp [ProbDist.pointMass] at a
    exact sub_lt_iff_lt_add.mpr a
  rw [← conditional_entropy,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ y, (fstDist J).prob y * ε := by
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_sub,abs_mul,abs_of_nonneg ((fstDist J).nonneg y)]
      apply mul_le_mul_of_nonneg_left _ ((fstDist J).nonneg y)
      simpa [shannonEntropy_pointMass] using (h y).2.2.le
    _ = ε := by rw [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

omit [Nonempty D] in
theorem workspace_eq {k : ℕ} (B : ThermalBath) (μ : ProbDist (Time k))
    (tag : Time k → Y) (aux : Time k → D) (o : D) :
    condEntropy (pushDist (code tag aux) μ) = (erase B μ tag aux o).heat / B.kT := by
  have a := shannonEntropy_eq_add_condEntropy (pushDist (code tag aux) μ)
  rw [fstDist,pushDist_pushDist] at a
  change _ = shannonEntropy (pushDist tag μ) + _ at a
  simp only [erase,tightProcess,mul_div_cancel_left₀ _ B.kT_pos.ne',clean_entropy]
  linarith

#print axioms conditional_entropy
#print axioms conditional_reset
#print axioms workspace_eq
#print axioms soft_full
#print axioms approx
#print axioms entropy_limit
#print axioms first_limit
#print axioms reversible_limit
#print axioms attainable
#print axioms thermal
#print axioms exchange
#print axioms lower
#print axioms at_index
#print axioms ends
#print axioms positive
#print axioms pair
#print axioms estimate
#print axioms limit

end Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum.Delay.Detector.Binary.Fixed.Reference.Offset.Slip.Side.Stream.Workspace.Swap

end PhaseFlow

end Exchange

end Hidden

end Latest

end Tape

end Retarded

end Focusing

end
end Unification.RegistrationCore.PhaseOrbit
