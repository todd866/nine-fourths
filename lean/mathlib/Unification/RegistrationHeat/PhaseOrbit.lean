import Unification.RegistrationHeat.QuantumStretch

/-!
# A finite phase orbit behind a quantum cut

One tick multiplies each mode by a unit complex phase. A readout
uniformly averaging a full common period keeps exactly the pairs with
equal phases. Individual ticks remain unitary. The averaging rule and
the choice of frequencies are model inputs. The record process and
the geometric identification are inherited from QuantumStretch.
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
