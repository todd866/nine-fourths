import Unification.PrimeGasControl
import Unification.ShearClockGenerator
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Lagrange

/-!
# Energy weights recorded by a prepared state

For finitely many positive integer labels, evolve each coordinate at angular
frequency `log n`. The overlap of a preparation with its time translate reads
the squared norm of its projection onto each energy space. A full basis trace
instead reads each space's dimension. Real times include every sampled orbit
`t_j = j Δ`; distinct energies can alias after sampling.
-/

namespace Unification.CyclicTimeRecord

open Complex
open scoped BigOperators ComplexConjugate ComplexOrder

/-- Free diagonal evolution of a prepared state in energy-space coordinates. -/
noncomputable def evolve {α : Type*} (label : α → ℕ+) {d : α → ℕ}
    (v : ∀ a, Fin (d a) → ℂ) (t : ℝ) (a : α) (b : Fin (d a)) : ℂ :=
  ShearClockGenerator.phase (Real.log (label a : ℝ)) t * v a b

/-- Squared Hilbert norm of the prepared vector projected onto a single energy block. -/
noncomputable def blockWeight {α : Type*} {d : α → ℕ} (v : ∀ a, Fin (d a) → ℂ)
    (a : α) : ℝ := ∑ b, Complex.normSq (v a b)

variable {α : Type*} [Fintype α] (label : α → ℕ+) {d : α → ℕ}

/-- The complex scalar return amplitude, measured against the original preparation. -/
noncomputable def returnSignal (v : ∀ a, Fin (d a) → ℂ) (t : ℝ) : ℂ :=
  ∑ a, ∑ b, conj (v a b) * evolve label v t a b

theorem spectral_weights (v : ∀ a, Fin (d a) → ℂ) (t : ℝ) :
    returnSignal label v t = ∑ a, (blockWeight v a : ℂ) *
      ShearClockGenerator.phase (Real.log (label a : ℝ)) t := by
  unfold returnSignal blockWeight evolve
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

omit [Fintype α] in
/-- Every linear combination of time translates stays on the prepared line in each block. -/
theorem orbit_combination_on_block {J : Type*} [Fintype J]
    (v : ∀ a, Fin (d a) → ℂ) (t : J → ℝ) (c : J → ℂ) (a : α) :
    ∃ z : ℂ, ∀ b, ∑ j, c j * evolve label v (t j) a b = z * v a b := by
  refine ⟨∑ j, c j * ShearClockGenerator.phase (Real.log (label a : ℝ)) (t j), ?_⟩
  intro b
  simp [evolve, Finset.sum_mul, mul_assoc]

private theorem phase_lag (ω t u : ℝ) :
    conj (ShearClockGenerator.phase ω t) * ShearClockGenerator.phase ω u =
      ShearClockGenerator.phase ω (u - t) := by
  unfold ShearClockGenerator.phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

/-- Any finite sampling of the measured return kernel is a positive semidefinite Gram matrix. -/
theorem return_kernel_posSemidef {J : Type*} [Fintype J] (v : ∀ a, Fin (d a) → ℂ)
    (t : J → ℝ) : Matrix.PosSemidef (n := J) (fun i j ↦ returnSignal label v (t j - t i)) := by
  classical
  let U : Matrix (Σ a, Fin (d a)) J ℂ := fun ⟨a,b⟩ j ↦ evolve label v (t j) a b
  suffices h : (fun i j ↦ returnSignal label v (t j - t i) : Matrix J J ℂ) =
      U.conjTranspose * U by rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self U
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  unfold returnSignal
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  change conj (v a b) * evolve label v (t j - t i) a b =
    conj (evolve label v (t i) a b) * evolve label v (t j) a b
  simp only [evolve, map_mul]
  rw [← phase_lag]
  ring

private theorem sampled_phase (ω δ : ℝ) (k : ℕ) :
    ShearClockGenerator.phase ω ((k : ℝ) * δ) = (ShearClockGenerator.phase ω δ)^k := by
  unfold ShearClockGenerator.phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- With distinct one-step phases, the first `card α` complex return amplitudes
determine every block weight. The linear filter depends only on the phase nodes. -/
theorem weight_from_samples (δ : ℝ)
    (hinj : Function.Injective (fun a ↦ ShearClockGenerator.phase (Real.log (label a : ℝ)) δ))
    (a : α) : ∃ c : ℕ → ℂ, ∀ (d : α → ℕ) (v : ∀ b, Fin (d b) → ℂ),
    ∑ k ∈ Finset.range (Fintype.card α), c k * returnSignal label v ((k : ℝ) * δ) =
      (blockWeight v a : ℂ) := by
  classical
  let node (b : α) := ShearClockGenerator.phase (Real.log (label b : ℝ)) δ
  let P := Lagrange.basis Finset.univ node a
  have hnodes : Set.InjOn node (Finset.univ : Finset α) := hinj.injOn
  have hmem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hcard := Finset.card_pos.mpr ⟨a, hmem⟩
  have hdeg : P.natDegree < Fintype.card α := by
    rw [show P.natDegree = (Finset.univ : Finset α).card - 1 from Lagrange.natDegree_basis hnodes hmem]
    simpa using Nat.sub_lt hcard (by decide : 0 < 1)
  refine ⟨P.coeff, fun d v ↦ ?_⟩
  simp only [spectral_weights, sampled_phase, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, (blockWeight v b : ℂ) * P.eval (node b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change P.coeff k * (_ * node b ^ k) = _ * (P.coeff k * node b ^ k)
      ring
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · simp [P, Lagrange.eval_basis_self hnodes hmem]
      · intro b hb hba
        simp [P, Lagrange.eval_basis_of_ne hba.symm hb]
      · simp

/-- Splitting amplitudes among arbitrarily many degenerate copies is invisible if
the squared projection norms are preserved. -/
theorem equal_record_of_equal_weights {d' : α → ℕ} (v : ∀ a, Fin (d a) → ℂ)
    (w : ∀ a, Fin (d' a) → ℂ) (h : ∀ a, blockWeight v a = blockWeight w a) :
    returnSignal label v = returnSignal label w := by
  funext t
  simp only [spectral_weights, h]

/-- Use one representative of each energy space and leave the remaining copies empty. -/
def prepareOne {d : α → ℕ} (hd : ∀ a, 0 < d a) (amp : α → ℂ) (a : α) (b : Fin (d a)) : ℂ :=
  if b = ⟨0, hd a⟩ then amp a else 0

omit [Fintype α] in
@[simp] theorem prepareOne_weight (hd : ∀ a, 0 < d a) (amp : α → ℂ) (a : α) :
    blockWeight (prepareOne hd amp) a = Complex.normSq (amp a) := by
  simp [blockWeight, prepareOne, apply_ite Complex.normSq]

/-- The full unnormalized basis trace counts all copies, independently of preparation. -/
noncomputable def basisTrace (d : α → ℕ) (t : ℝ) : ℂ :=
  ∑ a, ∑ _ : Fin (d a), ShearClockGenerator.phase (Real.log (label a : ℝ)) t

theorem trace_weights (d : α → ℕ) (t : ℝ) :
    basisTrace label d t = ∑ a, (d a : ℂ) * ShearClockGenerator.phase (Real.log (label a : ℝ)) t := by
  simp [basisTrace, nsmul_eq_mul]

/-- Equal overlap with every microscopic basis state realizes the trace up to the known
preparation weight. Within a finite window a normalized flat vector gives the normalized trace. -/
theorem flat_record_is_trace (d : α → ℕ) (c : ℂ) (t : ℝ) :
    returnSignal label (d := d) (fun _ _ ↦ c) t =
      (Complex.normSq c : ℂ) * basisTrace label d t := by
  rw [spectral_weights, trace_weights, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [blockWeight, nsmul_eq_mul]
  ring

/-- The control's 27 distinguishable ancillary states at multiplicative scales 1, 16, 256. -/
abbrev Ancilla := Unit ⊕ (Fin 10 ⊕ Fin 16)

def scale : Ancilla → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 16
  | .inr (.inr _) => 256

theorem ancilla_partition (s : ℂ) :
    ∑ a : Ancilla, exp (-s * (Real.log (scale a) : ℂ)) = PrimeGasControl.factor s := by
  have h : Real.log 256 = 2 * PrimeGasControl.gap := by
    rw [show (256 : ℝ) = 16^2 by norm_num, Real.log_pow]
    norm_num [PrimeGasControl.gap]
  rw [PrimeGasControl.finite_gibbs_sum]
  simp only [Fintype.sum_sum_type, scale, Fintype.card_unique, Nat.cast_one, Real.log_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h, Complex.ofReal_mul, Complex.ofReal_ofNat]
  unfold PrimeGasControl.gap
  ring

/-- In the product with the prime gas, an ancillary state at scale `r` can contribute
to label `n` precisely when there is a unique positive base-gas label `m` with `r*m=n`. -/
theorem base_label_exists_iff (n : ℕ+) (a : Ancilla) :
    (∃! m : ℕ, 0 < m ∧ scale a * m = n) ↔ scale a ∣ (n : ℕ) := by
  constructor
  · rintro ⟨m, ⟨_, hm⟩, _⟩
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    have hr : 0 < scale a := by rcases a with h | h | h <;> norm_num [scale]
    refine ⟨m, ⟨?_,hm.symm⟩, ?_⟩
    · by_contra! hm'
      have hm0 := Nat.eq_zero_of_le_zero hm'
      rw [hm0, Nat.mul_zero] at hm
      exact n.ne_zero hm
    · intro m' hm'
      exact Nat.eq_of_mul_eq_mul_left hr (hm'.2.trans hm)

/-- Each allowed ancillary state contributes one basis direction at total energy `log n`. -/
def dressedMultiplicity (n : ℕ+) : ℕ :=
  ∑ a : Ancilla, if scale a ∣ (n : ℕ) then 1 else 0

theorem dressedMultiplicity_eq (n : ℕ+) :
    dressedMultiplicity n = 1 + (if 16 ∣ (n : ℕ) then 10 else 0) +
      (if 256 ∣ (n : ℕ) then 16 else 0) := by
  by_cases h : 16 ∣ (n : ℕ) <;> by_cases k : 256 ∣ (n : ℕ) <;>
    simp [dressedMultiplicity, Fintype.sum_sum_type, scale, h, k]

private theorem dressed_pos (n : ℕ+) : 0 < dressedMultiplicity n := by
  rw [dressedMultiplicity_eq]
  omega

/-- Identical prepared records in the bare and dressed gases, for every finite label set
and the same chosen amplitude per label, including at each integer sampling time. -/
theorem bare_dressed_prepared_record (amp : α → ℂ) :
    returnSignal label (prepareOne (fun _ : α ↦ Nat.zero_lt_one) amp) =
    returnSignal label (prepareOne (fun a ↦ dressed_pos (label a)) amp) := by
  apply equal_record_of_equal_weights
  simp

/-- At label 16, a unit preparation records weight 1 while the full trace counts 11 states. -/
theorem prepared_and_trace_at_sixteen :
    blockWeight (prepareOne (fun _ : Unit ↦ dressed_pos 16) (fun _ ↦ 1)) () = 1 ∧
    dressedMultiplicity 16 = 11 := by
  norm_num [dressedMultiplicity_eq]

end Unification.CyclicTimeRecord

#print axioms Unification.CyclicTimeRecord.flat_record_is_trace
#print axioms Unification.CyclicTimeRecord.weight_from_samples
#print axioms Unification.CyclicTimeRecord.ancilla_partition
#print axioms Unification.CyclicTimeRecord.orbit_combination_on_block
#print axioms Unification.CyclicTimeRecord.return_kernel_posSemidef
#print axioms Unification.CyclicTimeRecord.bare_dressed_prepared_record
#print axioms Unification.CyclicTimeRecord.prepared_and_trace_at_sixteen
