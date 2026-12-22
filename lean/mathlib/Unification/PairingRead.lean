import Unification.MeasurementAsErasure

/-!
# Reading a pairing direction

N. Craig's Hamiltonian lattice construction of chiral gauge theory ("Hamiltonian Formulation of
Chiral Lattice Gauge Theories", 2026) gaps the mirror fermions with a pairing field whose direction
is kept in superposition. Each direction `x` is entangled with the fermion vacuum
`Ω x = V x Ω₀` that it selects. This module treats one node with `N ≥ 1` directions, a
finite-dimensional fermion space, unitary `V x` and a unit vector `Ω₀`. A read is modelled by the
pinching `pinchDensity Prod.fst`, and the record by the distribution `blockDist Prod.fst`.

1. **The dressed vacuum costs nothing (Section 1).** The projector `dressedProj V` has entries
   `(1/N) V x (V y)ᴴ`, the finite form of the paper's Eq. (5). It fixes
   `Φ = N^(-1/2) ∑ₓ |x⟩ ⊗ Ω x` (`dressedProj_mulVec_pairedVacuum`), so the node energy
   `δ (1 - Tr (P ρ))` vanishes there.
2. **After a read of the direction the energy is fixed (Section 2).** For every state `ρ`, the
   pinched state has node energy exactly `δ (1 - 1/N)` (`nodeEnergy_read`). The energy
   is affine along the line from the paired vacuum to its read state (`nodeEnergy_partialRead`).
3. **The record holds `log₂ N` bits (Section 3).** The directions are equally likely in the paired
   vacuum, so the record has entropy `log₂ N` and resetting it costs at least `k_B T ln N`
   (`reset_heat_ge`).
4. **Averages over directions (Section 4).** Over the `4 n` directions
   `i^s e_a` in `ℂⁿ`, the averages of `X_a` and `X_a X_b` vanish, and the average of `X_a conj X_b`
   is `δ_ab / n`. In the paper's dictionary `X_a` stands for one fermion pair and `X_a conj X_b` for
   two complementary pairs; no fermion field appears in Section 4. The paper has the same values for the uniform measure on the unit sphere of `ℂ⁵`.

The construction is Craig's. Results 2 and 3 are statements about this finite model and are not
claims of that paper.
-/

noncomputable section

namespace Unification.PairingRead

open Matrix Finset
open scoped BigOperators ComplexOrder
open Unification.MeasurementAsErasure

variable {N F : Type*} [Fintype N] [DecidableEq N] [Fintype F] [DecidableEq F]

/-! ## Section 1: the dressed vacuum -/

/-- The projector onto the uniform superposition of directions, dressed by the fermion rotations:
`⟨x| P |y⟩ = (1/N) V x (V y)ᴴ`. -/
def dressedProj (V : N → Matrix F F ℂ) : Matrix (N × F) (N × F) ℂ :=
  Matrix.of fun p q => ((Fintype.card N : ℂ))⁻¹ * (V p.1 * (V q.1)ᴴ) p.2 q.2

/-- The paired vacuum `Φ = N^(-1/2) ∑ₓ |x⟩ ⊗ V x Ω₀`. -/
def pairedVacuum (V : N → Matrix F F ℂ) (Ω₀ : F → ℂ) : N × F → ℂ :=
  fun p => ((Real.sqrt (Fintype.card N))⁻¹ : ℝ) * (V p.1 *ᵥ Ω₀) p.2

omit [DecidableEq N] [DecidableEq F] in
/-- `dressedProj` is Hermitian. -/
theorem dressedProj_isHermitian (V : N → Matrix F F ℂ) : (dressedProj V).IsHermitian := by
  ext p q
  have h := congrFun (congrFun (conjTranspose_mul (V q.1) (V p.1)ᴴ) p.2) q.2
  simp only [conjTranspose_conjTranspose, conjTranspose_apply] at h
  simp [dressedProj, conjTranspose_apply, h]

omit [DecidableEq N] in
/-- `dressedProj` is idempotent when the rotations are unitary. -/
theorem dressedProj_mul_self [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1) :
    dressedProj V * dressedProj V = dressedProj V := by
  have hN : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hx : ∀ x : N, ∑ f : F, dressedProj V p (x, f) * dressedProj V (x, f) q =
      (Fintype.card N : ℂ)⁻¹ * (Fintype.card N : ℂ)⁻¹ * (V p.1 * (V q.1)ᴴ) p.2 q.2 := by
    intro x
    have hm : (V p.1 * (V x)ᴴ) * (V x * (V q.1)ᴴ) = V p.1 * (V q.1)ᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V x)ᴴ, hV x, Matrix.one_mul]
    rw [← hm, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [dressedProj, Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [dressedProj, Matrix.of_apply]
  field_simp

omit [DecidableEq N] in
/-- **The dressed projector fixes the paired vacuum.** -/
theorem dressedProj_mulVec_pairedVacuum [Nonempty N] {V : N → Matrix F F ℂ}
    (hV : ∀ x, (V x)ᴴ * V x = 1) (Ω₀ : F → ℂ) :
    dressedProj V *ᵥ pairedVacuum V Ω₀ = pairedVacuum V Ω₀ := by
  have hN : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext p
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  have hx : ∀ x : N, ∑ f : F, dressedProj V p (x, f) * pairedVacuum V Ω₀ (x, f) =
      (Fintype.card N : ℂ)⁻¹ * pairedVacuum V Ω₀ p := by
    intro x
    have hm : (V p.1 * (V x)ᴴ) *ᵥ (V x *ᵥ Ω₀) = V p.1 *ᵥ Ω₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV x, Matrix.mul_one]
    simp only [pairedVacuum]
    rw [← hm]
    simp only [Matrix.mulVec, dotProduct, dressedProj, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Energy `δ (1 - Tr (P ρ))` of the node Hamiltonian `δ (1 - P)`. -/
def nodeEnergy (V : N → Matrix F F ℂ) (δ : ℝ) (ρ : Matrix (N × F) (N × F) ℂ) : ℝ :=
  δ * (1 - ((dressedProj V * ρ).trace).re)

omit [DecidableEq N] in
/-- Each direction carries weight `1/N` in the paired vacuum. -/
theorem pairedVacuum_fibre [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (x : N) :
    ∑ f : F, star (pairedVacuum V Ω₀ (x, f)) * pairedVacuum V Ω₀ (x, f) =
      (((Fintype.card N : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card N))⁻¹ * (Real.sqrt (Fintype.card N))⁻¹ =
      (Fintype.card N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le]
  have hx : ∑ f : F, star ((V x *ᵥ Ω₀) f) * (V x *ᵥ Ω₀) f = 1 := by
    have : star (V x *ᵥ Ω₀) ⬝ᵥ (V x *ᵥ Ω₀) = 1 := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV x,
        Matrix.vecMul_one, hΩ]
    simpa [dotProduct] using this
  rw [← hs, ← mul_one (((Real.sqrt (Fintype.card N))⁻¹ * (Real.sqrt (Fintype.card N))⁻¹ : ℝ) : ℂ),
    ← hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [pairedVacuum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

omit [DecidableEq N] in
/-- The paired vacuum is normalised when `Ω₀` is. -/
theorem pairedVacuum_normSq [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) :
    star (pairedVacuum V Ω₀) ⬝ᵥ pairedVacuum V Ω₀ = 1 := by
  have hN : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => pairedVacuum_fibre hV hΩ x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hN

/-- The density matrix `|Φ⟩⟨Φ|` of the paired vacuum. -/
def vacuumState [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) : DensityMatrix (N × F) where
  mat := Matrix.vecMulVec (pairedVacuum V Ω₀) (star (pairedVacuum V Ω₀))
  posSemidef := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    exact pairedVacuum_normSq hV hΩ

/-- **The paired vacuum has zero node energy.** -/
theorem nodeEnergy_vacuum [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (δ : ℝ) :
    nodeEnergy V δ (vacuumState hV hΩ).mat = 0 := by
  have h : dressedProj V * (vacuumState hV hΩ).mat = (vacuumState hV hΩ).mat := by
    simp only [vacuumState]
    rw [Matrix.mul_vecMulVec, dressedProj_mulVec_pairedVacuum hV]
  unfold nodeEnergy
  rw [h, (vacuumState hV hΩ).trace_eq_one]
  simp

/-! ## Section 2: the energy after a read -/

/-- For every matrix `ρ`, the pinched state has overlap `Tr ρ / N` with the dressed projector. -/
theorem trace_dressedProj_mul_pinch {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    (ρ : Matrix (N × F) (N × F) ℂ) :
    (dressedProj V * pinch Prod.fst ρ).trace = (Fintype.card N : ℂ)⁻¹ * ρ.trace := by
  have hV' : ∀ x, V x * (V x)ᴴ = 1 := fun x => mul_eq_one_comm.mp (hV x)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pinch_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp [dressedProj, hV']
  · intro q _ hqp
    by_cases hfst : q.1 = p.1
    · have hsnd : p.2 ≠ q.2 := fun h => hqp (Prod.ext hfst h.symm)
      simp [dressedProj, hfst, hV', Matrix.one_apply_ne hsnd]
    · simp [hfst]
  · simp

/-- **Reading the direction fixes the node energy.** For unitary `V x` and every state `ρ`, the state after a read of
the direction has node energy `δ (1 - 1/N)`. -/
theorem nodeEnergy_read {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1) (δ : ℝ)
    (ρ : DensityMatrix (N × F)) :
    nodeEnergy V δ (pinchDensity Prod.fst ρ).mat = δ * (1 - 1 / Fintype.card N) := by
  unfold nodeEnergy
  rw [pinchDensity_mat, trace_dressedProj_mul_pinch hV, ρ.trace_eq_one, mul_one, one_div,
    show ((Fintype.card N : ℂ))⁻¹ = (((Fintype.card N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- With at least two directions and `δ > 0`, a read of the paired vacuum raises its energy. -/
theorem nodeEnergy_vacuum_lt_read [Nonempty N] {V : N → Matrix F F ℂ}
    (hV : ∀ x, (V x)ᴴ * V x = 1) {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hN : 2 ≤ Fintype.card N) :
    nodeEnergy V δ (vacuumState hV hΩ).mat <
      nodeEnergy V δ (pinchDensity Prod.fst (vacuumState hV hΩ)).mat := by
  rw [nodeEnergy_vacuum, nodeEnergy_read hV]
  have h2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
  have : 1 / (Fintype.card N : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact mul_pos hδ (by linarith)

/-- **An incomplete read.** The combination `(1 - η) ρ₀ + η ρ₁` of the paired vacuum `ρ₀` and its read
state `ρ₁` has node energy `η δ (1 - 1/N)`. The identity holds for every real `η`; for `0 ≤ η ≤ 1` the
combination is a state and models a read of strength `η`. -/
theorem nodeEnergy_partialRead [Nonempty N] {V : N → Matrix F F ℂ}
    (hV : ∀ x, (V x)ᴴ * V x = 1) {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (δ η : ℝ) :
    nodeEnergy V δ (((1 - η : ℝ) : ℂ) • (vacuumState hV hΩ).mat +
      ((η : ℝ) : ℂ) • (pinchDensity Prod.fst (vacuumState hV hΩ)).mat) =
      η * (δ * (1 - 1 / Fintype.card N)) := by
  have h0 := nodeEnergy_vacuum hV hΩ δ
  have h1 := nodeEnergy_read hV δ (vacuumState hV hΩ)
  unfold nodeEnergy at h0 h1 ⊢
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← h1]
  linear_combination (1 - η) * h0

/-! ## Section 3: the record -/

/-- Every direction has probability `1/N` in the paired vacuum. -/
theorem blockDist_vacuum [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (x : N) :
    (blockDist (Prod.fst : N × F → N) (vacuumState hV hΩ)).prob x = 1 / Fintype.card N := by
  rw [blockDist_prob, trace_blockProj_mul, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  have h := pairedVacuum_fibre hV hΩ x
  have h' : ∑ f : F, (if ((x, f) : N × F).1 = x then (vacuumState hV hΩ).mat (x, f) (x, f) else 0) =
      (((Fintype.card N : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← h]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [vacuumState, Matrix.vecMulVec_apply, mul_comm]
  rw [h', Complex.ofReal_re, one_div]

/-- The record of the direction holds `log₂ N` bits. -/
theorem recordBits_vacuum [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) :
    shannonEntropyBits (blockDist (Prod.fst : N × F → N) (vacuumState hV hΩ)) =
      Real.logb 2 (Fintype.card N) := by
  have hu : blockDist (Prod.fst : N × F → N) (vacuumState hV hΩ) =
      (Landauer.ProbDist.uniform : Landauer.ProbDist N) := by
    ext x
    rw [blockDist_vacuum hV hΩ x]
    simp [Landauer.ProbDist.uniform]
  rw [hu, shannonEntropyBits_eq_landauer, Landauer.shannonEntropyBits, Landauer.shannonEntropy_uniform, Real.logb]

/-- **Landauer cost of the record.** Resetting a register that holds the direction of the paired
vacuum costs at least `k_B T ln N`. The second law is a field of `Landauer.ThermodynamicProcess`. -/
theorem reset_heat_ge [Nonempty N] {V : N → Matrix F F ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (bath : Landauer.ThermalBath) (blank : N)
    (reset : Landauer.ThermodynamicProcess (Ω := N) bath)
    (hI : reset.initial = blockDist (Prod.fst : N × F → N) (vacuumState hV hΩ))
    (hF : reset.final = Landauer.ProbDist.pointMass blank) :
    bath.kT * Real.log (Fintype.card N) ≤ reset.heat := by
  have h2 := Landauer.heat_ge_of_second_law reset
  rw [hI, hF, Landauer.shannonEntropy_pointMass, sub_zero, ← landauer_mul_shannonEntropyBits,
    recordBits_vacuum hV hΩ, mul_assoc, Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    at h2
  exact h2

/-! ## Section 4: one pair and two pairs -/

/-- The direction `i^s e_a` in `ℂⁿ`. -/
def direction (n : ℕ) (q : Fin n × Fin 4) (a : Fin n) : ℂ :=
  if q.1 = a then Complex.I ^ (q.2 : ℕ) else 0

/-- Uniform average over the `4 n` directions. -/
def avg (n : ℕ) (f : Fin n × Fin 4 → ℂ) : ℂ := (4 * n : ℂ)⁻¹ * ∑ q, f q

private lemma sum_I_pow : ∑ s : Fin 4, Complex.I ^ (s : ℕ) = 0 := by
  simp [Fin.sum_univ_four, pow_succ]

/-- **The average of `X_a` is zero.** -/
theorem avg_direction (n : ℕ) (a : Fin n) : avg n (fun q => direction n q a) = 0 := by
  simp only [avg, direction]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel, sum_I_pow]

/-- The average of `X_a X_b` is zero. -/
theorem avg_direction_mul (n : ℕ) (a b : Fin n) :
    avg n (fun q => direction n q a * direction n q b) = 0 := by
  have h2 : ∑ s : Fin 4, Complex.I ^ (s : ℕ) * Complex.I ^ (s : ℕ) = 0 := by
    simp [Fin.sum_univ_four, pow_succ]
  simp only [avg]
  rw [Fintype.sum_prod_type, Finset.sum_eq_zero, mul_zero]
  intro x _
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp [direction, ha, hb, h2]

/-- **The average of `X_a conj X_b` is `δ_ab / n`.** It is nonzero exactly when `a = b`. -/
theorem avg_direction_conj (n : ℕ) (a b : Fin n) :
    avg n (fun q => direction n q a * star (direction n q b)) = if a = b then (n : ℂ)⁻¹ else 0 := by
  have hs : ∀ s : Fin 4, Complex.I ^ (s : ℕ) * star (Complex.I ^ (s : ℕ)) = 1 := by
    intro s
    rw [star_pow, ← mul_pow]; simp
  simp only [avg]
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos a).ne'
      simp only [direction, ite_true, hs]
      simp
    · intro x _ hx
      simp [direction, hx]
    · simp
  · rw [ite_eq_right hab, Finset.sum_eq_zero, mul_zero]
    intro x _
    by_cases ha : x = a
    · have hb : x ≠ b := fun h => hab (ha.symm.trans h)
      simp [direction, hb]
    · simp [direction, ha]

end Unification.PairingRead

#print axioms Unification.PairingRead.dressedProj_isHermitian
#print axioms Unification.PairingRead.dressedProj_mul_self
#print axioms Unification.PairingRead.dressedProj_mulVec_pairedVacuum
#print axioms Unification.PairingRead.pairedVacuum_fibre
#print axioms Unification.PairingRead.pairedVacuum_normSq
#print axioms Unification.PairingRead.nodeEnergy_vacuum
#print axioms Unification.PairingRead.trace_dressedProj_mul_pinch
#print axioms Unification.PairingRead.nodeEnergy_read
#print axioms Unification.PairingRead.nodeEnergy_vacuum_lt_read
#print axioms Unification.PairingRead.nodeEnergy_partialRead
#print axioms Unification.PairingRead.blockDist_vacuum
#print axioms Unification.PairingRead.recordBits_vacuum
#print axioms Unification.PairingRead.reset_heat_ge
#print axioms Unification.PairingRead.avg_direction
#print axioms Unification.PairingRead.avg_direction_mul
#print axioms Unification.PairingRead.avg_direction_conj
