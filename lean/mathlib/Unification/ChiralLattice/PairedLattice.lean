import Unification.PairingRead

/-!
# The paired vacuum on a lattice of rotors

N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026), Eqs. (3)–(5) and p. 3.
`Unification.PairingRead` treats one node. Here there is a finite set `J` of sites, a finite set
`N j` of pairing directions at each site (the finite stand-in for the rotor on `S⁹`) and a
configuration space `∀ j, N j`. Fermions live in a finite space `F`; `V X` is the fermion rotation
for configuration `X`. The joint space is `(∀ j, N j) × F`.

1. **Site projectors (`siteProj`, `siteProj_mul_avgOver`, `dress_avgOver_univ`).** `P j` averages
   the direction at site `j` and leaves the others alone. For `j ∉ s`,
   `P j · avgOver s = avgOver (insert j s)`: multiplying on site projectors one at a time, at new
   sites, builds the average over those sites. The dressed average over all sites is
   `PairingRead.dressedProj` on the configuration space. So the one-node module is the case where
   all sites are averaged at once, and this module splits it site by site.
2. **Eq. (5) (`conj_rotor`, `conj_siteProj`).** Conjugating any rotor operator `A ⊗ 1` by the
   block-diagonal `V` gives entries `A X Y · (V X (V Y)ᴴ)`; for `A = P j` this is Eq. (5), with
   `P j X' X = |N j|⁻¹` for configurations agreeing away from `j` (the counting measure on the finite
   direction set in place of the normalised measure on `S⁹`).
3. **The paired vacuum (`dress_siteProj_vacuum`, `ideal_vacuum`).** `PairingRead.pairedVacuum` on the
   configuration space is fixed by every dressed site projector. If `D₀ Ω₀ = E₀ Ω₀`, it is an
   eigenvector of `D_ideal = V [D₀ + δ ∑ⱼ (1 - Pⱼ)] V†` (Eq. (4)) with eigenvalue `E₀`. That it is
   the ground state, with gap `min(δ, gap D₀)`, is not proved here.
4. **Excitation energies (`ideal_charpoly`).** For unitary `V X`, `D_ideal` has the characteristic
   polynomial of `D₀ ⊗ 1 + δ ∑ⱼ (1 - Pⱼ) ⊗ 1`: no excitation energy changes.
5. **Reading sites (`read_energy`).** Read the directions at a set `S` of sites: pinch by any block
   label that identifies two basis states exactly when their configurations agree on `S`. For unitary
   `V X`, `D₀ Ω₀ = E₀ Ω₀` and normalised `Ω₀`, the energy of the read paired vacuum is
   `E₀ + δ ∑_{j ∈ S} (1 - 1/|N j|)`, whatever `D₀` is. Each site's read costs its own term.
6. **The full read (`recordBits_all`).** Reading every site records `∑ⱼ log₂ |N j|` bits (from
   `PairingRead.recordBits_vacuum`).
7. **The gap survives averaging (`average_gap`).** If every member of a family of operators has
   energy at least `E₀ + Δ (‖ψ‖² - |⟪Ω, ψ⟫|²)` on every `ψ`, so has every convex combination
   (p. 3, "hence for their average").

`V` is any family of unitaries: the Berry-phase choice of S2D and the locality of S2D–S2F are not
used.
-/

noncomputable section

namespace Unification.ChiralLattice.PairedLattice

open Matrix Finset
open scoped BigOperators ComplexOrder
open Unification.MeasurementAsErasure Unification.PairingRead

variable {J : Type*} [Fintype J] [DecidableEq J] {N : J → Type*} [∀ j, Fintype (N j)]
  [∀ j, DecidableEq (N j)] {F : Type*} [Fintype F] [DecidableEq F]

/-! ## Section 1: site projectors -/

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)] [DecidableEq F]
  [Fintype F] in
theorem sum_ite_eq_and {α : Type*} [Fintype α] [DecidableEq α] (a : α) (P : Prop) [Decidable P]
    (c : ℂ) : ∑ x : α, (if x = a ∧ P then c else 0) = if P then c else 0 := by
  by_cases hP : P <;> simp [hP]

/-- The projector that averages the direction at site `j`: entry `1/|N j|` when the configurations
agree away from `j`. -/
def siteProj (j : J) : Matrix (∀ j, N j) (∀ j, N j) ℂ :=
  Matrix.of fun X Y => if ∀ k, k ≠ j → X k = Y k then ((Fintype.card (N j) : ℂ))⁻¹ else 0

omit [DecidableEq F] [Fintype F] in
/-- A sum over the configurations that agree with `X` away from `j` is a sum over the directions
at `j`. -/
theorem sum_agree (j : J) (X : ∀ j, N j) (g : (∀ j, N j) → ℂ) :
    ∑ Y, (if ∀ k, k ≠ j → X k = Y k then g Y else 0) = ∑ y : N j, g (Function.update X j y) := by
  have h : ∀ Y : ∀ j, N j, (if ∀ k, k ≠ j → X k = Y k then g Y else 0) =
      ∑ y : N j, if Function.update X j y = Y then g Y else 0 := by
    intro Y
    simp_rw [Function.update_eq_iff]
    by_cases hC : ∀ k, k ≠ j → X k = Y k
    · rw [if_pos hC, sum_ite_eq_and, if_pos (fun k hk => hC k hk)]
    · simp [hC]
  rw [Finset.sum_congr rfl fun Y _ => h Y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]; simp

omit [DecidableEq F] [Fintype F] in
/-- `P j` averages over the directions at `j`. -/
theorem siteProj_mulVec (j : J) (φ : (∀ j, N j) → ℂ) (X : ∀ j, N j) :
    (siteProj j *ᵥ φ) X = (Fintype.card (N j) : ℂ)⁻¹ * ∑ y : N j, φ (Function.update X j y) := by
  simp only [Matrix.mulVec, dotProduct, siteProj, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree j X (fun Y => (Fintype.card (N j) : ℂ)⁻¹ * φ Y), Finset.mul_sum]

omit [DecidableEq F] [Fintype F] in
/-- Each row of `P j` sums to one. -/
theorem siteProj_row [∀ j, Nonempty (N j)] (j : J) (X : ∀ j, N j) :
    ∑ Y, siteProj j X Y = 1 := by
  have h := siteProj_mulVec j (fun _ => 1) X
  simp only [Matrix.mulVec, dotProduct, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  rw [h]
  have : (Fintype.card (N j) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Averaging over the sites in `s`: entry `∏_{k ∈ s} 1/|N k|` when the configurations agree away
from `s`. -/
def avgOver (s : Finset J) : Matrix (∀ j, N j) (∀ j, N j) ℂ :=
  Matrix.of fun X Y =>
    if ∀ k, k ∉ s → X k = Y k then (∏ k ∈ s, (Fintype.card (N k) : ℂ))⁻¹ else 0

omit [DecidableEq F] [Fintype F] in
/-- One site projector is the average over that site. -/
theorem siteProj_eq_avgOver (j : J) : siteProj (N := N) j = avgOver {j} := by
  ext X Y
  simp [siteProj, avgOver]

omit [DecidableEq F] [Fintype F] in
/-- **Site projectors compose site by site.** For `j ∉ s`, `P j · avgOver s = avgOver (insert j s)`. -/
theorem siteProj_mul_avgOver (j : J) (s : Finset J) (hj : j ∉ s) :
    siteProj (N := N) j * avgOver s = avgOver (insert j s) := by
  ext X Y
  rw [Matrix.mul_apply]
  simp only [siteProj, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree j X (fun Z => (Fintype.card (N j) : ℂ)⁻¹ * avgOver s Z Y)]
  simp only [avgOver, Matrix.of_apply]
  have hcond : ∀ y : N j, (∀ k, k ∉ s → Function.update X j y k = Y k) ↔
      (y = Y j ∧ ∀ k, k ∉ insert j s → X k = Y k) := by
    intro y
    constructor
    · intro h
      refine ⟨by simpa using h j hj, fun k hk => ?_⟩
      have hkj : k ≠ j := fun e => hk (e ▸ Finset.mem_insert_self _ _)
      have := h k (fun hks => hk (Finset.mem_insert_of_mem hks))
      rwa [Function.update_of_ne hkj] at this
    · rintro ⟨rfl, h⟩ k hk
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]
        exact h k (by simp [hkj, hk])
  have hsum : ∀ y : N j, (Fintype.card (N j) : ℂ)⁻¹ *
      (if ∀ k, k ∉ s → Function.update X j y k = Y k then (∏ k ∈ s, (Fintype.card (N k) : ℂ))⁻¹
        else 0) =
      if (y = Y j ∧ ∀ k, k ∉ insert j s → X k = Y k) then
        (Fintype.card (N j) : ℂ)⁻¹ * (∏ k ∈ s, (Fintype.card (N k) : ℂ))⁻¹ else 0 := by
    intro y
    by_cases h : y = Y j ∧ ∀ k, k ∉ insert j s → X k = Y k
    · rw [if_pos ((hcond y).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((hcond y).mp h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => hsum y, sum_ite_eq_and, Finset.prod_insert hj, mul_inv]

omit [DecidableEq F] [Fintype F] in
/-- The average over every site has every entry `1/|∀ j, N j|`. -/
theorem avgOver_univ_apply (X Y : ∀ j, N j) :
    avgOver (N := N) Finset.univ X Y = ((Fintype.card (∀ j, N j) : ℂ))⁻¹ := by
  simp [avgOver, Fintype.card_pi]

/-! ## Section 2: conjugation by the fermion rotation, Eq. (5) -/

/-- The block-diagonal rotation `V = ∑_X |X⟩⟨X| ⊗ V X`. -/
def blockV (V : (∀ j, N j) → Matrix F F ℂ) : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.1 p.2 q.2 else 0

/-- A rotor operator `A ⊗ 1`. -/
def liftRotor (A : Matrix (∀ j, N j) (∀ j, N j) ℂ) : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * (1 : Matrix F F ℂ) p.2 q.2

/-- A fermion operator `1 ⊗ D₀`. -/
def liftFermion (D₀ : Matrix F F ℂ) : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then D₀ p.2 q.2 else 0

/-- The dressed rotor operator: entries `A X Y · (V X (V Y)ᴴ)`. -/
def dress (V : (∀ j, N j) → Matrix F F ℂ) (A : Matrix (∀ j, N j) (∀ j, N j) ℂ) :
    Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * (V p.1 * (V q.1)ᴴ) p.2 q.2

theorem blockV_mul_liftRotor (V : (∀ j, N j) → Matrix F F ℂ) (A : Matrix (∀ j, N j) (∀ j, N j) ℂ)
    (p q : (∀ j, N j) × F) :
    (blockV V * liftRotor (F := F) A) p q = V p.1 p.2 q.2 * A p.1 q.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single q.2]
    · simp [blockV, liftRotor]
    · intro f _ hf; simp [blockV, liftRotor, Matrix.one_apply_ne hf]
    · simp
  · intro X _ hX
    refine Finset.sum_eq_zero fun f _ => ?_
    simp [blockV, Ne.symm hX]
  · simp

/-- **Conjugating a rotor operator by `V`.** `V (A ⊗ 1) V† = dress V A`. -/
theorem conj_rotor (V : (∀ j, N j) → Matrix F F ℂ) (A : Matrix (∀ j, N j) (∀ j, N j) ℂ) :
    blockV V * liftRotor (F := F) A * (blockV V)ᴴ = dress V A := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [blockV_mul_liftRotor]
    simp only [Matrix.conjTranspose_apply, blockV, Matrix.of_apply, ite_true, dress,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  · intro X _ hX
    refine Finset.sum_eq_zero fun g _ => ?_
    simp [Matrix.conjTranspose_apply, blockV, Ne.symm hX]
  · simp

/-- **Eq. (5).** `⟨X'| V P_j V† |X⟩ = P_j(X', X) · V(X') V(X)†`. -/
theorem conj_siteProj (V : (∀ j, N j) → Matrix F F ℂ) (j : J) :
    blockV V * liftRotor (F := F) (siteProj j) * (blockV V)ᴴ = dress V (siteProj j) :=
  conj_rotor V (siteProj j)

/-- **The all-site average is the one-node projector.** Dressing the average over every site gives
`PairingRead.dressedProj` on the configuration space. -/
theorem dress_avgOver_univ (V : (∀ j, N j) → Matrix F F ℂ) :
    dress V (avgOver Finset.univ) = dressedProj V := by
  ext p q
  simp [dress, dressedProj, avgOver_univ_apply]

/-! ## Section 3: the paired vacuum and the ideal Hamiltonian -/

variable [∀ j, Nonempty (N j)]

/-- **The paired vacuum is fixed by every dressed site projector.** -/
theorem dress_siteProj_vacuum {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    (Ω₀ : F → ℂ) (j : J) :
    dress V (siteProj j) *ᵥ pairedVacuum V Ω₀ = pairedVacuum V Ω₀ := by
  ext p
  set c : ℂ := (((Real.sqrt (Fintype.card (∀ j, N j)))⁻¹ : ℝ) : ℂ)
  have hY : ∀ Y : ∀ j, N j,
      ∑ g : F, (V p.1 * (V Y)ᴴ) p.2 g * (V Y *ᵥ Ω₀) g = (V p.1 *ᵥ Ω₀) p.2 := by
    intro Y
    have : (V p.1 * (V Y)ᴴ) *ᵥ (V Y *ᵥ Ω₀) = V p.1 *ᵥ Ω₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV Y, Matrix.mul_one]
    simpa [Matrix.mulVec, dotProduct] using congrFun this p.2
  have hrow : ∀ Y : ∀ j, N j, ∑ g : F, dress V (siteProj j) p (Y, g) * pairedVacuum V Ω₀ (Y, g) =
      siteProj j p.1 Y * (c * (V p.1 *ᵥ Ω₀) p.2) := by
    intro Y
    rw [← hY Y, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [dress, pairedVacuum, Matrix.of_apply, c]
    ring
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun Y _ => hrow Y, ← Finset.sum_mul,
    siteProj_row, one_mul]
  rfl

/-- The rotor Hamiltonian `δ ∑ⱼ (1 - Pⱼ)`. -/
def rotorH (δ : ℝ) : Matrix (∀ j, N j) (∀ j, N j) ℂ := (δ : ℂ) • ∑ j, (1 - siteProj j)

/-- The ideal Hamiltonian of Eq. (4), `V [D₀ + δ ∑ⱼ (1 - Pⱼ)] V†`. -/
def idealH (V : (∀ j, N j) → Matrix F F ℂ) (D₀ : Matrix F F ℂ) (δ : ℝ) :
    Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ :=
  blockV V * (liftFermion D₀ + liftRotor (rotorH δ)) * (blockV V)ᴴ

omit [∀ j, Nonempty (N j)] in
theorem blockV_unitary {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1) :
    (blockV V)ᴴ * blockV V = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · by_cases h1 : p.1 = q.1
    · have := congrFun (congrFun (hV p.1) p.2) q.2
      rw [Matrix.mul_apply] at this
      by_cases h2 : p.2 = q.2
      · have hpq : p = q := Prod.ext h1 h2
        subst hpq
        simpa [blockV, Matrix.conjTranspose_apply] using this
      · have hpq : p ≠ q := fun e => h2 (congrArg Prod.snd e)
        rw [Matrix.one_apply_ne h2] at this
        rw [Matrix.one_apply_ne hpq]
        simpa [blockV, Matrix.conjTranspose_apply, h1] using this
    · have hpq : p ≠ q := fun e => h1 (congrArg Prod.fst e)
      rw [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun f _ => ?_
      simp [blockV, Matrix.conjTranspose_apply, h1]
  · intro X _ hX
    refine Finset.sum_eq_zero fun f _ => ?_
    simp [blockV, Matrix.conjTranspose_apply, hX]
  · simp

omit [∀ j, Nonempty (N j)] in
/-- **Eq. (4) keeps every excitation energy.** -/
theorem ideal_charpoly {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    (D₀ : Matrix F F ℂ) (δ : ℝ) :
    (idealH V D₀ δ).charpoly = (liftFermion D₀ + liftRotor (N := N) (rotorH δ)).charpoly := by
  have h1 := blockV_unitary hV
  have h2 : blockV V * (blockV V)ᴴ = 1 := mul_eq_one_comm.mp h1
  let U : (Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ)ˣ := ⟨blockV V, (blockV V)ᴴ, h2, h1⟩
  have := Matrix.charpoly_units_conj U (liftFermion D₀ + liftRotor (rotorH δ))
  have hinv : U.val⁻¹ = (blockV V)ᴴ := Matrix.inv_eq_left_inv h1
  rw [hinv] at this
  exact this

/-- The product vector `c · Ω₀`, constant over configurations. -/
def flatVacuum (Ω₀ : F → ℂ) : (∀ j, N j) × F → ℂ :=
  fun p => (((Real.sqrt (Fintype.card (∀ j, N j)))⁻¹ : ℝ) : ℂ) * Ω₀ p.2

theorem blockV_flat (V : (∀ j, N j) → Matrix F F ℂ) (Ω₀ : F → ℂ) :
    blockV V *ᵥ flatVacuum Ω₀ = pairedVacuum V Ω₀ := by
  ext p
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp only [blockV, flatVacuum, pairedVacuum, Matrix.of_apply, ite_true, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  · intro X _ hX
    refine Finset.sum_eq_zero fun g _ => ?_
    simp [blockV, Ne.symm hX]
  · simp

/-- **The paired vacuum is an eigenvector of `D_ideal` with `D₀`'s eigenvalue.** -/
theorem ideal_vacuum {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {D₀ : Matrix F F ℂ} {Ω₀ : F → ℂ} {E₀ : ℂ} (hD : D₀ *ᵥ Ω₀ = E₀ • Ω₀) (δ : ℝ) :
    idealH V D₀ δ *ᵥ pairedVacuum V Ω₀ = E₀ • pairedVacuum V Ω₀ := by
  have hback : (blockV V)ᴴ *ᵥ pairedVacuum V Ω₀ = flatVacuum Ω₀ := by
    rw [← blockV_flat V Ω₀, Matrix.mulVec_mulVec, blockV_unitary hV, Matrix.one_mulVec]
  have hF : liftFermion D₀ *ᵥ flatVacuum (N := N) Ω₀ = E₀ • flatVacuum Ω₀ := by
    ext p
    have := congrFun hD p.2
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p.1]
    · simp only [liftFermion, flatVacuum, Matrix.of_apply, ite_true]
      rw [show ∑ g, D₀ p.2 g * ((((Real.sqrt (Fintype.card (∀ j, N j)))⁻¹ : ℝ) : ℂ) * Ω₀ g) =
        (((Real.sqrt (Fintype.card (∀ j, N j)))⁻¹ : ℝ) : ℂ) * ∑ g, D₀ p.2 g * Ω₀ g by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring, this]
      ring
    · intro X _ hX
      refine Finset.sum_eq_zero fun g _ => ?_
      simp [liftFermion, Ne.symm hX]
    · simp
  have hR : liftRotor (rotorH δ) *ᵥ flatVacuum (N := N) Ω₀ = 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
    have hinner : ∀ Y : ∀ j, N j, ∑ g, liftRotor (rotorH δ) p (Y, g) * flatVacuum Ω₀ (Y, g) =
        rotorH δ p.1 Y * flatVacuum Ω₀ p := by
      intro Y
      rw [Finset.sum_eq_single p.2]
      · simp [liftRotor, flatVacuum]
      · intro g _ hg; simp [liftRotor, Matrix.one_apply_ne (Ne.symm hg)]
      · simp
    rw [Finset.sum_congr rfl fun Y _ => hinner Y, ← Finset.sum_mul]
    have hrow0 : ∑ Y, rotorH (N := N) δ p.1 Y = 0 := by
      simp only [rotorH, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_sub_distrib, siteProj_row, Matrix.one_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_self, Finset.sum_const_zero, mul_zero]
    rw [hrow0, zero_mul]
  unfold idealH
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hback, Matrix.add_mulVec, hF, hR, add_zero,
    Matrix.mulVec_smul, blockV_flat]

/-! ## Section 4: reading sites -/

omit [∀ j, Nonempty (N j)] in
/-- Pinching does not change `Tr (A ρ)` when `A` has no entries between blocks. -/
theorem trace_mul_pinch_of_block {β : Type*} [Fintype β] [DecidableEq β]
    (blk : (∀ j, N j) × F → β) (A ρ : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ)
    (hA : ∀ p q, blk p ≠ blk q → A p q = 0) : (A * pinch blk ρ).trace = (A * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pinch_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : blk q = blk p
  · simp [h]
  · simp [h, hA p q (Ne.symm h)]

omit [∀ j, Nonempty (N j)] in
/-- A read site: `Tr (dress V (P j) · pinch ρ) = Tr ρ / |N j|` when the block label determines the
direction at `j`. -/
theorem trace_dress_pinch {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {β : Type*} [Fintype β] [DecidableEq β] (blk : (∀ j, N j) × F → β) (j : J)
    (hblk : ∀ p q, blk p = blk q → p.1 j = q.1 j)
    (ρ : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ) :
    (dress V (siteProj j) * pinch blk ρ).trace = (Fintype.card (N j) : ℂ)⁻¹ * ρ.trace := by
  have hV' : ∀ X, V X * (V X)ᴴ = 1 := fun X => mul_eq_one_comm.mp (hV X)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pinch_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp [dress, siteProj, hV']
  · intro q _ hqp
    by_cases hb : blk q = blk p
    · have hj : p.1 j = q.1 j := (hblk q p hb).symm
      rw [if_pos hb]
      by_cases hagree : ∀ k, k ≠ j → p.1 k = q.1 k
      · have h1 : p.1 = q.1 := funext fun k => by
          by_cases hk : k = j
          · subst hk; exact hj
          · exact hagree k hk
        have h2 : p.2 ≠ q.2 := fun e => hqp (Prod.ext h1.symm e.symm)
        simp [dress, h1, hV', Matrix.one_apply_ne h2]
      · simp [dress, siteProj, hagree]
    · simp [hb]
  · simp

omit [∀ j, Nonempty (N j)] in
/-- A site that is not read: if the block label is fixed by the directions at the read sites `S` and
`j ∉ S`, then `dress V (P j)` has no entries between blocks. -/
theorem dress_block_unread {V : (∀ j, N j) → Matrix F F ℂ} {β : Type*}
    (blk : (∀ j, N j) × F → β) (S : Finset J)
    (hblk : ∀ p q, blk p = blk q ↔ ∀ k ∈ S, p.1 k = q.1 k) (j : J) (hj : j ∉ S) :
    ∀ p q, blk p ≠ blk q → dress V (siteProj j) p q = 0 := by
  intro p q hpq
  have : ¬ ∀ k, k ≠ j → p.1 k = q.1 k := by
    intro h
    exact hpq ((hblk p q).mpr fun k hk => h k fun e => hj (e ▸ hk))
  simp [dress, siteProj, this]

/-- The expectation `Re Tr (D_ideal ρ)`. -/
def idealEnergy (V : (∀ j, N j) → Matrix F F ℂ) (D₀ : Matrix F F ℂ) (δ : ℝ)
    (ρ : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ) : ℝ :=
  ((idealH V D₀ δ * ρ).trace).re

omit [∀ j, Nonempty (N j)] in
/-- `D_ideal` split into the dressed fermion term and the dressed site projectors. -/
theorem idealH_split {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    (D₀ : Matrix F F ℂ) (δ : ℝ) :
    idealH V D₀ δ = blockV V * liftFermion D₀ * (blockV V)ᴴ +
      (δ : ℂ) • ∑ j, (1 - dress V (siteProj j)) := by
  have h2 : blockV V * (blockV V)ᴴ = 1 := mul_eq_one_comm.mp (blockV_unitary hV)
  have hlin : ∀ A B : Matrix (∀ j, N j) (∀ j, N j) ℂ,
      liftRotor (F := F) (A + B) = liftRotor A + liftRotor B := by
    intro A B; ext p q; simp [liftRotor, add_mul]
  have hsmul : ∀ (c : ℂ) (A : Matrix (∀ j, N j) (∀ j, N j) ℂ),
      liftRotor (F := F) (c • A) = c • liftRotor A := by
    intro c A; ext p q; simp [liftRotor, mul_assoc]
  have hsum : ∀ (s : Finset J) (A : J → Matrix (∀ j, N j) (∀ j, N j) ℂ),
      liftRotor (F := F) (∑ j ∈ s, A j) = ∑ j ∈ s, liftRotor (A j) := by
    intro s A
    induction s using Finset.induction_on with
    | empty => ext p q; simp [liftRotor]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
  have hone : liftRotor (F := F) (1 : Matrix (∀ j, N j) (∀ j, N j) ℂ) = 1 := by
    ext p q
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2 = q.2
      · have : p = q := Prod.ext h1 h2
        subst this; simp [liftRotor]
      · have : p ≠ q := fun e => h2 (congrArg Prod.snd e)
        simp [liftRotor, Matrix.one_apply_ne h2, Matrix.one_apply_ne this]
    · have : p ≠ q := fun e => h1 (congrArg Prod.fst e)
      simp [liftRotor, Matrix.one_apply_ne h1, Matrix.one_apply_ne this]
  have hsub : ∀ A : Matrix (∀ j, N j) (∀ j, N j) ℂ,
      liftRotor (F := F) (1 - A) = 1 - liftRotor A := by
    intro A; rw [← hone]; ext p q; simp [liftRotor, sub_mul]
  have hj : ∀ j, blockV V * liftRotor (F := F) (1 - siteProj j) * (blockV V)ᴴ =
      1 - dress V (siteProj j) := by
    intro j
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2, conj_rotor]
  unfold idealH rotorH
  rw [Matrix.mul_add, Matrix.add_mul, hsmul, hsum, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun j _ => hj j]

set_option maxHeartbeats 800000 in
/-- **Reading sites of the paired vacuum.** For unitary `V X`, `D₀ Ω₀ = E₀ Ω₀` with `E₀` real and
`Ω₀` normalised, and any block label that identifies two basis states exactly when their
configurations agree on `S`, the read paired vacuum has energy `E₀ + δ ∑_{j ∈ S} (1 - 1/|N j|)`. -/
theorem read_energy {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {D₀ : Matrix F F ℂ} {Ω₀ : F → ℂ} {E₀ : ℝ} (hD : D₀ *ᵥ Ω₀ = (E₀ : ℂ) • Ω₀)
    (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) (δ : ℝ) {β : Type*} [Fintype β] [DecidableEq β]
    (blk : (∀ j, N j) × F → β) (S : Finset J)
    (hblk : ∀ p q, blk p = blk q ↔ ∀ k ∈ S, p.1 k = q.1 k) :
    idealEnergy V D₀ δ (pinch blk (vacuumState hV hΩ).mat) =
      E₀ + δ * ∑ j ∈ S, (1 - 1 / (Fintype.card (N j) : ℝ)) := by
  set ρ := (vacuumState hV hΩ).mat with hρ
  have htr : ρ.trace = 1 := (vacuumState hV hΩ).trace_eq_one
  -- expectation in the paired vacuum of an operator with the vacuum as eigenvector
  have heig : ∀ (A : Matrix ((∀ j, N j) × F) ((∀ j, N j) × F) ℂ) (e : ℂ),
      A *ᵥ pairedVacuum V Ω₀ = e • pairedVacuum V Ω₀ → (A * ρ).trace = e := by
    intro A e hA
    rw [hρ]
    simp only [vacuumState]
    rw [Matrix.mul_vecMulVec, hA, Matrix.smul_vecMulVec, Matrix.trace_smul, Matrix.trace_vecMulVec,
      dotProduct_comm, pairedVacuum_normSq hV hΩ, smul_eq_mul, mul_one]
  -- the fermion term
  have hFv : (blockV V * liftFermion (N := N) D₀ * (blockV V)ᴴ) *ᵥ pairedVacuum V Ω₀ =
      (E₀ : ℂ) • pairedVacuum V Ω₀ := by
    have := ideal_vacuum hV hD 0
    rw [idealH_split hV, Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this
  have hFblock : ∀ p q, blk p ≠ blk q →
      (blockV V * liftFermion (N := N) D₀ * (blockV V)ᴴ) p q = 0 := by
    intro p q hpq
    have hne : p.1 ≠ q.1 := fun e => hpq ((hblk p q).mpr fun k _ => congrFun e k)
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [blockV, liftFermion, Matrix.of_apply, Matrix.conjTranspose_apply]
    by_cases h1 : p.1 = s.1
    · by_cases h2 : s.1 = r.1
      · have : ¬ q.1 = r.1 := fun e => hne (h1.trans (h2.trans e.symm))
        simp [this]
      · simp [h2]
    · simp [h1]
  have hdressv : ∀ j, dress V (siteProj j) *ᵥ pairedVacuum V Ω₀ = (1 : ℂ) • pairedVacuum V Ω₀ := by
    intro j; rw [one_smul]; exact dress_siteProj_vacuum hV Ω₀ j
  unfold idealEnergy
  rw [idealH_split hV, Matrix.add_mul, Matrix.trace_add, trace_mul_pinch_of_block blk _ _ hFblock,
    heig _ _ hFv, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  have hterm : ∀ j, ((1 - dress V (siteProj j)) * pinch blk ρ).trace =
      if j ∈ S then 1 - (Fintype.card (N j) : ℂ)⁻¹ else 0 := by
    intro j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, pinch_trace, htr]
    split_ifs with hj
    · rw [trace_dress_pinch hV blk j (fun p q h => ((hblk p q).mp h) j hj), htr, mul_one]
    · rw [trace_mul_pinch_of_block blk _ _ (dress_block_unread blk S hblk j hj),
        heig _ _ (hdressv j), sub_self]
  have hfinal : ((E₀ : ℂ) + (δ : ℂ) * ∑ j ∈ S, (1 - (Fintype.card (N j) : ℂ)⁻¹)) =
      (((E₀ + δ * ∑ j ∈ S, (1 - 1 / (Fintype.card (N j) : ℝ))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_mem, Finset.univ_inter, smul_eq_mul,
    hfinal, Complex.ofReal_re]

/-- **Reading every site records `∑ⱼ log₂ |N j|` bits.** -/
theorem recordBits_all {V : (∀ j, N j) → Matrix F F ℂ} (hV : ∀ X, (V X)ᴴ * V X = 1)
    {Ω₀ : F → ℂ} (hΩ : star Ω₀ ⬝ᵥ Ω₀ = 1) :
    shannonEntropyBits (blockDist (Prod.fst : (∀ j, N j) × F → ∀ j, N j) (vacuumState hV hΩ)) =
      ∑ j, Real.logb 2 (Fintype.card (N j)) := by
  rw [recordBits_vacuum hV hΩ, Fintype.card_pi, Nat.cast_prod, Real.logb_prod]
  intro j _
  exact_mod_cast Fintype.card_ne_zero

/-! ## Section 5: the gap survives averaging -/

omit [∀ j, Nonempty (N j)] [DecidableEq F] in
/-- **The gap survives averaging.** If every `H i` satisfies
`Re ⟪ψ, H i ψ⟫ ≥ E₀ ‖ψ‖² + Δ (‖ψ‖² - |⟪Ω, ψ⟫|²)` for every `ψ`, so does `∑ᵢ wᵢ H i` for weights
`wᵢ ≥ 0` summing to one. -/
theorem average_gap {ι : Type*} (s : Finset ι) (H : ι → Matrix F F ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (Ω : F → ℂ) (E₀ Δ : ℝ)
    (hgap : ∀ i ∈ s, ∀ ψ : F → ℂ, E₀ * (star ψ ⬝ᵥ ψ).re + Δ * ((star ψ ⬝ᵥ ψ).re -
      Complex.normSq (star Ω ⬝ᵥ ψ)) ≤ (star ψ ⬝ᵥ (H i *ᵥ ψ)).re) (ψ : F → ℂ) :
    E₀ * (star ψ ⬝ᵥ ψ).re + Δ * ((star ψ ⬝ᵥ ψ).re - Complex.normSq (star Ω ⬝ᵥ ψ)) ≤
      (star ψ ⬝ᵥ ((∑ i ∈ s, ((w i : ℝ) : ℂ) • H i) *ᵥ ψ)).re := by
  have hlin : (star ψ ⬝ᵥ ((∑ i ∈ s, ((w i : ℝ) : ℂ) • H i) *ᵥ ψ)).re =
      ∑ i ∈ s, w i * (star ψ ⬝ᵥ (H i *ᵥ ψ)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hlin]
  calc E₀ * (star ψ ⬝ᵥ ψ).re + Δ * ((star ψ ⬝ᵥ ψ).re - Complex.normSq (star Ω ⬝ᵥ ψ))
      = ∑ i ∈ s, w i * (E₀ * (star ψ ⬝ᵥ ψ).re +
          Δ * ((star ψ ⬝ᵥ ψ).re - Complex.normSq (star Ω ⬝ᵥ ψ))) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i ∈ s, w i * (star ψ ⬝ᵥ (H i *ᵥ ψ)).re :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hgap i hi ψ) (hw i hi)

end Unification.ChiralLattice.PairedLattice

end

#print axioms Unification.ChiralLattice.PairedLattice.sum_agree
#print axioms Unification.ChiralLattice.PairedLattice.siteProj_mulVec
#print axioms Unification.ChiralLattice.PairedLattice.siteProj_row
#print axioms Unification.ChiralLattice.PairedLattice.siteProj_eq_avgOver
#print axioms Unification.ChiralLattice.PairedLattice.siteProj_mul_avgOver
#print axioms Unification.ChiralLattice.PairedLattice.avgOver_univ_apply
#print axioms Unification.ChiralLattice.PairedLattice.conj_rotor
#print axioms Unification.ChiralLattice.PairedLattice.conj_siteProj
#print axioms Unification.ChiralLattice.PairedLattice.dress_avgOver_univ
#print axioms Unification.ChiralLattice.PairedLattice.dress_siteProj_vacuum
#print axioms Unification.ChiralLattice.PairedLattice.blockV_unitary
#print axioms Unification.ChiralLattice.PairedLattice.ideal_charpoly
#print axioms Unification.ChiralLattice.PairedLattice.blockV_flat
#print axioms Unification.ChiralLattice.PairedLattice.ideal_vacuum
#print axioms Unification.ChiralLattice.PairedLattice.trace_mul_pinch_of_block
#print axioms Unification.ChiralLattice.PairedLattice.trace_dress_pinch
#print axioms Unification.ChiralLattice.PairedLattice.dress_block_unread
#print axioms Unification.ChiralLattice.PairedLattice.idealH_split
#print axioms Unification.ChiralLattice.PairedLattice.read_energy
#print axioms Unification.ChiralLattice.PairedLattice.recordBits_all
#print axioms Unification.ChiralLattice.PairedLattice.average_gap
