import OmegaBridge.Lower
import OAI.LinearAlgebra.SpectralBooks.ExactExponent

/-!
# Discharging `RootNineFourths.ExternalOmegaNineFourths` from `openai/math`

This module constructs the nine-fourths premise `ExternalOmegaNineFourths` (with unit constant
`c = 1` and threshold `n₀ = 2`) and the exact asymptotic rank limit
`log (recordMatrixRank n) / log n → 9 / 4` from the upstream Lean 4.34.1 formalization in
`openai/math` (pinned commit, unrefereed), and instantiates five headline consumers from
`Unification.RootNineFourths`, `Unification.Interlock`, and `Unification.CrossDomainInterlock`
unconditionally in `ω`.

Because `openai/math` fixes Lean `v4.34.1` (`fixedToolchain := true`) while `nine-fourths`'s
main library (`lean/mathlib`) targets Lean `v4.36.0` (blocking direct imports at
`lean/mathlib/Whole/ZeitlinSide.lean:144`, where `Nat.strong_induction_on` uses the Lean 4.36
alternative name `ind` rather than Lean 4.34's `h`), the premise definitions are restated
verbatim here and mechanically checked for syntactic identity against `lean/mathlib` by
`lean/omega-bridge/check_sync.py`.
-/

namespace OmegaBridge.Discharge

open Filter Matrix Topology
open OAI.LinearAlgebra
open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation
open scoped BigOperators

/-! ## Section 1: Verbatim Nine-Fourths Premise and Interface Definitions -/

/-- Verbatim from `lean/mathlib/Whole/ZeitlinSide.lean`. -/
abbrev Square (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

section WholeCost

variable (K : Type*) [CommRing K] {A B C : Type*}
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Verbatim from `lean/mathlib/Whole/ZeitlinHardness.lean`. -/
abbrev matMul (n : ℕ) (K : Type*) [Mul K] [AddCommMonoid K] :
    Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K :=
  fun A B => A * B

/-- Verbatim from `lean/mathlib/Whole/ZeitlinHardness.lean`. -/
def Separated (F : A → B → C) (ι : Type*) [Fintype ι] : Prop :=
  ∃ (u : ι → A →ₗ[K] K) (v : ι → B →ₗ[K] K) (w : ι → C), ∀ a b, F a b = ∑ i, (u i a * v i b) • w i

/-- Verbatim from `lean/mathlib/Whole/ZeitlinHardness.lean`. -/
noncomputable def separatedRank (n : ℕ) : ℕ :=
  sInf {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ Separated K (matMul n K) ι}

theorem separated_reindex {F : A → B → C} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : Separated K F ι) : Separated K F κ := by
  obtain ⟨u, v, w, law⟩ := h
  refine ⟨fun j => u (e.symm j), fun j => v (e.symm j), fun j => w (e.symm j), ?_⟩
  intro a b
  rw [law]
  exact (e.symm.sum_comp (fun i => (u i a * v i b) • w i)).symm

theorem separated_naive (n : ℕ) : Separated K (matMul n K) (Fin n × Fin n × Fin n) := by
  refine ⟨fun t => Matrix.entryLinearMap K K t.1 t.2.1,
    fun t => Matrix.entryLinearMap K K t.2.1 t.2.2,
    fun t => Matrix.single t.1 t.2.2 1, ?_⟩
  intro A B
  ext i j
  simp only [matMul, Matrix.mul_apply, Matrix.entryLinearMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type, ite_and]
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [eq_self, ite_true]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [eq_self, ite_true]
    · intro c _ hc
      simp only [hc, ite_false]
  · intro r _ hr
    simp only [hr, ite_false, Finset.sum_const_zero]

theorem separatedRank_nonempty (n : ℕ) :
    Fintype.card (Fin n × Fin n × Fin n) ∈
      {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ Separated K (matMul n K) ι} :=
  ⟨_, inferInstance, rfl, separated_naive K n⟩

end WholeCost

section WholeRecordRank

variable {A B C U V W : Type*}
variable [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
variable [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
variable [Module ℝ A] [Module ℝ B] [Module ℝ C]
variable [Module ℝ U] [Module ℝ V] [Module ℝ W]

/-- Verbatim from `lean/mathlib/Whole/RecordRank.lean`. -/
def RecordRestriction (F : A → B → C) (G : U → V → W) : Prop :=
  ∃ (P : A →ₗ[ℝ] U) (Q : B →ₗ[ℝ] V) (D : W →ₗ[ℝ] C), ∀ a b, F a b = D (G (P a) (Q b))

end WholeRecordRank

/-- Verbatim from `lean/mathlib/Whole/RecordRank.lean`. -/
abbrev channelProduct (I : Type*) (a b : I → ℝ) := a * b

/-- Verbatim from `lean/mathlib/Whole/RecordRank.lean`. -/
abbrev recordMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Verbatim from `lean/mathlib/Whole/RecordRank.lean`. -/
abbrev recordMatMul (n : ℕ) (A B : recordMat n) := A * B

/-- Verbatim from `lean/mathlib/Whole/RecordRank.lean`. -/
noncomputable def recordMatrixRank (n : ℕ) : ℕ :=
  sInf {d | RecordRestriction (recordMatMul n) (channelProduct (Fin d))}

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
structure ExternalOmegaNineFourths where
  c : ℝ
  hc : 0 < c
  n₀ : ℕ
  rankLower : ∀ n : ℕ, n₀ ≤ n → c * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ)

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
def ExternalOmegaNineFourths.of_unit
    (h : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ)) :
    ExternalOmegaNineFourths where
  c := 1
  hc := one_pos
  n₀ := 2
  rankLower n hn := by simpa only [one_mul] using h n hn

/-- Verbatim from `lean/mathlib/Unification/Registration.lean`. -/
abbrev Record (Cell : Type*) := Finset Cell

/-- Verbatim from `lean/mathlib/Unification/Registration.lean`. -/
structure Registrar (Cell : Type*) where
  kT : ℝ
  hkT : 0 < kT
  cellHeat : Cell → ℝ
  landauer : ∀ c : Cell, kT * Real.log 2 ≤ cellHeat c

/-- Verbatim from `lean/mathlib/Unification/Registration.lean`. -/
def Registrar.recordHeat {Cell : Type*} (reg : Registrar Cell) (R : Finset Cell) : ℝ :=
  ∑ c ∈ R, reg.cellHeat c

theorem Registrar.recordHeat_ge_card_mul_landauer {Cell : Type*}
    (reg : Registrar Cell) (R : Finset Cell) :
    (R.card : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R := by
  unfold Registrar.recordHeat
  calc
    (R.card : ℝ) * (reg.kT * Real.log 2)
      = ∑ _c ∈ R, (reg.kT * Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ R, reg.cellHeat c :=
          Finset.sum_le_sum fun c _ => reg.landauer c

/-- Verbatim from `lean/mathlib/Unification/BlackHole.lean`. -/
structure PhysicalConstants where
  G : ℝ
  c : ℝ
  ħ : ℝ
  kB : ℝ
  hG : 0 < G
  hc : 0 < c
  hħ : 0 < ħ
  hkB : 0 < kB

/-- Verbatim from `lean/mathlib/Unification/BlackHole.lean`. -/
def massEnergy (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  M * pc.c ^ 2

/-- Verbatim from `lean/mathlib/Unification/BlackHole.lean`. -/
noncomputable def hawkingTemp (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  pc.ħ * pc.c ^ 3 / (8 * Real.pi * pc.G * M * pc.kB)

/-- Verbatim from `lean/mathlib/Unification/BlackHole.lean`. -/
noncomputable def bhEntropy (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  4 * Real.pi * pc.G * M ^ 2 * pc.kB / (pc.ħ * pc.c)

/-- Verbatim from `lean/mathlib/Unification/BlackHole.lean`. -/
noncomputable def bhBits (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  bhEntropy pc M / (pc.kB * Real.log 2)

theorem horizon_capacity_cap {Cell : Type*} (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registrar Cell) (hTemp : reg.kT = pc.kB * hawkingTemp pc M)
    (R : Record Cell) :
    (bhBits pc M < (R.card : ℝ) →
      bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
      massEnergy pc M / 2 < reg.recordHeat R) ∧
    (reg.recordHeat R ≤ massEnergy pc M / 2 → (R.card : ℝ) ≤ bhBits pc M) := by
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hT : 0 < hawkingTemp pc M := by
    unfold hawkingTemp
    have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
    have hpi := Real.pi_pos
    positivity
  have hsmarr : hawkingTemp pc M * bhEntropy pc M = massEnergy pc M / 2 := by
    unfold hawkingTemp bhEntropy massEnergy
    have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'; have hkB := pc.hkB.ne'
    have hpi := Real.pi_pos.ne'
    field_simp [hG, hc, hħ, hkB, hpi, hM.ne']
    ring
  have hlandauer : (R.card : ℝ) * (pc.kB * hawkingTemp pc M * Real.log 2) ≤ reg.recordHeat R := by
    simpa [hTemp] using reg.recordHeat_ge_card_mul_landauer R
  have hcap_imp :
      bhBits pc M < (R.card : ℝ) →
        bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
        massEnergy pc M / 2 < reg.recordHeat R := by
    intro hgt
    have hent : bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) := by
      unfold bhBits at hgt
      exact (div_lt_iff₀ hklog).mp hgt
    have hheat : massEnergy pc M / 2 < reg.recordHeat R := by
      have hmul : hawkingTemp pc M * bhEntropy pc M <
          hawkingTemp pc M * ((R.card : ℝ) * (pc.kB * Real.log 2)) :=
        mul_lt_mul_of_pos_left hent hT
      have heq : hawkingTemp pc M * ((R.card : ℝ) * (pc.kB * Real.log 2)) =
          (R.card : ℝ) * (pc.kB * hawkingTemp pc M * Real.log 2) := by ring
      linarith
    exact ⟨hent, hheat⟩
  refine ⟨hcap_imp, fun hbudget => ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt := (hcap_imp hnot).2
  linarith

/-- Verbatim from `lean/mathlib/Unification/Turbulence.lean`. -/
structure KolmogorovScaling where
  L : ℝ
  η : ℝ
  Re : ℝ
  hL : 0 < L
  hη : 0 < η
  hRe : 0 < Re
  k41_scale : L / η = Re ^ ((3 : ℝ) / 4)

/-- Verbatim from `lean/mathlib/Unification/Turbulence.lean`. -/
noncomputable def KolmogorovScaling.recordCells (k : KolmogorovScaling) : ℝ :=
  (k.L / k.η) ^ (3 : ℕ)

theorem KolmogorovScaling.recordCells_eq_rpow (k : KolmogorovScaling) :
    k.recordCells = k.Re ^ ((9 : ℝ) / 4) := by
  unfold KolmogorovScaling.recordCells
  rw [k.k41_scale, ← Real.rpow_natCast, ← Real.rpow_mul k.hRe.le]
  norm_num

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
structure BilinearAlg (K : Type*) [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (law : A → B → C) (ι : Type) [Fintype ι] where
  u : ι → A →ₗ[K] K
  v : ι → B →ₗ[K] K
  w : ι → C
  sound : ∀ a b, law a b = ∑ i, (u i a * v i b) • w i

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
structure LinearContains (K : Type*) [CommRing K]
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A']
    [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C']
    (law : A → B → C) (sub : A' → B' → C') where
  encA : A' →ₗ[K] A
  encB : B' →ₗ[K] B
  decC : C →ₗ[K] C'
  sound : ∀ a b, decC (law (encA a) (encB b)) = sub a b

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
abbrev LinearContainsMatMul (K : Type*) [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (law : A → B → C) (n : ℕ) :=
  LinearContains K law (matMul n K)

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
structure PremiseP {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    (alg : BilinearAlg K law ι) {Cell : Type*} (record : Record Cell) where
  event : ι → Cell
  mem_record : ∀ i : ι, event i ∈ record
  injective : Function.Injective event

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
structure ModeDictionary (n : ℕ) (Re : ℝ) where
  f : ℝ → ℝ
  f_mono : MonotoneOn f (Set.Ioi 0)
  f_nonneg : ∀ {r : ℝ}, 0 < r → 0 ≤ f r
  side_eq : (n : ℝ) = f Re

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
noncomputable def ModeDictionary.ceilPower (Re α : ℝ) (hα : 0 < α) :
    ModeDictionary ⌈Re ^ α⌉₊ Re where
  f := fun r => (⌈r ^ α⌉₊ : ℝ)
  f_mono := fun _ hx _ _ hle =>
    Nat.cast_le.mpr (Nat.ceil_mono (Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hle hα.le))
  f_nonneg := fun _ => Nat.cast_nonneg _
  side_eq := rfl

/-! ## Section 2: Representation Bridges (`OAI` ↔ `separatedRank` ↔ `recordMatrixRank`) -/

/-- Coordinate-tensor rank at most `r` for `OAI`'s cyclic matrix-multiplication tensor is
equivalent to a `Fin r`-indexed separated-product bilinear scheme for `matMul n F`. -/
theorem rankAtMost_matrixTensor_iff_separated (F : Type*) [Field F] (n r : ℕ) :
    Tensor.RankAtMost (matrixTensor F n n n) r ↔ Separated F (matMul n F) (Fin r) := by
  constructor
  · rintro ⟨a, b, c, h⟩
    let u : Fin r → Matrix (Fin n) (Fin n) F →ₗ[F] F := fun t =>
      { toFun := fun A => ∑ p : Fin n × Fin n, a t p * A p.1 p.2
        map_add' := fun A₁ A₂ => by
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s A => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
    let v : Fin r → Matrix (Fin n) (Fin n) F →ₗ[F] F := fun t =>
      { toFun := fun B => ∑ q : Fin n × Fin n, b t q * B q.1 q.2
        map_add' := fun B₁ B₂ => by
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s B => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    let w : Fin r → Matrix (Fin n) (Fin n) F := fun t =>
      Matrix.of fun i k => c t (k, i)
    refine ⟨u, v, w, fun A B => ?_⟩
    ext i k
    simp only [matMul, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, u, v, w, LinearMap.coe_mk, AddHom.coe_mk]
    have hcoeff : ∀ p q : Fin n × Fin n,
        ∑ t : Fin r, a t p * b t q * c t (k, i) =
          if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : F) else 0 := by
      intro p q
      have hpt := congrFun (congrFun (congrFun h p) q) (k, i)
      simpa [matrixTensor, Tensor.matrixCoefficients, Tensor.rankOne] using hpt.symm
    have hswap :
        (∑ t : Fin r, (∑ p : Fin n × Fin n, a t p * A p.1 p.2) *
            (∑ q : Fin n × Fin n, b t q * B q.1 q.2) * c t (k, i)) =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (∑ t : Fin r, a t p * b t q * c t (k, i)) * A p.1 p.2 * B q.1 q.2 := by
      calc
        _ = ∑ t : Fin r, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
              (a t p * b t q * c t (k, i)) * A p.1 p.2 * B q.1 q.2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ p : Fin n × Fin n, ∑ t : Fin r, ∑ q : Fin n × Fin n,
              (a t p * b t q * c t (k, i)) * A p.1 p.2 * B q.1 q.2 := Finset.sum_comm
        _ = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, ∑ t : Fin r,
              (a t p * b t q * c t (k, i)) * A p.1 p.2 * B q.1 q.2 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [hswap]
    simp_rw [hcoeff]
    simp only [Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul]
    symm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp
        · intro c _ hc; simp [hc]
      · intro r _ hr; simp [Ne.symm hr]
    · intro r _ hr; simp [Ne.symm hr]
  · rintro ⟨u, v, w, law⟩
    refine ⟨fun t x => u t (Matrix.single x.1 x.2 1),
      fun t y => v t (Matrix.single y.1 y.2 1),
      fun t z => w t z.2 z.1, ?_⟩
    funext x y z
    have hpt := congrFun (congrFun (law (Matrix.single x.1 x.2 1) (Matrix.single y.1 y.2 1))
      z.2) z.1
    simp only [matMul, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply] at hpt
    have hlhs :
        (∑ j : Fin n,
          (if x.1 = z.2 ∧ x.2 = j then (1 : F) else 0) *
            (if y.1 = j ∧ y.2 = z.1 then (1 : F) else 0)) =
        matrixTensor F n n n x y z := by
      simp only [matrixTensor, Tensor.matrixCoefficients, ite_mul, one_mul, zero_mul]
      by_cases h1 : x.1 = z.2
      · by_cases h2 : x.2 = y.1
        · by_cases h3 : y.2 = z.1
          · rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ x.2)]
            · simp [h1, h2, h3]
            · intro j _ hj; simp [Ne.symm hj]
          · simp [h3]
        · have hzero : ∀ j : Fin n,
              (if x.1 = z.2 ∧ x.2 = j then if y.1 = j ∧ y.2 = z.1 then (1 : F) else 0 else 0) =
                0 := fun j => by
              by_cases hj : x.2 = j
              · subst hj; simp [Ne.symm h2]
              · simp [hj]
          simp [hzero, h2]
      · have hzero : ∀ j : Fin n,
            (if x.1 = z.2 ∧ x.2 = j then if y.1 = j ∧ y.2 = z.1 then (1 : F) else 0 else 0) =
              0 := fun j => by simp [h1]
        simp [hzero, Ne.symm h1]
    rw [← hlhs, hpt]
    rfl

/-- Exact equality between `OAI`'s coordinate tensor rank and `Whole.separatedRank` over every
field `F` and every matrix side `n`. -/
theorem tensorRank_matrixTensor_eq_separatedRank (F : Type*) [Field F] (n : ℕ) :
    tensorRank (matrixTensor F n n n) = separatedRank F n := by
  apply le_antisymm
  · obtain ⟨ι, hι, hcard, hsep⟩ := Nat.sInf_mem ⟨_, separatedRank_nonempty F n⟩
    let : Fintype ι := hι
    change Fintype.card ι = separatedRank F n at hcard
    have hsepFin : Separated F (matMul n F) (Fin (separatedRank F n)) :=
      separated_reindex F (Fintype.equivFinOfCardEq hcard) hsep
    exact tensorRank_le_of_rankAtMost ((rankAtMost_matrixTensor_iff_separated F n _).mpr hsepFin)
  · have hsep : Separated F (matMul n F) (Fin (tensorRank (matrixTensor F n n n))) :=
      (rankAtMost_matrixTensor_iff_separated F n _).mp (rankAtMost_tensorRank _)
    exact Nat.sInf_le ⟨Fin (tensorRank (matrixTensor F n n n)), inferInstance,
      Fintype.card_fin _, hsep⟩

/-- Exact equivalence between `RecordRestriction (recordMatMul n) (channelProduct (Fin d))`
and `Separated ℝ (matMul n ℝ) (Fin d)`. -/
theorem recordRestriction_iff_separated (n d : ℕ) :
    RecordRestriction (recordMatMul n) (channelProduct (Fin d)) ↔
      Separated ℝ (matMul n ℝ) (Fin d) := by
  constructor
  · rintro ⟨P, Q, D, law⟩
    refine ⟨fun i => (LinearMap.proj i).comp P,
      fun i => (LinearMap.proj i).comp Q,
      fun i => D (Pi.single i 1), fun A B => ?_⟩
    have hdecomp : P A * Q B = ∑ i : Fin d, (P A i * Q B i) • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      matMul n ℝ A B = D (P A * Q B) := law A B
      _ = D (∑ i : Fin d, (P A i * Q B i) • Pi.single i (1 : ℝ)) := by rw [hdecomp]
      _ = ∑ i : Fin d, (P A i * Q B i) • D (Pi.single i (1 : ℝ)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul D _ _
  · rintro ⟨u, v, w, law⟩
    let P : recordMat n →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi u
    let Q : recordMat n →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi v
    let D : (Fin d → ℝ) →ₗ[ℝ] recordMat n :=
      { toFun := fun x => ∑ i : Fin d, x i • w i
        map_add' := fun x y => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    exact ⟨P, Q, D, fun A B => law A B⟩

/-- Exact equality between `Whole.recordMatrixRank n` and `Whole.separatedRank ℝ n`. -/
theorem recordMatrixRank_eq_separatedRank (n : ℕ) :
    recordMatrixRank n = separatedRank ℝ n := by
  unfold recordMatrixRank separatedRank
  congr 1
  ext d
  constructor
  · intro h
    exact ⟨Fin d, inferInstance, Fintype.card_fin d, (recordRestriction_iff_separated n d).mp h⟩
  · rintro ⟨ι, hι, hcard, hsep⟩
    let : Fintype ι := hι
    change Fintype.card ι = d at hcard
    exact (recordRestriction_iff_separated n d).mpr
      (separated_reindex ℝ (Fintype.equivFinOfCardEq hcard) hsep)

/-! ## Section 3: Constructing `ExternalOmegaNineFourths` and the `9 / 4` Asymptotic Limit -/

/-- Exact finite-`n` bilinear rank lower bound over every field `F` and every side `n ≥ 2`,
discharged from `OmegaBridge.formalOmega_lower_bound_via_lists` and
`OAI.LinearAlgebra.SpectralBooks.rpow_formalOmega_le_tensorRank`. -/
theorem separatedRank_ge_nine_fourths (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank F n : ℝ) := by
  rw [← tensorRank_matrixTensor_eq_separatedRank F n]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    (OmegaBridge.formalOmega_lower_bound_via_lists F)).trans (rpow_formalOmega_le_tensorRank F hn)

/-- **Discharged `RootNineFourths.ExternalOmegaNineFourths`** with unit constant `c = 1`
and threshold `n₀ = 2`. -/
def externalOmegaNineFourths : ExternalOmegaNineFourths :=
  ExternalOmegaNineFourths.of_unit (fun _ hn => separatedRank_ge_nine_fourths ℝ hn)

/-- Upper growth bound `separatedRank F n ≤ C · n^(9/4 + ε)` over every field `F`, from
`OAI.LinearAlgebra.SpectralBooks.square_exponent` and `FormalAdmissibleExponent.rank_growth`. -/
theorem separatedRank_le_nine_fourths_add (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (separatedRank F n : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) := by
  have hadm := formalOmega_admissible F (w12 := 1) (w23 := 1) (w31 := 1)
    zero_le_one zero_le_one zero_le_one
  rw [square_exponent F] at hadm
  obtain ⟨C, hC, hbound⟩ := hadm.rank_growth ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  have hwire : wireDimension n 1 = n := by
    simp [wireDimension, Real.rpow_one, Nat.ceil_natCast]
  have h := hbound n hn
  rw [hwire, tensorRank_matrixTensor_eq_separatedRank F n] at h
  exact h

/-- Exact asymptotic rank-exponent limit `log (separatedRank ℝ n) / log n → 9 / 4`. -/
theorem tendsto_log_separatedRank_div_log :
    Tendsto (fun n : ℕ => Real.log (separatedRank ℝ n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4)) := by
  have hlogInf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := separatedRank_le_nine_fourths_add ℝ (half_pos hε)
  have hsmall : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogInf
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsmall) (ε / 2) (half_pos hε)
  refine ⟨max N₁ 2, fun n hn => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlo_rank : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ) :=
    separatedRank_ge_nine_fourths ℝ hn2
  have hrk_pos : (0 : ℝ) < (separatedRank ℝ n : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hlo_rank
  have hlo : (9 : ℝ) / 4 ≤ Real.log (separatedRank ℝ n : ℝ) / Real.log (n : ℝ) := by
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hlo_rank
    rw [Real.log_rpow hn_pos] at hlog_le
    exact (le_div_iff₀ hlog_pos).mpr hlog_le
  have hhi : Real.log (separatedRank ℝ n : ℝ) / Real.log (n : ℝ) ≤
      (9 : ℝ) / 4 + ε / 2 + Real.log C / Real.log (n : ℝ) := by
    have hle := hbound n hn1
    have hlog_le := Real.log_le_log hrk_pos hle
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    refine hdiv.trans_eq ?_
    field_simp [hlog_pos.ne']
    ring
  have hdistC : |Real.log C / Real.log (n : ℝ)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN₁ n hnN₁
  rw [Real.dist_eq, abs_lt]
  have hC_lt : Real.log C / Real.log (n : ℝ) < ε / 2 := (abs_lt.mp hdistC).2
  constructor <;> linarith

/-- Exact asymptotic rank-exponent limit `log (recordMatrixRank n) / log n → 9 / 4`. -/
theorem tendsto_log_recordMatrixRank_div_log :
    Tendsto (fun n : ℕ => Real.log (recordMatrixRank n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4)) := by
  simpa only [recordMatrixRank_eq_separatedRank] using tendsto_log_separatedRank_div_log

/-! ## Section 4: Five Headline Consumers Instantiated Unconditionally -/

private theorem separatedRank_le_card_of_linearContains {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul K law n) (alg : BilinearAlg K law ι) :
    separatedRank K n ≤ Fintype.card ι := by
  have hsep : Separated K (matMul n K) ι := by
    refine ⟨fun i => (alg.u i).comp r.encA, fun i => (alg.v i).comp r.encB,
      fun i => r.decC (alg.w i), fun X Y => ?_⟩
    calc
      matMul n K X Y = r.decC (law (r.encA X) (r.encB Y)) := (r.sound X Y).symm
      _ = r.decC (∑ i, (alg.u i (r.encA X) * alg.v i (r.encB Y)) • alg.w i) := by
          rw [alg.sound]
      _ = ∑ i, (alg.u i (r.encA X) * alg.v i (r.encB Y)) • r.decC (alg.w i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul r.decC _ _
  exact Nat.sInf_le ⟨ι, inferInstance, rfl, hsep⟩

private theorem PremiseP.card_le {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    {alg : BilinearAlg K law ι} {Cell : Type*} {record : Record Cell}
    (P : PremiseP alg record) :
    Fintype.card ι ≤ record.card := by
  classical
  have hsub : Finset.univ.image P.event ⊆ record := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact P.mem_record i
  calc
    Fintype.card ι = (Finset.univ : Finset ι).card := rfl
    _ = (Finset.univ.image P.event).card := (Finset.card_image_of_injective _ P.injective).symm
    _ ≤ record.card := Finset.card_le_card hsub

private theorem commutator_linearContains_matMul {K : Type*} [CommRing K] {N n : ℕ}
    (hN : 2 * n ≤ N) :
    Nonempty (LinearContainsMatMul K (fun A B : Square N K => A * B - B * A) n) := by
  let encA : Square n K →ₗ[K] Square N K :=
    { toFun := fun A => Matrix.of fun i j =>
        if hi : i.val < n then
          if hj : n ≤ j.val ∧ j.val < 2 * n then A ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩ else 0
        else 0
      map_add' := fun A₁ A₂ => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let encB : Square n K →ₗ[K] Square N K :=
    { toFun := fun B => Matrix.of fun i j =>
        if hi : n ≤ i.val ∧ i.val < 2 * n then
          if hj : j.val < n then B ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩ else 0
        else 0
      map_add' := fun B₁ B₂ => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s B => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let decC : Square N K →ₗ[K] Square n K :=
    { toFun := fun C => Matrix.of fun i j =>
        C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      map_add' := fun C₁ C₂ => by ext i j; simp
      map_smul' := fun s C => by ext i j; simp }
  refine ⟨⟨encA, encB, decC, fun A B => ?_⟩⟩
  ext i j
  simp only [decC, encA, encB, matMul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sub_apply, Matrix.mul_apply]
  have hBA : ∑ k : Fin N,
      (if hi : n ≤ i.val ∧ i.val < 2 * n then
          if hk : k.val < n then B ⟨i.val - n, by omega⟩ ⟨k.val, hk⟩ else 0 else 0) *
      (if hk : k.val < n then
          if hj : n ≤ j.val ∧ j.val < 2 * n then A ⟨k.val, hk⟩ ⟨j.val - n, by omega⟩ else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hi_lt : ¬ (n ≤ i.val ∧ i.val < 2 * n) := by omega
    simp [hi_lt]
  rw [hBA, sub_zero]
  have hAB : (∑ k : Fin N,
      (if hi : i.val < n then
          if hk : n ≤ k.val ∧ k.val < 2 * n then A ⟨i.val, hi⟩ ⟨k.val - n, by omega⟩ else 0
        else 0) *
      (if hk : n ≤ k.val ∧ k.val < 2 * n then
          if hj : j.val < n then B ⟨k.val - n, by omega⟩ ⟨j.val, hj⟩ else 0
        else 0)) =
      ∑ k : Fin n, A i k * B k j := by
    let f : Fin n ↪ Fin N := ⟨fun k => ⟨n + k.val, by omega⟩, fun a b h => by
      have hv : n + a.val = n + b.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
    have hsum : (∑ k : Fin n, A i k * B k j) =
        ∑ x ∈ Finset.univ.map f,
          (if hi : i.val < n then
            if hk : n ≤ x.val ∧ x.val < 2 * n then A ⟨i.val, hi⟩ ⟨x.val - n, by omega⟩ else 0
          else 0) *
          (if hk : n ≤ x.val ∧ x.val < 2 * n then
            if hj : j.val < n then B ⟨x.val - n, by omega⟩ ⟨j.val, hj⟩ else 0
          else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : i.val < n := i.isLt
      have hj : j.val < n := j.isLt
      have hfk : (f k).val = n + k.val := rfl
      have hk : n ≤ (f k).val ∧ (f k).val < 2 * n := by omega
      simp only [hi, hj, hk, dite_true]
      have hsub : k.val = (f k).val - n := by omega
      congr 1
      · congr 1; exact Fin.ext hsub
      · congr 1; exact Fin.ext hsub
    rw [hsum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hnot : ¬ (n ≤ x.val ∧ x.val < 2 * n) := by
      intro hmem
      apply hx
      rw [Finset.mem_map]
      refine ⟨⟨x.val - n, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change n + (x.val - n) = x.val
      omega
    simp [hnot]
  exact hAB

/-- Verbatim from `lean/mathlib/Unification/RootNineFourths.lean`. -/
def commutatorNaiveAlg (K : Type*) [CommRing K] (N : ℕ) :
    BilinearAlg K (fun A B : Square N K => A * B - B * A)
      ((Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)) where
  u := Sum.elim
    (fun t => Matrix.entryLinearMap K K t.1 t.2.1)
    (fun t => Matrix.entryLinearMap K K t.2.1 t.2.2)
  v := Sum.elim
    (fun t => Matrix.entryLinearMap K K t.2.1 t.2.2)
    (fun t => Matrix.entryLinearMap K K t.1 t.2.1)
  w := Sum.elim
    (fun t => Matrix.single t.1 t.2.2 (1 : K))
    (fun t => -(Matrix.single t.1 t.2.2 (1 : K)))
  sound A B := by
    have hmul : ∀ X Y : Square N K,
        X * Y = ∑ t : Fin N × Fin N × Fin N,
          (Matrix.entryLinearMap K K t.1 t.2.1 X * Matrix.entryLinearMap K K t.2.1 t.2.2 Y) •
            Matrix.single t.1 t.2.2 (1 : K) := by
      intro X Y
      ext i j
      simp only [Matrix.mul_apply, Matrix.entryLinearMap_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type, ite_and]
      symm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp only [eq_self, ite_true]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp only [eq_self, ite_true]
        · intro c _ hc; simp only [hc, ite_false]
      · intro r _ hr; simp only [hr, ite_false, Finset.sum_const_zero]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have h1 := hmul A B
    have h2 := hmul B A
    have h2' : B * A = ∑ t : Fin N × Fin N × Fin N,
        (Matrix.entryLinearMap K K t.2.1 t.2.2 A * Matrix.entryLinearMap K K t.1 t.2.1 B) •
          Matrix.single t.1 t.2.2 (1 : K) := by
      rw [h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm]
    rw [← h1, ← h2']

private theorem commutatorNaiveAlg_card (N : ℕ) :
    Fintype.card ((Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)) = 2 * N ^ 3 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Headline Consumer 1 (`Unification.RootNineFourths.k41RecordAdequacy_of_root`,
discharged):** with `ExternalOmegaNineFourths` instantiated by `externalOmegaNineFourths`
(`c = 1`, `n₀ = 2`), K41 record adequacy `scaling.recordCells ≤ record.card` holds without any
external `ω` assumption. -/
theorem k41RecordAdequacy_of_root_unconditional
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (scaling : KolmogorovScaling)
    (r : LinearContainsMatMul ℝ law n)
    (hn : 2 ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n scaling.Re)
    (hdict : dict.f scaling.Re = scaling.Re) :
    scaling.recordCells ≤ (record.card : ℝ) := by
  have hω := externalOmegaNineFourths.rankLower n hn
  have hcard : (separatedRank ℝ n : ℝ) ≤ (record.card : ℝ) :=
    Nat.cast_le.mpr ((separatedRank_le_card_of_linearContains r alg).trans P.card_le)
  rw [scaling.recordCells_eq_rpow, ← hdict, ← dict.side_eq]
  simpa only [externalOmegaNineFourths, ExternalOmegaNineFourths.of_unit, one_mul] using
    hω.trans hcard

/-- **Headline Consumer 2 (`Unification.RootNineFourths.commutator_turbulent_record_exceeds_horizon`,
discharged — the commutator-horizon leg of `CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`):**
with `ExternalOmegaNineFourths` instantiated by `externalOmegaNineFourths` (`c = 1`, `n₀ = 2`),
every recorded faithful commutator algorithm above the horizon threshold exceeds both
Bekenstein–Hawking entropy and Smarr heat without any external `ω` assumption. -/
theorem commutator_turbulent_record_exceeds_horizon_unconditional
    {N n : ℕ} (hN : 2 * n ≤ N) {Re : ℝ} {ι : Type} [Fintype ι]
    (hn : 2 ≤ n)
    (alg : BilinearAlg ℝ (fun A B : Square N ℝ => A * B - B * A) ι)
    {Cell : Type*} {record : Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re)
    (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registrar Cell)
    (hTemp : reg.kT = pc.kB * hawkingTemp pc M)
    (hcap : bhBits pc M < (dict.f Re) ^ ((9 : ℝ) / 4)) :
    bhEntropy pc M < (record.card : ℝ) * (pc.kB * Real.log 2) ∧
      massEnergy pc M / 2 < reg.recordHeat record := by
  obtain ⟨r⟩ := commutator_linearContains_matMul (K := ℝ) hN
  have hω : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ) := by
    simpa only [externalOmegaNineFourths, ExternalOmegaNineFourths.of_unit, one_mul] using
      externalOmegaNineFourths.rankLower n hn
  have hcard : (separatedRank ℝ n : ℝ) ≤ (record.card : ℝ) :=
    Nat.cast_le.mpr ((separatedRank_le_card_of_linearContains r alg).trans P.card_le)
  rw [dict.side_eq] at hω
  exact (horizon_capacity_cap pc hM reg hTemp record).1 (hcap.trans_le (hω.trans hcard))

/-- **Headline Consumer 3 (`Unification.CrossDomainInterlock.countermodel_drop_k41_dictionary`,
discharged):** instantiating `ω` with `externalOmegaNineFourths` (`n₀ = 2`), any subcritical
power-law mode dictionary `0 < α < 3/4` admits faithful commutator steps at every large `Re`
with `2 ≤ ⌈Re^α⌉₊`, `PremiseP`, and `ModeDictionary`, yet `record.card < Re^(9/4)`. -/
theorem countermodel_drop_k41_dictionary_unconditional
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < (3 : ℝ) / 4) :
    ∃ Re₀ : ℝ, 0 < Re₀ ∧ ∀ Re : ℝ, Re₀ ≤ Re →
      let n := ⌈Re ^ α⌉₊
      let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
        (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
      let alg := commutatorNaiveAlg ℝ (2 * n)
      let record : Record ι := Finset.univ
      2 ≤ n ∧
      Nonempty (LinearContainsMatMul ℝ (fun A B : Square (2 * n) ℝ => A * B - B * A) n) ∧
      Nonempty (PremiseP alg record) ∧
      Nonempty (ModeDictionary n Re) ∧
      (record.card : ℝ) < Re ^ ((9 : ℝ) / 4) := by
  have hgap : 0 < (9 : ℝ) / 4 - 3 * α := by linarith
  let B₁ : ℝ := (2 : ℝ) ^ α⁻¹
  let B₂ : ℝ := (129 : ℝ) ^ (((9 : ℝ) / 4 - 3 * α)⁻¹)
  let Re₀ : ℝ := max (max B₁ B₂) 1
  have hRe₀_pos : 0 < Re₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Re₀, hRe₀_pos, fun Re hRe => ?_⟩
  have hRe_ge1 : (1 : ℝ) ≤ Re := le_trans (le_max_right _ _) hRe
  have hRe_pos : 0 < Re := lt_of_lt_of_le one_pos hRe_ge1
  have hRe_geB₁ : B₁ ≤ Re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRe
  have hRe_geB₂ : B₂ ≤ Re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRe
  have hpow_ge : (2 : ℝ) ≤ Re ^ α := by
    have hB₁_nonneg : 0 ≤ B₁ := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    calc
      (2 : ℝ) = B₁ ^ α := by
        dsimp [B₁]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
      _ ≤ Re ^ α := Real.rpow_le_rpow hB₁_nonneg hRe_geB₁ hα_pos.le
  have hn_ge : 2 ≤ ⌈Re ^ α⌉₊ :=
    Nat.cast_le (α := ℝ).mp (by push_cast; exact hpow_ge.trans (Nat.le_ceil (Re ^ α)))
  have hceil_le : (⌈Re ^ α⌉₊ : ℝ) ≤ 2 * Re ^ α := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hRe_pos.le α)
    linarith
  have h129_le : (129 : ℝ) ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) := by
    have hB₂_nonneg : 0 ≤ B₂ := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 129) _
    calc
      (129 : ℝ) = B₂ ^ ((9 : ℝ) / 4 - 3 * α) := by
        dsimp [B₂]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 129),
          inv_mul_cancel₀ hgap.ne', Real.rpow_one]
      _ ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) := Real.rpow_le_rpow hB₂_nonneg hRe_geB₂ hgap.le
  refine ⟨hn_ge,
    commutator_linearContains_matMul (K := ℝ) (le_refl (2 * ⌈Re ^ α⌉₊)),
    ⟨⟨id, fun i => Finset.mem_univ i, Function.injective_id⟩⟩,
    ⟨ModeDictionary.ceilPower Re α hα_pos⟩, ?_⟩
  have hcard :
      ((Finset.univ : Record
        ((Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊)) ⊕
         (Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊)))).card : ℝ) =
        16 * (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) := by
    rw [Finset.card_univ, commutatorNaiveAlg_card (2 * ⌈Re ^ α⌉₊)]
    push_cast
    ring
  rw [hcard]
  have hcube : (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ 8 * Re ^ (3 * α) := by
    have h1 : (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ (2 * Re ^ α) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le 3
    have h2 : (2 * Re ^ α) ^ (3 : ℕ) = 8 * (Re ^ α) ^ (3 : ℕ) := by ring
    have h3 : (Re ^ α) ^ (3 : ℕ) = Re ^ (3 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]
      congr 1
      ring
    linarith
  have h3α_pos : 0 < Re ^ (3 * α) := Real.rpow_pos_of_pos hRe_pos _
  have hsplit : Re ^ ((9 : ℝ) / 4) = Re ^ ((9 : ℝ) / 4 - 3 * α) * Re ^ (3 * α) := by
    rw [← Real.rpow_add hRe_pos]
    congr 1
    ring
  calc
    16 * (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ 16 * (8 * Re ^ (3 * α)) := by linarith
    _ = 128 * Re ^ (3 * α) := by ring
    _ < 129 * Re ^ (3 * α) := by linarith
    _ ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) * Re ^ (3 * α) :=
      mul_le_mul_of_nonneg_right h129_le h3α_pos.le
    _ = Re ^ ((9 : ℝ) / 4) := hsplit.symm

/-- **Headline Consumer 4 (`Unification.Interlock.countermodel_d_no_premise_p_burgers_collapse`,
`ExternalOmegaNineFourths` leg discharged):** instantiating `ω` with `externalOmegaNineFourths`
(`c = 1`, `n₀ = 2`), dropping `PremiseP.injective` collapses the faithful commutator record to
`record.card = 1`, strictly below both `(1 / 128) * Re^(9/4)` and `Re^(9/4)` for every
`Re > 128^(4/9)` and every `n ≥ 2`, while the underlying rank floor `n^(9/4) ≤ separatedRank ℝ n`
holds unconditionally. -/
theorem countermodel_d_no_premise_p_burgers_collapse_unconditional :
    ∀ n : ℕ, 2 ≤ n →
      let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
        (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
      let record : Record Unit := {()}
      Nonempty (LinearContainsMatMul ℝ (fun A B : Square (2 * n) ℝ => A * B - B * A) n) ∧
      (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ) ∧
      separatedRank ℝ n ≤ Fintype.card ι ∧
      (∃ event : ι → Unit, ∀ i : ι, event i ∈ record) ∧
      record.card = 1 ∧
      ∀ Re : ℝ, (128 : ℝ) ^ ((4 : ℝ) / 9) < Re →
        (record.card : ℝ) < (1 / 128 : ℝ) * Re ^ ((9 : ℝ) / 4) ∧
        (record.card : ℝ) < Re ^ ((9 : ℝ) / 4) := by
  intro n hn
  obtain ⟨r⟩ := commutator_linearContains_matMul (K := ℝ) (le_refl (2 * n))
  have hω : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ) := by
    simpa only [externalOmegaNineFourths, ExternalOmegaNineFourths.of_unit, one_mul] using
      externalOmegaNineFourths.rankLower n hn
  refine ⟨⟨r⟩, hω,
    separatedRank_le_card_of_linearContains r (commutatorNaiveAlg ℝ (2 * n)),
    ⟨fun _ => (), fun _ => Finset.mem_singleton_self ()⟩,
    Finset.card_singleton (), fun Re hRe => ?_⟩
  have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 128) _).le hRe
    (by norm_num : (0 : ℝ) < 9 / 4)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128),
    show ((4 : ℝ) / 9) * ((9 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hpow
  rw [Finset.card_singleton, Nat.cast_one]
  exact ⟨by linarith, by linarith⟩

/-- **Headline Consumer 5 (`Unification.Interlock.cut_clock_omega_nine_fourths_iff` and
`Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`, `ω` leg
discharged):** once `recordMatrixRank` has the proved exponent `9 / 4`
(`tendsto_log_recordMatrixRank_div_log`), any maximal recoverable side family `side : ℝ → ℕ`
sandwiched by K41 channel counts `q R ≤ recordMatrixRank (side R + 1)` and
`recordMatrixRank (side R) ≤ M R` (both with logarithmic Reynolds exponent `9 / 4`, as proved in
`Whole.RecordMatch.k41_maximal_record_side` and `Whole.K41RecordSide.k41_balance_record_side_iff`)
unconditionally scales with logarithmic Reynolds exponent `1` (turning the `↔ ω = 9 / 4`
equivalences in `Interlock` and `CrossDomainInterlock` into unconditional forward theorems). -/
theorem cut_clock_omega_nine_fourths_unconditional
    (side : ℝ → ℕ) (q M : ℝ → ℝ)
    (hq : Tendsto (fun R => Real.log (q R) / Real.log R) atTop (𝓝 ((9 : ℝ) / 4)))
    (hM : Tendsto (fun R => Real.log (M R) / Real.log R) atTop (𝓝 ((9 : ℝ) / 4)))
    (grow : Tendsto side atTop atTop)
    (positive : ∀ᶠ R in atTop, 0 < q R ∧ 0 < (recordMatrixRank (side R) : ℝ))
    (fits : ∀ᶠ R in atTop,
      (recordMatrixRank (side R) : ℝ) ≤ M R ∧ q R ≤ (recordMatrixRank (side R + 1) : ℝ)) :
    Tendsto (fun R => Real.log (side R : ℝ) / Real.log R) atTop (𝓝 1) := by
  have hω : (0 : ℝ) < 9 / 4 := by norm_num
  have hexp := tendsto_log_recordMatrixRank_div_log
  let slope (n : ℕ) := Real.log (recordMatrixRank n : ℝ) / Real.log (n : ℝ)
  have plus : Tendsto (fun R => side R + 1) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_succ (side R)) grow
  have upper : Tendsto (fun R => (Real.log (M R) / Real.log R) / slope (side R)) atTop (𝓝 1) := by
    have h := hM.div (hexp.comp grow) hω.ne'
    rw [div_self hω.ne'] at h
    exact h
  have lower : Tendsto (fun R => (Real.log (q R) / Real.log R) / slope (side R + 1))
      atTop (𝓝 1) := by
    have h := hq.div (hexp.comp plus) hω.ne'
    rw [div_self hω.ne'] at h
    exact h
  have small : Tendsto (fun R => Real.log 2 / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun R => Real.log (side R : ℝ) / Real.log R)
    (by simpa only [sub_zero] using lower.sub small) upper
  · filter_upwards [positive, fits, grow.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℝ),
      (hexp.comp plus).eventually_const_lt hω] with R hp hf hn hR hs
    change 0 < slope (side R + 1) at hs
    have e : 0 < Real.log R := Real.log_pos hR
    have n : (1 : ℝ) < (side R : ℝ) := by exact_mod_cast hn
    have ns : (1 : ℝ) < ((side R + 1 : ℕ) : ℝ) := by push_cast; linarith
    have step : Real.log ((side R + 1 : ℕ) : ℝ) ≤ Real.log (side R : ℝ) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    have eq : (Real.log (recordMatrixRank (side R + 1) : ℝ) / Real.log R) / slope (side R + 1) =
        Real.log ((side R + 1 : ℕ) : ℝ) / Real.log R := by
      have hnz : Real.log (recordMatrixRank (side R + 1) : ℝ) ≠ 0 := by
        intro z; simp [slope, z] at hs
      dsimp [slope]
      field_simp [hnz, e.ne', (Real.log_pos ns).ne']
    change (Real.log (q R) / Real.log R) / slope (side R + 1) - Real.log 2 / Real.log R ≤ _
    have bound := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.log_le_log hp.1 hf.2) e.le) hs.le
    rw [eq] at bound
    linarith [div_le_div_of_nonneg_right step e.le,
      add_div (Real.log (side R : ℝ)) (Real.log 2) (Real.log R)]
  · filter_upwards [positive, fits, grow.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℝ),
      (hexp.comp grow).eventually_const_lt hω] with R hp hf hn hR hs
    have e : 0 < Real.log R := Real.log_pos hR
    change 0 < slope (side R) at hs
    have n : (1 : ℝ) < (side R : ℝ) := by exact_mod_cast hn
    have hnz : Real.log (recordMatrixRank (side R) : ℝ) ≠ 0 := by
      intro z; simp [slope, z] at hs
    have eq : (Real.log (recordMatrixRank (side R) : ℝ) / Real.log R) / slope (side R) =
        Real.log (side R : ℝ) / Real.log R := by
      dsimp [slope]
      field_simp [hnz, e.ne', (Real.log_pos n).ne']
    rw [← eq]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.log_le_log hp.2 hf.1) e.le) hs.le

end OmegaBridge.Discharge
