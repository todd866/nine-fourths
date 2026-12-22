import DimensionalUnification.Core.Heat
import DimensionalUnification.Core.Horizon

/-!
# Core 3 of 3, the chain: a quantum record, its heat, and Einstein's equation

One theorem in which each step is about what the step before it defines.

1. **Quantum.** A reversible copy (`copy`, an isometry) correlates a system with a record. The record's own state is then
   diagonal, with the Born weights on the diagonal (`record_is_diagonal`). `bornDist` is that diagonal.
2. **Heat.** Clearing the record costs heat, at least `kT` times its entropy: the second law for the process that takes
   `bornDist` to one blank state. What is paid beyond that is `waste`.
3. **Gravity.** If the area of a horizon counts what crossings register there, then no crossing wastes heat **exactly when**
   Einstein's equation holds (`einstein_iff_nothing_wasted`).

**What goes in** (the fields of `Registers`, and `S6.SpacetimeHorizonField`):
* `heat_eq`: the heat through the horizon is the heat of clearing the record of that crossing.
* `area_counts`: `η δA` is the entropy that the crossing registers.
* the horizon kinematics of `SpacetimeHorizonField`: flux, Unruh temperature, focusing, Bianchi identity, conserved `T`.

A result belongs in the core only if this theorem needs it. Everything else imports the core, and either derives one of the
inputs above or follows from the theorem.
-/

namespace DimensionalUnification.Chain

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6
open Matrix
open scoped ComplexConjugate

noncomputable section

/-! ## 1. Quantum: a reversible copy leaves a diagonal record -/

section Quantum

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The reversible copy `|i⟩ ↦ |i⟩|i⟩`, system first and record second. -/
def copy : Matrix (Ω × Ω) Ω ℂ := fun x i => if x = (i, i) then 1 else 0

/-- The copy is an isometry: it loses nothing. -/
theorem copy_isometry : ((copy : Matrix (Ω × Ω) Ω ℂ)ᴴ * (copy : Matrix (Ω × Ω) Ω ℂ) : Matrix Ω Ω ℂ) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, copy]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = (i, i)
    · have : x ≠ (j, j) := fun e => h (congrArg Prod.fst (hx.symm.trans e))
      simp [this]
    · simp [hx]

/-- The record's own state after the copy: the system is traced out. -/
def recordState (ψ : Ω → ℂ) : Matrix Ω Ω ℂ :=
  fun a b => ∑ s, (copy *ᵥ ψ) (s, a) * conj ((copy *ᵥ ψ) (s, b))

/-- The Born weights of a unit vector. -/
def bornDist (ψ : Ω → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1) : ProbDist Ω where
  prob i := Complex.normSq (ψ i)
  nonneg _ := Complex.normSq_nonneg _
  sum_eq_one := h

/-- **The record is diagonal, with the Born weights.** The coherences are gone from it although the copy is reversible. -/
theorem record_is_diagonal (ψ : Ω → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1) :
    recordState ψ = diagonal fun i => ((bornDist ψ h).prob i : ℂ) := by
  have key : ∀ s a, (copy *ᵥ ψ) (s, a) = if s = a then ψ a else 0 := by
    intro s a
    simp only [mulVec, dotProduct, copy, Prod.mk.injEq]
    by_cases hs : s = a
    · subst hs; simp
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬(s = i ∧ a = i) := fun e => hs (e.1.trans e.2.symm)
      simp [this]
  ext a b
  simp only [recordState, key, diagonal_apply, bornDist]
  by_cases hab : a = b
  · subst hab; simp [Complex.mul_conj]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s = a
    · have : s ≠ b := fun e => hab (hs.symm.trans e)
      simp [this]
    · simp [hs]

end Quantum

/-! ## 2. Heat: clearing the record -/

/-- One crossing: a quantum state is copied into a record, and the record is cleared against a bath. -/
structure Crossing (bath : ThermalBath) where
  n : ℕ
  ψ : Fin n → ℂ
  unit : ∑ i, Complex.normSq (ψ i) = 1
  blank : Fin n
  clear : ThermodynamicProcess (Fin n) bath
  starts : clear.initial = bornDist ψ unit
  ends : clear.final = ProbDist.pointMass blank

namespace Crossing

variable {bath : ThermalBath} (X : Crossing bath)

/-- The entropy that the crossing registers. -/
def registered : ℝ := shannonEntropy (bornDist X.ψ X.unit)

/-- The heat paid beyond the least possible. -/
def waste : ℝ := X.clear.heat - bath.kT * X.registered

/-- The second law: waste is never negative. -/
theorem waste_nonneg : 0 ≤ X.waste := by
  have h := X.clear.second_law
  rw [X.starts, X.ends, shannonEntropy_pointMass, sub_zero] at h
  exact sub_nonneg.mpr h

end Crossing

/-! ## 3. Gravity: Einstein's equation says that nothing is wasted -/

/-- The bath that a horizon supplies, at its Unruh temperature. -/
def horizonBath {d : ℕ} (H : HorizonGeometry d) : ThermalBath where
  kT := H.TU
  hkT := by
    rw [H.unruh_temp]
    exact div_pos (mul_pos H.ħ_pos H.κ_pos) (mul_pos two_pos Real.pi_pos)

/-- **The two inputs that join quantum, heat and geometry.** -/
structure Registers {M : Type*} {d : ℕ} (F : SpacetimeHorizonField M d) where
  /-- What crosses the horizon at `x` along the null direction `k`. -/
  crossing : ∀ x k, IsNull k → Crossing (horizonBath (F.horizon x))
  /-- The heat through the horizon is the heat of clearing the record. -/
  heat_eq : ∀ x k hk, (F.horizon x).deltaQ k = (crossing x k hk).clear.heat
  /-- Area counts what is registered. -/
  area_counts : ∀ x k hk, F.η * (F.horizon x).deltaA k = (crossing x k hk).registered

namespace Registers

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d} (R : Registers F)

/-- The waste of a crossing is the amount by which the Clausius relation fails. -/
theorem waste_eq (x : M) (k : Fin d → ℝ) (hk : IsNull k) :
    (R.crossing x k hk).waste =
      (F.horizon x).deltaQ k - (F.horizon x).TU * F.η * (F.horizon x).deltaA k := by
  rw [Crossing.waste, ← R.heat_eq, ← R.area_counts, mul_assoc]
  rfl

/-- **The chain.** Let area count what quantum crossings register. Then no crossing wastes heat exactly when Einstein's
equation holds, with one `Λ` and with `G = 1/(4ħη)`. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) :
    (∀ x k hk, (R.crossing x k hk).waste = 0) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  rw [← clausius_iff_einstein_standard hd F]
  simp only [R.waste_eq, sub_eq_zero]

end Registers

end

end DimensionalUnification.Chain

#print axioms DimensionalUnification.Chain.copy_isometry
#print axioms DimensionalUnification.Chain.record_is_diagonal
#print axioms DimensionalUnification.Chain.Registers.einstein_iff_nothing_wasted
