import Unification.DeSitterM.Frontier
import Unification.RegistrationHeat.WholePrime
import Unification.LambdaWitness

/-!
# The frontier de Sitter vacuum read as a whole

De Luca, Silverstein and Torroba (arXiv:2612.30255; census `docs/DESITTER_M_CENSUS.md`) stabilise eleven fields (seven
internal lengths, three shears and a wall amplitude) at a configuration of positive energy; two bulk axions and a wall
Wilson angle stay flat at this order (p. 8). READING (premise 2): these are
degrees of freedom; the paper's compact directions are not places. The four-dimensional record sees only the energy
locked into their configuration at the minimum, a vacuum energy `V`, with stress `T = -V η` (`vacuumStress`).

The curvature of de Sitter space with observed constant `Λ` is `G = -Λ η`. Einstein's equation `G + Λ_c η = α T` fixes
only `Λ = Λ_c + α V`. `Whole.Charge` is what places `V` on the matter side: it reads `V` as the heat the matter takes in
each frame. `Whole.charge_of_conformal` does not cover `T = -V η`, so here `Charge` is an assumption, as in `whole_iff`.

1. **`vacuum_whole_iff`.** A whole of prime oscillators with curvature `-(Λ_c + α V) η` and matter `-V η`, meeting all
   three assumptions of `Whole.consequences`, exists if and only if `V ≥ 0`.
2. **`vacuum_reading`.** In any whole with `G = -Λ η`, `T = -V η` and the three assumptions: `V ≥ 0`; the cuts' own
   cosmological values tend to `Λ - α V`, which is at most `Λ`; and every cut lies above that limit up to its two
   reading errors (`Whole.one_side`).
3. **`finite_sector_vacuum`.** If the matter's charge is carried by a finite sector (the hypothesis of
   `CutStationarity.finite_charge_forces_vacuum`), the matter of a whole is a vacuum stress `-V η` with `V ≥ 0`.
4. **`witness_whole`.** At the one point of `LambdaWitness.region` with `Λ > 0`, for every split `Λ = Λ_c + α V` with
   `V ≥ 0`, a whole of prime oscillators has that geometry's Einstein tensor, matter `-V η`, and cuts tending to `Λ_c`.
   This is a statement at one point; the region has one point.
5. **`frontier_whole`.** The minimum of `stability12`, with its energy converted to an energy density by any positive
   unit, is the charge of such a whole, whose cuts tend to any chosen `Λ_c` (READING: locked energy).

READING. A positive `Λ` is energy locked into the configuration of the compact degrees of freedom (premise 22). Its sign
is the sign of heat that the matter takes from the hotter links (`Whole.energy_nonneg`), so locked vacuum energy is never
negative. A finite set of degrees of freedom can lock in only vacuum energy (`finite_sector_vacuum`), and so can only
raise the observed constant above the cuts' own value. An anti-de Sitter minimum, `V < 0`, cannot be carried as locked
energy; it sits in a whole only through the cuts' comparison values. The paper's negative contributions, OM5 tension and
Casimir energy, are admissible because only their total is locked: the test `V₀ - ε > 0` of (5.31) is the condition for
the minimum's energy to be charge.
-/

noncomputable section

namespace Unification.DeSitterM

open Matrix Filter Topology
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm minkowskiTrace newtonG)
open Unification.EntanglementEquilibrium (IsRestFrame isRestFrame_time)
open Unification.RegistrationCore
open Unification.RegistrationCore.FoldThermo (Config gibbs cutEnergy)

/-- The stress of a vacuum energy `V`: `T = -V η`. -/
def vacuumStress (d : ℕ) (V : ℝ) : Matrix (Fin d) (Fin d) ℝ := (-V) • minkowskiMatrix d

/-- Every rest frame reads the vacuum energy `V`. -/
theorem vacuumStress_rest {d : ℕ} (V : ℝ) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (vacuumStress d V *ᵥ u) = V := by
  rw [vacuumStress, Matrix.smul_mulVec, dotProduct_smul, show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 from hu.1,
    smul_eq_mul]
  ring

/-- **A vacuum energy is the charge of a whole exactly when it is not negative.** -/
theorem vacuum_whole_iff {d : ℕ} (hd : 2 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 < β) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (Λc V : ℝ) :
    (∃ W : Whole d (fun _ => Config S N) (fun _ => Config S N), (∀ n, (W.ball n).ρ = gibbs (cutEnergy S N) β) ∧
      (W.G = (-(Λc + 8 * Real.pi * newtonG ħ η * V)) • minkowskiMatrix d ∧ W.T = vacuumStress d V ∧ W.ħ = ħ ∧
        W.η = η) ∧ W.Area ∧ W.Charge ∧ W.OneTemperature) ↔ 0 ≤ V := by
  refine (Whole.whole_iff hd hS hN hβ ((minkowskiMatrix_isSymm d).smul _) ((minkowskiMatrix_isSymm d).smul _) hħ
    hη).trans ⟨fun ⟨_, h⟩ => ?_, fun hV => ⟨⟨Λc, ?_⟩, fun u hu => ?_⟩⟩
  · have h0 := vacuumStress_rest V (isRestFrame_time hd)
    unfold vacuumStress at h0
    linarith [h _ (isRestFrame_time hd)]
  · rw [smul_smul, ← add_smul]
    congr 1
    ring
  · have h0 := vacuumStress_rest V hu
    unfold vacuumStress at h0
    linarith

variable {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)]

/-- **The observed `Λ`, the vacuum energy and the cuts.** In a whole with curvature `-Λ η` (de Sitter when `Λ > 0`),
vacuum matter `-V η` and the three assumptions, `V ≥ 0`, the cuts' own cosmological values tend to `Λ - α V ≤ Λ`, and every cut lies
above that limit up to its two reading errors. -/
theorem vacuum_reading {d : ℕ} (hd : 2 ≤ d) (W : Whole d A M) {Λ V : ℝ} (hG : W.G = (-Λ) • minkowskiMatrix d)
    (hT : W.T = vacuumStress d V) (area : W.Area) (charge : W.Charge) (one : W.OneTemperature) :
    0 ≤ V ∧ Tendsto W.lam atTop (𝓝 (Λ - W.α * V)) ∧ Λ - W.α * V ≤ Λ ∧
      ∀ n u, IsRestFrame u → Λ - W.α * V - W.areaErr n u - W.α * W.chargeErr n u ≤ W.lam n := by
  obtain ⟨⟨Λ', hl, h, -, hside⟩, -, -, -, -, hT0, -, -⟩ := W.consequences hd area charge one
  have hu0 := isRestFrame_time hd
  have hV : 0 ≤ V := by
    have := hT0 _ hu0
    rwa [hT, vacuumStress_rest V hu0] at this
  have hΛ : Λ' = Λ - W.α * V := by
    have q := W.quad_of_eq h hu0
    have e : W.G - W.α • W.T = (-(Λ - W.α * V)) • minkowskiMatrix d := by
      rw [hG, hT, vacuumStress, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [e, Matrix.smul_mulVec, dotProduct_smul, show _ ⬝ᵥ (minkowskiMatrix d *ᵥ _) = -1 from hu0.1,
      smul_eq_mul] at q
    linarith
  subst hΛ
  exact ⟨hV, hl, by nlinarith [W.α_pos], hside⟩

/-- **A finite sector can lock in only a vacuum energy, and not a negative one.** If in every rest frame some state of a
finite sector changes a charge `K` by `coef · (uᵀ T u + X)`, the matter of a whole meeting `Charge` and `OneTemperature`
is `-V η` with `V ≥ 0`. -/
theorem finite_sector_vacuum {d : ℕ} (hd : 2 ≤ d) (W : Whole d A M) (charge : W.Charge) (one : W.OneTemperature)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X coef : ℝ) (hcoef : 0 < coef) (ρ : MeasurementAsErasure.DensityMatrix ι)
    (K : Matrix ι ι ℂ) (σ : (Fin d → ℝ) → MeasurementAsErasure.DensityMatrix ι)
    (h : ∀ u, IsRestFrame u →
      ((σ u).mat * K).trace.re - (ρ.mat * K).trace.re = coef * (u ⬝ᵥ (W.T *ᵥ u) + X)) :
    ∃ V, 0 ≤ V ∧ W.T = vacuumStress d V := by
  obtain ⟨c, hc⟩ := CutStationarity.finite_charge_forces_vacuum hd W.T W.T_symm X coef hcoef ρ K σ h
  have hv : W.T = vacuumStress d (-c) := by rw [hc, vacuumStress, neg_neg]
  refine ⟨-c, ?_, hv⟩
  have := W.energy_nonneg hd charge one (isRestFrame_time hd)
  rwa [hv, vacuumStress_rest _ (isRestFrame_time hd)] at this

/-- **`LambdaWitness`'s geometry as a whole.** At the one point of the region with constant `Λ`, for every split
`Λ = Λ_c + α V` with `V ≥ 0`, a whole of prime oscillators has that geometry's Einstein tensor, vacuum matter `-V η`, the
three assumptions, and cuts whose own values tend to `Λ_c`. -/
theorem witness_whole {d : ℕ} (hd : 3 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) {Λ Λc V : ℝ}
    (hsplit : Λ = Λc + 8 * Real.pi * newtonG ħ η * V) (hV : 0 ≤ V) (x : PUnit) :
    ∃ W : Whole (d + 1) (fun _ => Config S N) (fun _ => Config S N),
      W.G = (LambdaWitness.region (d + 1) (LambdaWitness.coeff d Λ)).R x -
        ((1 / 2 : ℝ) * minkowskiTrace ((LambdaWitness.region (d + 1) (LambdaWitness.coeff d Λ)).R x)) •
          minkowskiMatrix (d + 1) ∧
      W.T = vacuumStress (d + 1) V ∧ W.Area ∧ W.Charge ∧ W.OneTemperature ∧ Tendsto W.lam atTop (𝓝 Λc) := by
  have hE := LambdaWitness.einstein hd Λ 0 x
  rw [zero_smul] at hE
  have hG : (LambdaWitness.region (d + 1) (LambdaWitness.coeff d Λ)).R x -
      ((1 / 2 : ℝ) * minkowskiTrace ((LambdaWitness.region (d + 1) (LambdaWitness.coeff d Λ)).R x)) •
        minkowskiMatrix (d + 1) = (-Λ) • minkowskiMatrix (d + 1) := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hE
  obtain ⟨W, -, ⟨hWG, hWT, hħ', hη'⟩, area, charge, one⟩ :=
    (vacuum_whole_iff (d := d + 1) (by omega) hS hN hβ hħ hη Λc V).mpr hV
  rw [← hsplit] at hWG
  obtain ⟨-, hl, -, -⟩ := vacuum_reading (d := d + 1) (by omega) W hWG hWT area charge one
  have hα : W.α = 8 * Real.pi * newtonG ħ η := by rw [Whole.α, hħ', hη']
  refine ⟨W, hWG.trans hG.symm, hWT, area, charge, one, ?_⟩
  rwa [hα, hsplit, add_sub_cancel_right] at hl

/-- **The frontier minimum as the charge of a whole.** Under the inputs of `stability12`, the energy has a local minimum `z` with
`V z > 10⁻³` in the paper's units; read as an energy density through any positive unit `κ`, it is the charge of a whole
of prime oscillators with curvature `-(Λ_c + α κ V z) η` and cuts tending to `Λ_c`, for every real `Λ_c`; it is de Sitter
when `Λ_c + α κ V z > 0`, in particular for every `Λ_c ≥ 0`. -/
theorem frontier_whole {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂] (c : Comparison E₁ E₂)
    (hj₁ : c.j₁ ≤ 4e-7 + 7.32e-9) (hj₂ : c.j₂ ≤ Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) * 1e-6)
    (hM₁ : 0.98 - 0.000077 ≤ c.M₁₁) (hM₂ : 0.995 * (0.35668 - 0.03833 - 0.00093) ≤ c.M₂₂)
    (hm : c.m ≤ 0.000552 + 0.05071) (hR₁ : c.R₁ = 4.5e-6) (hR₂ : c.R₂ = 7.65e-5)
    (hE : |c.E₀ - (0.9993348175 - 0.9983279761)| ≤ 4.4e-9) {κ : ℝ} (hκ : 0 < κ)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (Λc : ℝ) :
    ∃ z : E₁ × E₂, IsLocalMin c.V z ∧ 1 / 1000 < c.V z ∧
      ∃ W : Whole d (fun _ => Config S N) (fun _ => Config S N),
        W.G = (-(Λc + 8 * Real.pi * newtonG ħ η * (κ * c.V z))) • minkowskiMatrix d ∧
        W.T = vacuumStress d (κ * c.V z) ∧ W.Area ∧ W.Charge ∧ W.OneTemperature ∧ Tendsto W.lam atTop (𝓝 Λc) := by
  obtain ⟨z, -, -, hloc, hpos⟩ := stability12 c hj₁ hj₂ hM₁ hM₂ hm hR₁ hR₂ hE
  obtain ⟨W, -, ⟨hG, hT, hħ', hη'⟩, area, charge, one⟩ :=
    (vacuum_whole_iff hd hS hN hβ hħ hη Λc (κ * c.V z)).mpr (by positivity)
  obtain ⟨-, hl, -, -⟩ := vacuum_reading hd W hG hT area charge one
  have hα : W.α = 8 * Real.pi * newtonG ħ η := by rw [Whole.α, hħ', hη']
  rw [hα, add_sub_cancel_right] at hl
  exact ⟨z, hloc, hpos, W, hG, hT, area, charge, one, hl⟩

end Unification.DeSitterM

#print axioms Unification.DeSitterM.vacuumStress_rest
#print axioms Unification.DeSitterM.vacuum_whole_iff
#print axioms Unification.DeSitterM.vacuum_reading
#print axioms Unification.DeSitterM.finite_sector_vacuum
#print axioms Unification.DeSitterM.witness_whole
#print axioms Unification.DeSitterM.frontier_whole
