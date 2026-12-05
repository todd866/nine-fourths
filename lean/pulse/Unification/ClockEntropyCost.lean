import Unification.Landauer

/-!
# Entropy cost of resolving clock rates

The averaging-time model, constant-frequency tick count, and per-tick entropy floor
are explicit premises. The resulting entropy lower bound scales as `1 / δ ^ 2`.

**Reading.** One oscillator measuring another pays in exported distinctions. Finer timing
exists in the model and costs quadratically in the inverse rate difference.
-/

namespace Unification.ClockEntropyCost

/-- Minimum averaging time in the inverse-square resolution model. -/
noncomputable def minTime (σ₀ δ : ℝ) : ℝ := (σ₀ / δ) ^ 2

/-- The averaging time `τ` meets the model's threshold for resolving `δ` at stability `σ₀`. -/
def ResolvesRate (σ₀ δ τ : ℝ) : Prop := minTime σ₀ δ ≤ τ

/-- At frequency `f`, averaging for time `τ` requires at least `f * τ` ticks. Ticks are
represented by a real count so the lower bound also applies when the count is rounded up. -/
structure AveragingTicks (f τ ticks : ℝ) : Prop where
  ticks_ge : f * τ ≤ ticks

/-- A positive entropy floor `ΔS` per tick, expressed in cumulative form for a run of
`ticks` ticks. Both `ΔS` and the run's entropy are measured in units of `k_B`.

Motivated by [Erker et al., PRX 7, 031022 (2017)](https://doi.org/10.1103/PhysRevX.7.031022)
and [Pearson et al., PRX 11, 021029 (2021)](https://doi.org/10.1103/PhysRevX.11.021029). -/
structure EntropyPerTick (ΔS : ℝ) (entropy : ℝ → ℝ) : Prop where
  pos : 0 < ΔS
  entropy_ge : ∀ {ticks : ℝ}, 0 ≤ ticks → ΔS * ticks ≤ entropy ticks

/-- The entropy lower bound from averaging for the minimum required time. -/
noncomputable def entropyCost (ΔS f σ₀ δ : ℝ) : ℝ := ΔS * f * minTime σ₀ δ

/-- Any run that resolves the rate difference dissipates at least `ΔS * f * (σ₀ / δ)^2`. -/
theorem entropy_to_resolve {ΔS f σ₀ δ τ ticks : ℝ} {entropy : ℝ → ℝ}
    (loss : EntropyPerTick ΔS entropy) (hf : 0 ≤ f)
    (resolution : ResolvesRate σ₀ δ τ) (averaging : AveragingTicks f τ ticks) :
    entropyCost ΔS f σ₀ δ ≤ entropy ticks := by
  have hτ : minTime σ₀ δ ≤ τ := resolution
  have hticks := (mul_le_mul_of_nonneg_left hτ hf).trans averaging.ticks_ge
  have hticks_nonneg : 0 ≤ ticks :=
    (mul_nonneg hf (sq_nonneg (σ₀ / δ))).trans hticks
  calc
    entropyCost ΔS f σ₀ δ = ΔS * (f * minTime σ₀ δ) := mul_assoc _ _ _
    _ ≤ ΔS * ticks := mul_le_mul_of_nonneg_left hticks loss.pos.le
    _ ≤ entropy ticks := loss.entropy_ge hticks_nonneg

/-- Dividing a positive rate difference by `k` multiplies the entropy floor by `k²`. -/
theorem entropy_scale {ΔS f σ₀ δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    entropyCost ΔS f σ₀ (δ / k) = k ^ 2 * entropyCost ΔS f σ₀ δ := by
  unfold entropyCost minTime
  field_simp [hδ.ne', hk.ne']

/-- At fixed positive frequency and stability, each finite entropy budget excludes
some positive rate difference. -/
theorem no_free_resolution {ΔS f σ₀ : ℝ} {entropy : ℝ → ℝ}
    (loss : EntropyPerTick ΔS entropy) (hf : 0 < f) (hσ₀ : 0 < σ₀) (B : ℝ) :
    ∃ δ > 0, ∀ {τ ticks : ℝ}, ResolvesRate σ₀ δ τ → AveragingTicks f τ ticks →
      B < entropy ticks := by
  let k := max 0 (B / (ΔS * f)) + 1
  have hk_one : 1 ≤ k := by
    dsimp [k]
    linarith [le_max_left (0 : ℝ) (B / (ΔS * f))]
  have hk : 0 < k := zero_lt_one.trans_le hk_one
  have hratio : B / (ΔS * f) < k := by
    dsimp [k]
    linarith [le_max_right (0 : ℝ) (B / (ΔS * f))]
  have hk_sq : k ≤ k ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hk_one hk.le
  have hcost : B < k ^ 2 * (ΔS * f) :=
    (div_lt_iff₀ (mul_pos loss.pos hf)).mp (hratio.trans_le hk_sq)
  refine ⟨σ₀ / k, div_pos hσ₀ hk, ?_⟩
  intro τ ticks resolution averaging
  apply lt_of_lt_of_le _ (entropy_to_resolve loss hf.le resolution averaging)
  rw [entropy_scale hσ₀ hk]
  simpa [entropyCost, minTime, hσ₀.ne'] using hcost

open Landauer

/-- Heat floor `Q = k_B * T * S` for a normalized entropy drop of at least `S`. -/
noncomputable def heatCost (bath : ThermalBath) (S : ℝ) : ℝ := bath.kT * S

/-- A finite process that drops at least `S` units of normalized system entropy delivers
at least `k_B * T * S` heat to the bath, by `Landauer.heat_ge_of_second_law`. -/
theorem landauer_heat {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) {S : ℝ}
    (hS : S ≤ shannonEntropy proc.initial - shannonEntropy proc.final) :
    heatCost bath S ≤ proc.heat :=
  (mul_le_mul_of_nonneg_left hS bath.kT_pos.le).trans (heat_ge_of_second_law proc)

/-- When a finite process drops at least the run's normalized entropy, the resolution
entropy floor gives a lower bound on the heat delivered to the bath. -/
theorem landauer_heat_to_resolve {Ω : Type*} [Fintype Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath)
    {ΔS f σ₀ δ τ ticks : ℝ} {entropy : ℝ → ℝ}
    (loss : EntropyPerTick ΔS entropy) (hf : 0 ≤ f)
    (resolution : ResolvesRate σ₀ δ τ) (averaging : AveragingTicks f τ ticks)
    (hS : entropy ticks ≤ shannonEntropy proc.initial - shannonEntropy proc.final) :
    heatCost bath (entropyCost ΔS f σ₀ δ) ≤ proc.heat :=
  landauer_heat proc ((entropy_to_resolve loss hf resolution averaging).trans hS)

/-- At fixed bath temperature, the heat floor for the resolution entropy floor scales
by the same factor `k²`. -/
theorem landauer_heat_scale (bath : ThermalBath) {ΔS f σ₀ δ k : ℝ}
    (hδ : 0 < δ) (hk : 0 < k) :
    heatCost bath (entropyCost ΔS f σ₀ (δ / k)) =
      k ^ 2 * heatCost bath (entropyCost ΔS f σ₀ δ) := by
  rw [heatCost, entropy_scale hδ hk, heatCost, mul_left_comm]

#print axioms entropy_to_resolve
#print axioms entropy_scale
#print axioms no_free_resolution
#print axioms landauer_heat
#print axioms landauer_heat_to_resolve
#print axioms landauer_heat_scale

end Unification.ClockEntropyCost
