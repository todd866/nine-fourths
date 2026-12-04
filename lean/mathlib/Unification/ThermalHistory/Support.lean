import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace Unification.CosmologicalThermalMemory

open MeasureTheory Set Filter Topology

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
variable {E L : Set T} {f : T → ℝ} {K : T → T → ℝ} {q d : ℝ}

/-- A nonnegative feedback kernel uniformly bounded below on late times paired
with early times gives a quantitative amplification of the early weighted mass. -/
theorem separated_mass (hE : MeasurableSet E) (hL : MeasurableSet L)
    (hf : Integrable f μ) (positive : ∀ s, 0 ≤ f s) (hq : 0 ≤ q)
    (integrableKernel : ∀ t ∈ L, IntegrableOn (fun s => K t s * f s) E μ)
    (separates : ∀ t ∈ L, ∀ s ∈ E, d ≤ K t s)
    (dominates : ∀ t ∈ L, q * (∫ s in E, K t s * f s ∂μ) ≤ f t) :
    q * d * μ.real L * (∫ s in E, f s ∂μ) ≤ ∫ t in L, f t ∂μ := by
  have pointwise (t : T) (ht : t ∈ L) : q * (d * ∫ s in E, f s ∂μ) ≤ f t := by
    apply le_trans _ (dominates t ht)
    apply mul_le_mul_of_nonneg_left _ hq
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf.const_mul d).integrableOn (integrableKernel t ht) hE
      (fun s hs => mul_le_mul_of_nonneg_right (separates t ht s hs) (positive s))
  have h := setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn hL pointwise
  rw [setIntegral_const, smul_eq_mul] at h
  linarith only [h]

omit [IsFiniteMeasure μ] in
/-- The amplification bound controls the early fraction of the full normalization
even when the early and late sets leave an unobserved gap. -/
theorem early_fraction_bound (hL : MeasurableSet L) (apart : Disjoint E L)
    (hf : Integrable f μ) (positive : ∀ s, 0 ≤ f s)
    (total : 0 < ∫ t, f t ∂μ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (amplifies : q * d * μ.real L * (∫ s in E, f s ∂μ) ≤ ∫ t in L, f t ∂μ) :
    (∫ s in E, f s ∂μ) / (∫ t, f t ∂μ) ≤ 1 / (1 + q * d * μ.real L) := by
  have hu := setIntegral_le_integral (s := E ∪ L) hf (ae_of_all μ positive)
  rw [setIntegral_union apart hL hf.integrableOn hf.integrableOn] at hu
  have D : 0 < 1 + q * d * μ.real L := by positivity
  apply (div_le_div_iff₀ total D).2
  linarith only [hu, amplifies]

/-- For an actual Volterra equation the early-term bound follows by discarding the
nonnegative part of the integral outside E and its nonnegative source term. -/
theorem volterra_separated_mass {ν : Measure ℝ} [IsFiniteMeasure ν]
    {A B : Set ℝ} {y source : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hy : Integrable y ν)
    (positive : ∀ s, 0 ≤ y s) (hq : 0 ≤ q)
    (earlier : ∀ t ∈ B, A ⊆ Iic t) (hsource : ∀ t ∈ B, 0 ≤ source t)
    (kernelNonneg : ∀ t ∈ B, ∀ s ≤ t, 0 ≤ G t s)
    (integrablePast : ∀ t ∈ B, IntegrableOn (fun s => G t s * y s) (Iic t) ν)
    (separates : ∀ t ∈ B, ∀ s ∈ A, d ≤ G t s)
    (equation : ∀ t ∈ B, y t = source t + q * (∫ s in Iic t, G t s * y s ∂ν)) :
    q * d * ν.real B * (∫ s in A, y s ∂ν) ≤ ∫ t in B, y t ∂ν := by
  refine separated_mass hA hB hy positive hq
    (fun t ht => (integrablePast t ht).mono_set (earlier t ht)) separates ?_
  intro t ht
  have hsub := setIntegral_mono_set (s := A) (integrablePast t ht)
    ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all ν (fun s hs =>
      mul_nonneg (kernelNonneg t ht s hs) (positive s)))) (ae_of_all ν (earlier t ht))
  rw [equation t ht]
  linarith only [mul_le_mul_of_nonneg_left hsub hq, hsource t ht]

omit [IsFiniteMeasure μ] in
/-- A positive late mass and a uniform gain imply concentration away from E as the
feedback strength goes to infinity. Both integrals use the varying solution y(q). -/
theorem normalized_early_vanishes {y : ℝ → T → ℝ}
    (hL : MeasurableSet L) (apart : Disjoint E L) (hd : 0 < d) (mass : 0 < μ.real L)
    (hy : ∀ q ≥ 0, Integrable (y q) μ) (positive : ∀ q ≥ 0, ∀ s, 0 ≤ y q s)
    (total : ∀ q ≥ 0, 0 < ∫ t, y q t ∂μ)
    (amplifies : ∀ q ≥ 0, q * d * μ.real L * (∫ s in E, y q s ∂μ) ≤ ∫ t in L, y q t ∂μ) :
    Tendsto (fun q => (∫ s in E, y q s ∂μ) / ∫ t, y q t ∂μ) atTop (𝓝 0) := by
  have grows : Tendsto (fun q : ℝ => 1 + q * (d * μ.real L)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_mul_const (mul_pos hd mass))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun q : ℝ => 1 / (1 + q * d * μ.real L)) atTop (𝓝 0) by
      simpa only [one_div, mul_assoc, Pi.inv_def] using grows.inv_tendsto_atTop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
    exact div_nonneg (integral_nonneg (positive q hq)) (total q hq).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
    exact early_fraction_bound hL apart (hy q hq) (positive q hq) (total q hq) hq hd.le
      (amplifies q hq)

/-- For a finite positive history carried by [a,b] with b in its support, the
weighted fraction before every r < b tends to zero. No atom at b is required.
The kernel needs strict positivity only between distinct ordered epochs. -/
theorem concentration_at_last_support {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (carried : ∀ᵐ t ∂ν, t ∈ Icc a b) (last : b ∈ ν.support)
    {y : ℝ → ℝ → ℝ} {source : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (continuousKernel : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Icc a b ×ˢ Icc a b))
    (strictKernel : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, s < t → 0 < G t s)
    (kernelNonneg : ∀ t ∈ Icc a b, ∀ s ≤ t, 0 ≤ G t s)
    (sourceNonneg : ∀ t ∈ Icc a b, 0 ≤ source t)
    (hy : ∀ q ≥ 0, Integrable (y q) ν) (positive : ∀ q ≥ 0, ∀ s, 0 ≤ y q s)
    (total : ∀ q ≥ 0, 0 < ∫ s, y q s ∂ν)
    (integrablePast : ∀ q ≥ 0, ∀ t ∈ Icc a b, IntegrableOn (fun s => G t s * y q s) (Iic t) ν)
    (equation : ∀ q ≥ 0, ∀ t ∈ Icc a b, y q t = source t + q * (∫ s in Iic t, G t s * y q s ∂ν)) :
    ∀ r < b, Tendsto (fun q => (∫ s in Iic r, y q s ∂ν) / ∫ t, y q t ∂ν) atTop (𝓝 0) := by
  intro r hr
  have same : (Iic r : Set ℝ) =ᵐ[ν] Icc a r := by
    filter_upwards [carried] with t ht
    exact ⟨fun h => ⟨ht.1, h⟩, fun h => h.2⟩
  simp_rw [setIntegral_congr_set same]
  by_cases har : a ≤ r
  · let l := (r+b)/2
    have hrl : r < l := by dsimp [l]; linarith
    have hlb : l < b := by dsimp [l]; linarith
    have late (t : ℝ) (ht : t ∈ Icc l b) : t ∈ Icc a b := ⟨har.trans (hrl.le.trans ht.1), ht.2⟩
    have early (s : ℝ) (hs : s ∈ Icc a r) : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.le⟩
    have ker := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc l b ×ˢ Icc a r)).exists_forall_le'
      (continuousKernel.mono (fun z hz => ⟨late z.1 hz.1, early z.2 hz.2⟩))
      (fun z hz => strictKernel z.1 (late z.1 hz.1) z.2 (early z.2 hz.2)
        ((hz.2.2.trans_lt hrl).trans_le hz.1.1))
    obtain ⟨d, hd, bound⟩ := ker
    have pos : 0 < ν (Ioi l) := (Measure.mem_support_iff_forall b).1 last _ (Ioi_mem_nhds hlb)
    have sub : (Ioi l : Set ℝ) ≤ᵐ[ν] Icc l b := by
      filter_upwards [carried] with t ht
      exact fun h => ⟨h.le, ht.2⟩
    have mass : 0 < ν.real (Icc l b) :=
      ENNReal.toReal_pos (pos.trans_le (measure_mono_ae sub)).ne' (measure_ne_top _ _)
    apply normalized_early_vanishes measurableSet_Icc
      (show Disjoint (Icc a r) (Icc l b) from by
        rw [disjoint_left]
        intro x hx hxl
        exact hrl.not_ge ((mem_Icc.mp hxl).1.trans (mem_Icc.mp hx).2))
      hd mass hy positive total
    intro q hq
    exact volterra_separated_mass measurableSet_Icc measurableSet_Icc (hy q hq) (positive q hq) hq
      (fun _ ht _ hs => hs.2.trans (hrl.le.trans ht.1)) (fun t ht => sourceNonneg t (late t ht))
      (fun t ht => kernelNonneg t (late t ht)) (fun t ht => integrablePast q hq t (late t ht))
      (fun t ht s hs => bound (t,s) ⟨ht, hs⟩) (fun t ht => equation q hq t (late t ht))
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge har)]

end Unification.CosmologicalThermalMemory
