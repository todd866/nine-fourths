import Unification.Moonshine.GradedCount
import Unification.LyapunovExponentAccounting
import Unification.MeshBridge
import Unification.OmegaUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The nine-fourths law as coefficient growth of a graded count. -/

namespace Unification.Moonshine

open Filter Topology LyapunovExponentAccounting
open scoped DirectSum

/-- A graded record of a cascade, with each cut a finite set of cells. -/
structure CascadeCuts where
  cell : ℕ → Type
  [finite : ∀ n, Fintype (cell n)]

attribute [instance] CascadeCuts.finite

def CascadeCuts.count (A : CascadeCuts) (n : ℕ) : ℕ := Fintype.card (A.cell n)

/-- One independent coordinate per cell. -/
def CascadeCuts.whole (A : CascadeCuts) (K : Type*) [Field K] : GradedWhole K where
  cut n := A.cell n → K

noncomputable def CascadeCuts.series (A : CascadeCuts) : PowerSeries ℤ :=
  (A.whole ℚ).series

theorem CascadeCuts.coeff_series (A : CascadeCuts) (n : ℕ) :
    A.series.coeff n = (A.count n : ℤ) := by
  rw [CascadeCuts.series, GradedWhole.coeff_series]
  exact congrArg (Nat.cast : ℕ → ℤ) (Module.finrank_pi ℚ)

/-- The observable exponent of a series is the logarithmic growth of its coefficients. -/
def SeriesHasExponent (s : PowerSeries ℤ) (a : ℝ) : Prop :=
  HasExponent (fun n ↦ (s.coeff n : ℝ)) a

theorem CascadeCuts.series_hasExponent_iff (A : CascadeCuts) (a : ℝ) :
    SeriesHasExponent A.series a ↔ HasExponent (fun n ↦ (A.count n : ℝ)) a := by
  simp [SeriesHasExponent, A.coeff_series]

private theorem exponent_of_ratio {f g : ℕ → ℝ} {a c : ℝ}
    (hg : HasExponent g a) (hc : 0 < c)
    (hr : Tendsto (fun n ↦ f n / g n) atTop (𝓝 c)) :
    HasExponent f a := by
  have hp : ∀ᶠ n in atTop, 0 < f n / g n := hr.eventually (lt_mem_nhds hc)
  have hl : Tendsto (fun n ↦ Real.log (f n / g n)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hr
  have hzero : HasExponent (fun n ↦ f n / g n) 0 :=
    ⟨hp, hl.div_atTop tendsto_log_natCast_atTop⟩
  have hprod := exponent_mul hzero hg
  refine (hprod.congr' ?_).congr_exp (zero_add a)
  filter_upwards [hg.eventually_pos] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- The asymptotic cell law `count(n) ~ c n^a` gives polynomial growth of the coefficients
and recovers `a` as their logarithmic exponent. -/
theorem CascadeCuts.series_of_power_law (A : CascadeCuts) {a c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n ↦ (A.count n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c)) :
    SeriesHasExponent A.series a ∧
      ∀ᶠ n : ℕ in atTop, (A.series.coeff n : ℝ) ≤ (c + 1) * (n : ℝ) ^ a := by
  refine ⟨(A.series_hasExponent_iff a).2 (exponent_of_ratio (exponent_pow_const a) hc h), ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (show c < c + 1 by linarith)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) a
  simpa [A.coeff_series, Int.cast_natCast, mul_comm] using ((div_lt_iff₀ hp).mp hn).le

/-- A concrete integer cell model, obtained by taking the ceiling of the nine-fourths law. -/
noncomputable def nineFourthsCuts : CascadeCuts where
  cell n := Fin ⌈(n : ℝ) ^ ((9 : ℝ) / 4)⌉₊

theorem nineFourths_count_law :
    Tendsto (fun n : ℕ ↦ (nineFourthsCuts.count n : ℝ) / (n : ℝ) ^ ((9 : ℝ) / 4))
      atTop (𝓝 1) := by
  let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((9 : ℝ) / 4)
  have ht : Tendsto p atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (9 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n ↦ (nineFourthsCuts.count n : ℝ) / p n) atTop (𝓝 1)
  have hu : Tendsto (fun n ↦ 1 + 1 / p n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hp
    have he : (nineFourthsCuts.count n : ℝ) = (⌈p n⌉₊ : ℝ) := by
      exact congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
    rw [he, le_div_iff₀ hp, one_mul]
    exact Nat.le_ceil _
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hp
    have he : (nineFourthsCuts.count n : ℝ) = (⌈p n⌉₊ : ℝ) := by
      exact congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
    rw [he, div_le_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    exact (Nat.ceil_lt_add_one hp.le).le

theorem nineFourths_series_exponent :
    SeriesHasExponent nineFourthsCuts.series ((9 : ℝ) / 4) :=
  (nineFourthsCuts.series_of_power_law zero_lt_one nineFourths_count_law).1

/-- If actual counts track the mesh volume supplied by the K41 ledger, the count series
has exponent `(9/4) a` when the Reynolds numbers have exponent `a` in the grading index. -/
theorem CascadeCuts.series_from_ledger (A : CascadeCuts)
    (L : ℕ → K41FromLedger.CascadeCutoffLedger) {a c : ℝ}
    (hRe : HasExponent (fun n ↦ (L n).reynolds) a) (hc : 0 < c)
    (h : Tendsto (fun n ↦ (A.count n : ℝ) / MeshBridge.kolmogorovCells (L n))
      atTop (𝓝 c)) :
    SeriesHasExponent A.series (((9 : ℝ) / 4) * a) := by
  have hmesh : HasExponent (fun n ↦ MeshBridge.kolmogorovCells (L n)) (((9 : ℝ) / 4) * a) := by
    refine ⟨Eventually.of_forall fun n ↦ MeshBridge.kolmogorovCells_pos (L n), ?_⟩
    convert hRe.tendsto_log.const_mul ((9 : ℝ) / 4) using 1
    ext n
    change Real.log (MeshBridge.kolmogorovCells (L n)) / Real.log (n : ℝ) = _
    rw [(MeshBridge.kolmogorov_cells_eq (L n)).1,
      Real.log_rpow (L n).reynolds_pos, mul_div_assoc]
  exact (A.series_hasExponent_iff _).2 (exponent_of_ratio hmesh hc h)

/-- CONJECTURE. Do the `ω = 9/4` matrix-rank count and the cascade count arise from two
gradings of one whole? A candidate must supply an algebraic grade for each side length,
a cascade grade for each cut, and a common whole receiving both graded decompositions.
These are the graded linear data to be explained by a correspondence. -/
structure NineFourthsCommonWhole (A : CascadeCuts) where
  omega_eq : OmegaUpper.separatedOmega ℝ = (9 : ℝ) / 4
  algebraic : GradedWhole ℝ
  rank_eq : ∀ n, Module.finrank ℝ (algebraic.cut n) = Whole.separatedRank ℝ n
  carrier : Type
  [addGroup : AddCommGroup carrier]
  [module : Module ℝ carrier]
  algebraicDecomposition : (⨁ n, algebraic.cut n) ≃ₗ[ℝ] carrier
  cascadeDecomposition : (⨁ n, (A.whole ℝ).cut n) ≃ₗ[ℝ] carrier
  cascadeExponent : SeriesHasExponent A.series ((9 : ℝ) / 4)

#print axioms CascadeCuts.coeff_series
#print axioms CascadeCuts.series_hasExponent_iff
#print axioms exponent_of_ratio
#print axioms CascadeCuts.series_of_power_law
#print axioms nineFourths_count_law
#print axioms nineFourths_series_exponent
#print axioms CascadeCuts.series_from_ledger

end Unification.Moonshine
