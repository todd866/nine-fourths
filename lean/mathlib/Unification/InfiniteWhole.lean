import Whole.BlockMul
import Whole.CutsVsWhole
import Whole.SeparatingTest
import Unification.Triads
import Unification.CodeShadow
import Unification.Registration
import Unification.CodeTiming
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Continuum Fluid Whole Has No Finite Record (Infinite-Matrix Law, Measurement Time, and Synchronisation)

The full 3D Fourier triad law on finitely supported modes over `ℤ³` and
matrix multiplication on finitely supported `ℕ × ℕ` arrays each have unbounded
separated-product border rank.

Every finite `u(2m)` Zeitlin matrix-fluid bracket contains `m × m` matrix
multiplication `T_m` as a linear restriction. The infinite matrix multiplication
law also contains every `T_m`. On the Fourier side, each finite wavevector
truncation embeds into the full finitely supported law. These are restriction
results for the two families.

Because `T_m` has border rank at least `m² + 1` for every `m ≥ 2` and the decoupled `3^t`-scaled
3D solenoidal Fourier triad truncations have border rank at least `2m + 1` for every `m ≥ 1`,
every finite separated-product record is strictly a **cut** of the continuum whole:
- **No finite record (`(J3)`, `(J4)`)**: neither the full `ℤ³` Fourier triad law nor infinite
  `ℕ × ℕ` matrix multiplication has finite separated-product rank or finite border rank
  (`borderRank = ⊤`).
- **Unbounded thermodynamic cost (`(J5)`)**: under Landauer's principle
  (`Unification.Registration.Registrar`), the heat required to register separated-product records
  of the truncations exceeds every finite bound `Q : ℝ`.
- **Unbounded measurement time (`(J6)`)**: at any bounded registration bandwidth
  `B > 0` and for every time bound, a finite Fourier truncation exceeds that
  bound for any separated-product record written within the bandwidth.
- **Synchronisation invariants (`(J7)`)**: leg-wise invertible linear equivalences
  preserve border rank and separating-witness existence. On slice triples the
  obstruction is preserved in the sense specified by `SliceSync` and
  `BaseSliceSync`. An empty record costs zero heat under the registrar model.

Mathematically, this is what "upstream of spacetime" means: spacetime holds only finite records
(cuts) of an infinite-dimensional whole whose continuum law cannot be written in finitely many
separated products — the very same obstruction that makes the continuum limit hard.

## Main Results
- **(J1) Restriction**: `truncTriadLaw_isRestriction`, `truncSymTriadLaw_isRestriction`,
  `truncTriadLaw_borderRank_mono`, `truncSymTriadLaw_borderRank_mono`,
  `truncTriadLaw_isRestriction_full`, `truncSymTriadLaw_isRestriction_full`,
  `truncSymTriadLaw_borderRank_le_full`.
- **(J2) Unbounded rank**: `blockSlices_separatingTest_ne_zero`, `blockTrunc_sym_borderRank_ge`,
  `blockTrunc_raw_borderRank_ge`, `truncations_borderRank_unbounded`,
  `matMulLaw_isRestriction_matCommLaw`, `matMulLaw_isRestriction_zeitlinLaw`,
  `matCommLaw_borderRank_ge`, `zeitlinLaw_borderRank_ge`.
- **(J3) No finite record (continuum fluid)**: `fullSymTriadLaw_no_finite_borderRank`,
  `fullSymTriadLaw_no_finite_rank`, `fullSymTriadLaw_borderRank_eq_top`,
  `fullTriadLaw_no_finite_borderRank`, `fullTriadLaw_no_finite_rank`,
  `fullTriadLaw_borderRank_eq_top`, `continuum_finite_record_is_cut`,
  `no_finite_separated_record`.
- **(J4) Matrix side**: `matMulWitness_separatingTest_ne_zero`, `matMulLaw_borderRank_ge`,
  `matMulLaw_isRestriction_infMatMulLaw`, `infMatMulLaw_no_finite_borderRank`,
  `infMatMulLaw_no_finite_rank`, `infMatMulLaw_borderRank_eq_top`.
- **(J5) Registration heat**: `continuum_registration_heat_unbounded`,
  `infMat_registration_heat_unbounded`.
- **(J6) Unbounded measurement time**: `continuum_measurement_time_unbounded`,
  `continuum_codeLayer_recordsWritten_time_unbounded`, `infMat_measurement_time_unbounded`,
  `continuum_registration_heat_and_time_unbounded`.
- **(J7) Synchronisation invariants**: `TrilinearSync` (groupoid + rank/border-rank/witness
  invariance), `BaseSliceSync` (subgroupoid + exact equivariance formula for `Whole.separatingTest`
  giving `S(W₁) ≠ 0 ↔ S(W₂) ≠ 0`), `SliceSync` (full `GL(3) × GL(ι) × GL(ι)` groupoid +
  basis-independent obstruction invariance), `empty_record_heat_eq_zero`,
  `TrilinearSync.infinite_borderRank_and_witness`, `continuum_fluid_sync_invariants`.
-/

namespace Unification.InfiniteWhole

open Filter Finset Matrix
open scoped BigOperators Topology Matrix ComplexConjugate
open Unification.Triads
open Unification.Registration
open Unification.CodeTiming

/-! ## Section 1: Trilinear Laws, Restriction, Exact Rank, and Border Rank -/

/-- A real trilinear law `L : U →ₗ[ℝ] V →ₗ[ℝ] W →ₗ[ℝ] ℝ` on arbitrary (possibly
    infinite-dimensional) real vector spaces. -/
abbrev TrilinearLaw (U V W : Type*)
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] :=
  U →ₗ[ℝ] V →ₗ[ℝ] W →ₗ[ℝ] ℝ

/-- `IsRestriction L₁ L₂` means `L₁` is obtained from `L₂` by precomposing each of the three
    legs with a linear map (Strassen restriction `L₁ ≤ L₂`). -/
def IsRestriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (L₁ : TrilinearLaw U₁ V₁ W₁) (L₂ : TrilinearLaw U₂ V₂ W₂) : Prop :=
  ∃ (f : U₁ →ₗ[ℝ] U₂) (g : V₁ →ₗ[ℝ] V₂) (h : W₁ →ₗ[ℝ] W₂),
    ∀ u v w, L₁ u v w = L₂ (f u) (g v) (h w)

/-- Reflexivity of trilinear restriction. -/
theorem IsRestriction.refl {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) : IsRestriction L L :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ _ _ => rfl⟩

/-- Transitivity of trilinear restriction. -/
theorem IsRestriction.trans {U₁ V₁ W₁ U₂ V₂ W₂ U₃ V₃ W₃ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    [AddCommGroup U₃] [Module ℝ U₃] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup W₃] [Module ℝ W₃]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂} {L₃ : TrilinearLaw U₃ V₃ W₃}
    (h12 : IsRestriction L₁ L₂) (h23 : IsRestriction L₂ L₃) :
    IsRestriction L₁ L₃ := by
  rcases h12 with ⟨f₁, g₁, h₁, hEq1⟩
  rcases h23 with ⟨f₂, g₂, h₂, hEq2⟩
  exact ⟨f₂.comp f₁, g₂.comp g₁, h₂.comp h₁, fun u v w => by rw [hEq1, hEq2]; rfl⟩

/-- Exact separated-product (tensor) rank at most `r`: `L` is a sum of `r` separated
    rank-one trilinear products `α_s(u) * β_s(v) * γ_s(w)`. -/
def HasRankLe {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (r : ℕ) (L : TrilinearLaw U V W) : Prop :=
  ∃ (α : Fin r → U →ₗ[ℝ] ℝ) (β : Fin r → V →ₗ[ℝ] ℝ) (γ : Fin r → W →ₗ[ℝ] ℝ),
    ∀ u v w, L u v w = ∑ s : Fin r, α s u * β s v * γ s w

/-- Border rank at most `r`: `L` is a pointwise limit of trilinear laws of exact
    separated-product rank at most `r`. (On finite-dimensional spaces, pointwise convergence
    is equivalent to entrywise convergence in any basis.) -/
def HasBorderRankLe {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (r : ℕ) (L : TrilinearLaw U V W) : Prop :=
  ∃ Lseq : ℕ → TrilinearLaw U V W,
    (∀ k, HasRankLe r (Lseq k)) ∧
    (∀ u v w, Tendsto (fun k => Lseq k u v w) atTop (𝓝 (L u v w)))

/-- Padding a sum over `Fin r` with zeros to a sum over `Fin c` for `r ≤ c`. -/
private lemma sum_fin_pad {R : Type*} [AddCommMonoid R] {r c : ℕ} (hrc : r ≤ c)
    (f : Fin r → R) :
    (∑ m : Fin c, if h : m.val < r then f ⟨m.val, h⟩ else 0) = ∑ s : Fin r, f s := by
  let g : Fin c → R := fun m => if h : m.val < r then f ⟨m.val, h⟩ else 0
  have himg : (∑ s : Fin r, f s) = ∑ m ∈ Finset.univ.image (Fin.castLE hrc), g m := by
    rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective hrc hxy)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [g, s.isLt]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
  have hnot : ¬ m.val < r := by
    intro hlt
    apply hm
    exact Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [g, hnot]

/-- Exact separated-product rank is monotone in the upper bound `r`. -/
theorem HasRankLe.mono {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {L : TrilinearLaw U V W} (hL : HasRankLe r₁ L) :
    HasRankLe r₂ L := by
  rcases hL with ⟨α, β, γ, hEq⟩
  refine ⟨fun s => if hs : s.val < r₁ then α ⟨s.val, hs⟩ else 0,
    fun s => if hs : s.val < r₁ then β ⟨s.val, hs⟩ else 0,
    fun s => if hs : s.val < r₁ then γ ⟨s.val, hs⟩ else 0,
    fun u v w => ?_⟩
  rw [hEq u v w]
  have hterm : (∑ s : Fin r₂,
      (if hs : s.val < r₁ then α ⟨s.val, hs⟩ else 0) u *
      (if hs : s.val < r₁ then β ⟨s.val, hs⟩ else 0) v *
      (if hs : s.val < r₁ then γ ⟨s.val, hs⟩ else 0) w) =
      ∑ s : Fin r₂, if hs : s.val < r₁ then
        α ⟨s.val, hs⟩ u * β ⟨s.val, hs⟩ v * γ ⟨s.val, hs⟩ w else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [hterm]
  exact (sum_fin_pad h (fun s => α s u * β s v * γ s w)).symm

/-- Exact separated-product rank is monotone under trilinear restriction. -/
theorem HasRankLe.of_restriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂} {r : ℕ}
    (hres : IsRestriction L₁ L₂) (hL₂ : HasRankLe r L₂) :
    HasRankLe r L₁ := by
  rcases hres with ⟨f, g, h, hEq⟩
  rcases hL₂ with ⟨α, β, γ, hRank⟩
  refine ⟨fun s => (α s).comp f, fun s => (β s).comp g, fun s => (γ s).comp h, fun u v w => ?_⟩
  rw [hEq u v w, hRank (f u) (g v) (h w)]
  rfl

/-- Exact separated-product rank at most `r` implies border rank at most `r`. -/
theorem HasBorderRankLe.of_rankLe {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} (hL : HasRankLe r L) :
    HasBorderRankLe r L :=
  ⟨fun _ => L, fun _ => hL, fun _ _ _ => tendsto_const_nhds⟩

/-- Border rank is monotone in the upper bound `r`. -/
theorem HasBorderRankLe.mono {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {L : TrilinearLaw U V W} (hL : HasBorderRankLe r₁ L) :
    HasBorderRankLe r₂ L := by
  rcases hL with ⟨Lseq, hseq, hlim⟩
  exact ⟨Lseq, fun k => (hseq k).mono h, hlim⟩

/-- Pullback of a trilinear law along linear maps `(f, g, h)`. -/
def pullbackLaw {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (f : U₁ →ₗ[ℝ] U₂) (g : V₁ →ₗ[ℝ] V₂) (h : W₁ →ₗ[ℝ] W₂)
    (L : TrilinearLaw U₂ V₂ W₂) : TrilinearLaw U₁ V₁ W₁ where
  toFun u :=
    { toFun := fun v => (L (f u) (g v)).comp h
      map_add' := fun v₁ v₂ => by ext w; simp
      map_smul' := fun c v => by ext w; simp }
  map_add' u₁ u₂ := by ext v w; simp
  map_smul' c u := by ext v w; simp

@[simp]
lemma pullbackLaw_apply {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (f : U₁ →ₗ[ℝ] U₂) (g : V₁ →ₗ[ℝ] V₂) (h : W₁ →ₗ[ℝ] W₂)
    (L : TrilinearLaw U₂ V₂ W₂) (u : U₁) (v : V₁) (w : W₁) :
    pullbackLaw f g h L u v w = L (f u) (g v) (h w) := rfl

/-- Border rank is monotone under trilinear restriction. -/
theorem HasBorderRankLe.of_restriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂} {r : ℕ}
    (hres : IsRestriction L₁ L₂) (hL₂ : HasBorderRankLe r L₂) :
    HasBorderRankLe r L₁ := by
  rcases hres with ⟨f, g, h, hEq⟩
  rcases hL₂ with ⟨Lseq, hseq, hlim⟩
  refine ⟨fun k => pullbackLaw f g h (Lseq k), fun k => ?_, fun u v w => ?_⟩
  · exact (hseq k).of_restriction ⟨f, g, h, fun _ _ _ => rfl⟩
  · simpa only [pullbackLaw_apply, hEq u v w] using hlim (f u) (g v) (h w)

/-- Extended-natural border rank `borderRank L : ℕ∞` of any trilinear law (equals `⊤` when no
    finite border rank exists). -/
noncomputable def borderRank {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasBorderRankLe r L), (r : ℕ∞)

theorem borderRank_le_of_hasBorderRankLe {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} (hr : HasBorderRankLe r L) :
    borderRank L ≤ (r : ℕ∞) :=
  iInf₂_le r hr

theorem hasBorderRankLe_of_borderRank_le {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} (h : borderRank L ≤ (r : ℕ∞)) :
    HasBorderRankLe r L := by
  classical
  by_cases hex : ∃ m : ℕ, HasBorderRankLe m L
  · let m := Nat.find hex
    have hm_spec : HasBorderRankLe m L := Nat.find_spec hex
    have hm_le : (m : ℕ∞) ≤ borderRank L := by
      refine le_iInf₂ fun k hk => ?_
      exact Nat.cast_le.mpr (Nat.find_min' hex hk)
    have hmr : m ≤ r := Nat.cast_le.mp (hm_le.trans h)
    exact hm_spec.mono hmr
  · have htop : borderRank L = ⊤ := by
      rw [eq_top_iff]
      exact le_iInf₂ fun k hk => absurd ⟨k, hk⟩ hex
    rw [htop] at h
    exact absurd (top_le_iff.mp h) (ENat.natCast_ne_top r)

theorem borderRank_le_iff {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} :
    borderRank L ≤ (r : ℕ∞) ↔ HasBorderRankLe r L :=
  ⟨hasBorderRankLe_of_borderRank_le, borderRank_le_of_hasBorderRankLe⟩

/-- Monotonicity of `ENat`-valued border rank under trilinear restriction. -/
theorem borderRank_mono_of_restriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (hres : IsRestriction L₁ L₂) :
    borderRank L₁ ≤ borderRank L₂ := by
  refine le_iInf₂ fun r hr => ?_
  exact borderRank_le_of_hasBorderRankLe (hr.of_restriction hres)

/-- `borderRank L = ⊤` iff `L` has no finite border rank. -/
theorem borderRank_eq_top_iff {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {L : TrilinearLaw U V W} :
    borderRank L = ⊤ ↔ ∀ r : ℕ, ¬ HasBorderRankLe r L := by
  constructor
  · intro htop r hr
    have hle := borderRank_le_of_hasBorderRankLe hr
    rw [htop] at hle
    exact ENat.natCast_ne_top r (top_le_iff.mp hle)
  · intro hno
    rw [eq_top_iff]
    exact le_iInf₂ fun r hr => absurd hr (hno r)

/-- Cyclically shift the three slots of a trilinear law, bringing slot 3 into slot 1:
    `cycleSlots312 L w u v = L u v w`. -/
def cycleSlots312 {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) : TrilinearLaw W U V where
  toFun w :=
    { toFun := fun u =>
        { toFun := fun v => L u v w
          map_add' := fun v₁ v₂ => by simp
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun c u => by ext v; simp }
  map_add' w₁ w₂ := by ext u v; simp
  map_smul' c w := by ext u v; simp

@[simp]
lemma cycleSlots312_apply {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) (w : W) (u : U) (v : V) :
    cycleSlots312 L w u v = L u v w := rfl

theorem HasRankLe.cycleSlots312 {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} (hL : HasRankLe r L) :
    HasRankLe r (cycleSlots312 L) := by
  rcases hL with ⟨α, β, γ, hEq⟩
  refine ⟨γ, α, β, fun w u v => ?_⟩
  rw [cycleSlots312_apply, hEq u v w]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem HasBorderRankLe.cycleSlots312 {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U V W} (hL : HasBorderRankLe r L) :
    HasBorderRankLe r (Unification.InfiniteWhole.cycleSlots312 L) := by
  rcases hL with ⟨Lseq, hseq, hlim⟩
  exact ⟨fun k => Unification.InfiniteWhole.cycleSlots312 (Lseq k), fun k => (hseq k).cycleSlots312,
    fun w u v => hlim u v w⟩

theorem borderRank_cycleSlots312_le {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) :
    borderRank (cycleSlots312 L) ≤ borderRank L :=
  le_iInf₂ fun _ hr => borderRank_le_of_hasBorderRankLe hr.cycleSlots312

/-- Symmetrization of a trilinear law in its first two slots:
    `symFirstTwo L u v w = (1 / 2) * (L u v w + L v u w)`. -/
noncomputable def symFirstTwo {U W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U U W) : TrilinearLaw U U W where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => (1 / 2 : ℝ) * (L u v w + L v u w)
          map_add' := fun w₁ w₂ => by simp; ring
          map_smul' := fun c w => by simp; ring }
      map_add' := fun v₁ v₂ => by ext w; simp; ring
      map_smul' := fun c v => by ext w; simp; ring }
  map_add' u₁ u₂ := by ext v w; simp; ring
  map_smul' c u := by ext v w; simp; ring

/-- Symmetrizing the first two slots at most doubles exact separated-product rank. -/
theorem HasRankLe.symFirstTwo {U W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U U W} (hL : HasRankLe r L) :
    HasRankLe (2 * r) (symFirstTwo L) := by
  rcases hL with ⟨α, β, γ, hEq⟩
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    (finSumFinEquiv (m := r) (n := r)).trans (finCongr (by omega))
  let α' : Fin (2 * r) → U →ₗ[ℝ] ℝ := fun s =>
    match e.symm s with
    | Sum.inl i => (1 / 2 : ℝ) • α i
    | Sum.inr i => (1 / 2 : ℝ) • β i
  let β' : Fin (2 * r) → U →ₗ[ℝ] ℝ := fun s =>
    match e.symm s with
    | Sum.inl i => β i
    | Sum.inr i => α i
  let γ' : Fin (2 * r) → W →ₗ[ℝ] ℝ := fun s =>
    match e.symm s with
    | Sum.inl i => γ i
    | Sum.inr i => γ i
  refine ⟨α', β', γ', fun u v w => ?_⟩
  change (1 / 2 : ℝ) * (L u v w + L v u w) = _
  rw [hEq u v w, hEq v u w]
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  simp only [α', β', γ', Equiv.symm_apply_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

/-- Symmetrizing the first two slots at most doubles border rank. -/
theorem HasBorderRankLe.symFirstTwo {U W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {r : ℕ} {L : TrilinearLaw U U W} (hL : HasBorderRankLe r L) :
    HasBorderRankLe (2 * r) (Unification.InfiniteWhole.symFirstTwo L) := by
  rcases hL with ⟨Lseq, hseq, hlim⟩
  refine ⟨fun k => Unification.InfiniteWhole.symFirstTwo (Lseq k), fun k => (hseq k).symFirstTwo,
    fun u v w => ?_⟩
  change Tendsto (fun k => (1 / 2 : ℝ) * (Lseq k u v w + Lseq k v u w)) atTop
    (𝓝 ((1 / 2 : ℝ) * (L u v w + L v u w)))
  exact ((hlim u v w).add (hlim v u w)).const_mul (1 / 2 : ℝ)

/-! ## Section 2: Slice Triples, Separating Test, and Border-Rank Lower Bounds -/

/-- A three-slice matrix presentation `M : Fin 3 → Matrix ι ι R` of a whole on cut `ι`. -/
abbrev SliceTriple (ι R : Type*) := CodeShadow.SliceTriple ι R

/-- The shared slice type retains the original three-matrix representation. -/
theorem sliceTriple_eq (ι R : Type*) : SliceTriple ι R = (Fin 3 → Matrix ι ι R) := rfl

/-- The trilinear law associated with a real `|ι| × |ι|` slice triple `M`. -/
def sliceTripleLaw {ι : Type*} [Fintype ι] (M : SliceTriple ι ℝ) :
    TrilinearLaw (Fin 3 → ℝ) (ι → ℝ) (ι → ℝ) where
  toFun a :=
    { toFun := fun x =>
        { toFun := fun y => ∑ i : Fin 3, ∑ p : ι, ∑ q : ι, a i * x p * y q * M i p q
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by ring }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring }
  map_add' a₁ a₂ := by
    ext x y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring

lemma sliceTripleLaw_single {ι : Type*} [Fintype ι] [DecidableEq ι] (M : SliceTriple ι ℝ)
    (i : Fin 3) (p q : ι) :
    sliceTripleLaw M (Pi.single i 1) (Pi.single p 1) (Pi.single q 1) = M i p q := by
  change ∑ i' : Fin 3, ∑ p' : ι, ∑ q' : ι,
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) i' * (Pi.single p (1 : ℝ) : ι → ℝ) p' *
      (Pi.single q (1 : ℝ) : ι → ℝ) q' * M i' p' q' = M i p q
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro p' _ hp'
      exact Finset.sum_eq_zero fun q' _ => by simp [Pi.single_eq_of_ne hp']
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => by
      simp [Pi.single_eq_of_ne hi']
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Recover the slice triple of any trilinear law on `(Fin 3 → ℝ) × (ι → ℝ) × (ι → ℝ)`. -/
def trilinearToSlices {ι : Type*} [DecidableEq ι]
    (L : TrilinearLaw (Fin 3 → ℝ) (ι → ℝ) (ι → ℝ)) : SliceTriple ι ℝ :=
  fun i p q => L (Pi.single i 1) (Pi.single p 1) (Pi.single q 1)

/-- Any trilinear law on `(Fin 3 → ℝ) × (ι → ℝ) × (ι → ℝ)` of exact rank `r ≤ Fintype.card ι`
    produces a simultaneously diagonalizable slice triple `U * diagonal (d i) * V`. -/
theorem hasRankLe_imp_simultaneous_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} {L : TrilinearLaw (Fin 3 → ℝ) (ι → ℝ) (ι → ℝ)}
    (hL : HasRankLe r L) (hr : r ≤ Fintype.card ι) :
    ∃ (U V : Matrix ι ι ℝ) (d : Fin 3 → ι → ℝ),
      ∀ i, trilinearToSlices L i = U * diagonal (d i) * V := by
  rcases hL with ⟨α, β, γ, hEq⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U : Matrix ι ι ℝ := Matrix.of fun p t =>
    if ht : (e t).val < r then β ⟨(e t).val, ht⟩ (Pi.single p 1) else 0
  let V : Matrix ι ι ℝ := Matrix.of fun t q =>
    if ht : (e t).val < r then γ ⟨(e t).val, ht⟩ (Pi.single q 1) else 0
  let d : Fin 3 → ι → ℝ := fun i t =>
    if ht : (e t).val < r then α ⟨(e t).val, ht⟩ (Pi.single i 1) else 0
  refine ⟨U, V, d, fun i => ?_⟩
  ext p q
  change L (Pi.single i 1) (Pi.single p 1) (Pi.single q 1) = (U * diagonal (d i) * V) p q
  rw [hEq, Matrix.mul_apply]
  have hmul : (∑ t : ι, (U * diagonal (d i)) p t * V t q) =
      ∑ t : ι, U p t * d i t * V t q := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal]
  rw [hmul]
  have hreindex : (∑ t : ι, U p t * d i t * V t q) =
      ∑ m : Fin (Fintype.card ι),
        if hm : m.val < r then
          α ⟨m.val, hm⟩ (Pi.single i 1) * β ⟨m.val, hm⟩ (Pi.single p 1) *
            γ ⟨m.val, hm⟩ (Pi.single q 1)
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun t => ?_
    dsimp [U, V, d]
    split_ifs <;> ring
  rw [hreindex]
  exact (sum_fin_pad hr (fun s =>
    α s (Pi.single i 1) * β s (Pi.single p 1) * γ s (Pi.single q 1))).symm

/-- Any slice triple whose trilinear law has border rank at most the slice side `Fintype.card ι`
    has vanishing separating-test commutator `S(M) = 0`. -/
theorem separatingTest_eq_zero_of_hasBorderRankLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} {M : SliceTriple ι ℝ}
    (hM : HasBorderRankLe r (sliceTripleLaw M)) (hr : r ≤ Fintype.card ι) :
    Whole.separatingTest (M 0) (M 1) (M 2) = 0 := by
  rcases hM with ⟨Lseq, hseq, hlim⟩
  have hdiag : ∀ k, ∃ (U V : Matrix ι ι ℝ) (d : Fin 3 → ι → ℝ),
      ∀ i, trilinearToSlices (Lseq k) i = U * diagonal (d i) * V :=
    fun k => hasRankLe_imp_simultaneous_diagonal (hseq k) hr
  choose U V d hUVd using hdiag
  refine Whole.separatingTest_limit_real U V d (fun k => trilinearToSlices (Lseq k)) M hUVd ?_
  intro i p q
  have h := hlim (Pi.single i 1) (Pi.single p 1) (Pi.single q 1)
  rwa [sliceTripleLaw_single] at h

/-- Core separating-test lower bound: if `M : SliceTriple ι ℝ` has `Whole.separatingTest ≠ 0`,
    then any trilinear law `L` restricting to `sliceTripleLaw M` has border rank strictly
    exceeding the slice side (`Fintype.card ι + 1 ≤ borderRank L`). -/
theorem borderRank_ge_card_succ_of_separatingTest_ne_zero
    {ι U V W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {M : SliceTriple ι ℝ} (hS : Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0)
    {L : TrilinearLaw U V W} (hres : IsRestriction (sliceTripleLaw M) L) :
    (∀ r : ℕ, HasBorderRankLe r L → Fintype.card ι + 1 ≤ r) ∧
    ((Fintype.card ι + 1 : ℕ) : ℕ∞) ≤ borderRank L := by
  have hbound : ∀ r : ℕ, HasBorderRankLe r L → Fintype.card ι + 1 ≤ r := by
    intro r hr
    by_contra hlt
    have hle : r ≤ Fintype.card ι := by omega
    exact hS (separatingTest_eq_zero_of_hasBorderRankLe (hr.of_restriction hres) hle)
  refine ⟨hbound, ?_⟩
  refine le_iInf₂ fun r hr => Nat.cast_le.mpr (hbound r hr)

/-- Helper: building a restriction `IsRestriction (sliceTripleLaw M) L` from explicit probe
    and basis families `(a, u, v)` whose evaluations recover `M`. -/
theorem sliceTripleLaw_isRestriction_of_eval
    {ι U V W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) (M : SliceTriple ι ℝ)
    (a : Fin 3 → U) (u : ι → V) (v : ι → W)
    (heval : ∀ i p q, L (a i) (u p) (v q) = M i p q) :
    IsRestriction (sliceTripleLaw M) L := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] U :=
    { toFun := fun c => ∑ i : Fin 3, c i • a i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  let g : (ι → ℝ) →ₗ[ℝ] V :=
    { toFun := fun x => ∑ p : ι, x p • u p
      map_add' := fun x₁ x₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, smul_smul] }
  let h : (ι → ℝ) →ₗ[ℝ] W :=
    { toFun := fun y => ∑ q : ι, y q • v q
      map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by simp [Finset.smul_sum, smul_smul] }
  refine ⟨f, g, h, fun c x y => ?_⟩
  change ∑ i : Fin 3, ∑ p : ι, ∑ q : ι, c i * x p * y q * M i p q = L (f c) (g x) (h y)
  have hf : f c = ∑ i : Fin 3, c i • a i := rfl
  have hg : g x = ∑ p : ι, x p • u p := rfl
  have hh : h y = ∑ q : ι, y q • v q := rfl
  rw [hf, hg, hh]
  calc
    ∑ i : Fin 3, ∑ p : ι, ∑ q : ι, c i * x p * y q * M i p q
      = ∑ i : Fin 3, c i * ∑ p : ι, x p * ∑ q : ι, y q * L (a i) (u p) (v q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [heval i p q]; ring
    _ = L (∑ i : Fin 3, c i • a i) (∑ p : ι, x p • u p) (∑ q : ι, y q • v q) := by
        rw [map_sum L, LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul L, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
        congr 1
        rw [map_sum (L (a i)), LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul (L (a i)), LinearMap.smul_apply, smul_eq_mul]
        congr 1
        rw [map_sum (L (a i) (u p))]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul (L (a i) (u p)), smul_eq_mul]

/-! ## Section 3: (J1) Restriction of Finite Fourier Truncations & the Full `ℤ³` Continuum Law -/

/-! ### Real trilinear laws of finite Fourier truncations -/

private lemma advectRaw_add_left (T : Truncation) (a₁ a₂ b : ModeField T) (k : T.K) :
    advectRaw T (a₁ + a₂) b k = advectRaw T a₁ b k + advectRaw T a₂ b k := by
  unfold advectRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp only [Pi.add_apply, kDot_add_right, mul_add, add_smul]
  · simp

private lemma advectRaw_rsmul_left (T : Truncation) (r : ℝ) (a b : ModeField T) (k : T.K) :
    advectRaw T (r • a) b k = (r : ℂ) • advectRaw T a b k := by
  unfold advectRaw
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, kDot_rsmul, smul_smul]
    congr 1; ring
  · simp

private lemma advectRaw_add_right (T : Truncation) (a b₁ b₂ : ModeField T) (k : T.K) :
    advectRaw T a (b₁ + b₂) k = advectRaw T a b₁ k + advectRaw T a b₂ k := by
  unfold advectRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp only [Pi.add_apply, smul_add]
  · simp

private lemma advectRaw_rsmul_right (T : Truncation) (r : ℝ) (a b : ModeField T) (k : T.K) :
    advectRaw T a (r • b) k = (r : ℂ) • advectRaw T a b k := by
  unfold advectRaw
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · have hrb : (r • b) q = (r : ℂ) • b q := by ext j; simp [Complex.real_smul]
    rw [hrb, smul_smul, smul_smul]
    congr 1; ring
  · simp

private lemma triForm_add_left (T : Truncation) (a₁ a₂ b c : ModeField T) :
    triForm T (a₁ + a₂) b c = triForm T a₁ b c + triForm T a₂ b c := by
  unfold triForm navierQuad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [advectRaw_add_left, leray_add, cDot_add_right]

private lemma triForm_rsmul_left (T : Truncation) (r : ℝ) (a b c : ModeField T) :
    triForm T (r • a) b c = (r : ℂ) * triForm T a b c := by
  unfold triForm navierQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [advectRaw_rsmul_left, leray_smul, cDot_smul_right]

private lemma triForm_add_mid (T : Truncation) (a b₁ b₂ c : ModeField T) :
    triForm T a (b₁ + b₂) c = triForm T a b₁ c + triForm T a b₂ c := by
  unfold triForm navierQuad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [advectRaw_add_right, leray_add, cDot_add_right]

private lemma triForm_rsmul_mid (T : Truncation) (r : ℝ) (a b c : ModeField T) :
    triForm T a (r • b) c = (r : ℂ) * triForm T a b c := by
  unfold triForm navierQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [advectRaw_rsmul_right, leray_smul, cDot_smul_right]

private lemma triForm_add_right (T : Truncation) (a b c₁ c₂ : ModeField T) :
    triForm T a b (c₁ + c₂) = triForm T a b c₁ + triForm T a b c₂ := by
  unfold triForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, vecConj_add, cDot_add_left]

private lemma triForm_rsmul_right (T : Truncation) (r : ℝ) (a b c : ModeField T) :
    triForm T a b (r • c) = (r : ℂ) * triForm T a b c := by
  unfold triForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrc : vecConj ((r • c) k) = (r : ℂ) • vecConj (c k) := by
    ext j; simp [vecConj, Complex.real_smul]
  rw [hrc, cDot_smul_left]

/-- The raw Navier–Stokes Fourier triad trilinear law on `SolenoidalRealSpace T` (taking the
    real part; on real fields the imaginary part is identically zero by `triForm_im_zero`). -/
noncomputable def truncTriadLaw (T : Truncation) :
    TrilinearLaw (SolenoidalRealSpace T) (SolenoidalRealSpace T) (SolenoidalRealSpace T) where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c => (triForm T a.1 b.1 c.1).re
          map_add' := fun c₁ c₂ => by
            change (triForm T a.1 b.1 (c₁.1 + c₂.1)).re = _
            rw [triForm_add_right, Complex.add_re]
          map_smul' := fun r c => by
            change (triForm T a.1 b.1 (r • c.1)).re = r * (triForm T a.1 b.1 c.1).re
            rw [triForm_rsmul_right, Complex.re_ofReal_mul] }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        change (triForm T a.1 (b₁.1 + b₂.1) c.1).re = _
        rw [triForm_add_mid, Complex.add_re]
      map_smul' := fun r b => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (triForm T a.1 (r • b.1) c.1).re = r * (triForm T a.1 b.1 c.1).re
        rw [triForm_rsmul_mid, Complex.re_ofReal_mul] }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    change (triForm T (a₁.1 + a₂.1) b.1 c.1).re = _
    rw [triForm_add_left, Complex.add_re]
  map_smul' r a := by
    apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (triForm T (r • a.1) b.1 c.1).re = r * (triForm T a.1 b.1 c.1).re
    rw [triForm_rsmul_left, Complex.re_ofReal_mul]

/-- The polarized (symmetrized) Navier–Stokes triad trilinear law on `SolenoidalRealSpace T`. -/
noncomputable def truncSymTriadLaw (T : Truncation) :
    TrilinearLaw (SolenoidalRealSpace T) (SolenoidalRealSpace T) (SolenoidalRealSpace T) :=
  symFirstTwo (truncTriadLaw T)

lemma truncSymTriadLaw_apply (T : Truncation) (a b c : SolenoidalRealSpace T) :
    truncSymTriadLaw T a b c = (symTriForm T a.1 b.1 c.1).re := by
  change (1 / 2 : ℝ) * ((triForm T a.1 b.1 c.1).re + (triForm T b.1 a.1 c.1).re) =
    ((1 / 2 : ℂ) * (triForm T a.1 b.1 c.1 + triForm T b.1 a.1 c.1)).re
  have hhalf : ((1 / 2 : ℂ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.re_ofReal_mul, Complex.add_re]

/-! ### Zero-extension between nested finite truncations `T.K ⊆ T'.K` -/

/-- Zero-extension of a truncated Fourier field from `T` to a larger truncation `T'` (`T.K ⊆ T'.K`). -/
def extendModeField {T T' : Truncation} (_hsub : T.K ⊆ T'.K) (u : ModeField T) : ModeField T' :=
  fun k => if h : k.1 ∈ T.K then u ⟨k.1, h⟩ else 0

lemma extendModeField_incomp {T T' : Truncation} (hsub : T.K ⊆ T'.K) {u : ModeField T}
    (hu : IsIncomp T u) : IsIncomp T' (extendModeField hsub u) := by
  intro k
  unfold extendModeField
  split_ifs with h
  · exact hu ⟨k.1, h⟩
  · exact kDot_zero_right k.1

lemma extendModeField_real {T T' : Truncation} (hsub : T.K ⊆ T'.K) {u : ModeField T}
    (hu : IsReal T u) : IsReal T' (extendModeField hsub u) := by
  intro k
  unfold extendModeField
  have hiff : (-k.1 ∈ T.K) ↔ (k.1 ∈ T.K) :=
    ⟨fun h => by simpa using T.neg_mem h, fun h => T.neg_mem h⟩
  by_cases hk : k.1 ∈ T.K
  · have hnk : (T'.neg k).1 ∈ T.K := hiff.mpr hk
    simp only [hk, hnk, ↓reduceDIte]
    exact hu ⟨k.1, hk⟩
  · have hnk : (T'.neg k).1 ∉ T.K := mt hiff.mp hk
    simp only [hk, hnk, ↓reduceDIte, vecConj_zero]

/-- Linear zero-extension embedding `SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T'`. -/
def extendSol {T T' : Truncation} (hsub : T.K ⊆ T'.K) :
    SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T' where
  toFun u := ⟨extendModeField hsub u.1, extendModeField_incomp hsub u.2.1,
    extendModeField_real hsub u.2.2⟩
  map_add' u v := by
    apply Subtype.ext; ext k j
    change extendModeField hsub (u.1 + v.1) k j =
      extendModeField hsub u.1 k j + extendModeField hsub v.1 k j
    unfold extendModeField
    split_ifs <;> simp
  map_smul' r u := by
    apply Subtype.ext; ext k j
    change extendModeField hsub (r • u.1) k j = r • extendModeField hsub u.1 k j
    unfold extendModeField
    split_ifs <;> simp

/-- Rewriting `triForm T a b c` as a double sum over `T.K × T.K`. -/
lemma triForm_eq_double_sum (T : Truncation) (a b c : ModeField T) :
    triForm T a b c =
      ∑ p : T.K, ∑ q : T.K,
        if h : p.1 + q.1 ∈ T.K then
          Complex.I * kDot q.1 (a p) *
            cDot (vecConj (c ⟨p.1 + q.1, h⟩)) (leray (p.1 + q.1) (b q))
        else 0 := by
  unfold triForm navierQuad advectRaw
  have hstep :
      (∑ k : T.K, cDot (vecConj (c k))
        (leray k.1 (∑ p : T.K, ∑ q : T.K,
          if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (a p)) • b q else 0))) =
      ∑ k : T.K, ∑ p : T.K, ∑ q : T.K,
        if p.1 + q.1 = k.1 then
          Complex.I * kDot q.1 (a p) * cDot (vecConj (c k)) (leray k.1 (b q))
        else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [leray_sum, cDot_sum_right]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [leray_sum, cDot_sum_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [leray_smul, cDot_smul_right]
    · rw [leray_zero, cDot_zero_right]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hmem : p.1 + q.1 ∈ T.K
  · rw [dite_eq_left hmem]
    rw [Finset.sum_eq_single ⟨p.1 + q.1, hmem⟩]
    · simp
    · intro k _ hk
      have hne : p.1 + q.1 ≠ k.1 := fun h => hk (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hmem]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : p.1 + q.1 ≠ k.1 := fun h => hmem (h ▸ k.2)
    simp [hne]

/-! ### Full continuum triad law on finitely supported Fourier fields (`WaveVec →₀ Vec3C`) -/

/-- Finitely supported Fourier velocity field `û : ℤ³ →₀ ℂ³` on the full wavevector lattice. -/
abbrev FullModeField := WaveVec →₀ Vec3C

/-- Incompressibility on the full `ℤ³` wavevector lattice: `k · û(k) = 0` for all `k ∈ ℤ³`. -/
def FullIsIncomp (u : FullModeField) : Prop :=
  ∀ k : WaveVec, kDot k (u k) = 0

/-- Reality condition on the full `ℤ³` wavevector lattice: `û(-k) = conj(û(k))` for all `k ∈ ℤ³`. -/
def FullIsReal (u : FullModeField) : Prop :=
  ∀ k : WaveVec, u (-k) = vecConj (u k)

/-- The infinite-dimensional real vector space of finitely supported incompressible real
    Fourier velocity fields on `ℤ³`. -/
def FullSolenoidalRealSpace : Submodule ℝ FullModeField where
  carrier := { u | FullIsIncomp u ∧ FullIsReal u }
  zero_mem' := ⟨fun k => kDot_zero_right k, fun k => by simp⟩
  add_mem' := by
    rintro u v ⟨huI, huR⟩ ⟨hvI, hvR⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply, kDot_add_right, huI k, hvI k, add_zero]
    · simp only [Finsupp.coe_add, Pi.add_apply, vecConj_add, huR k, hvR k]
  smul_mem' := by
    rintro r u ⟨huI, huR⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [Finsupp.coe_smul, Pi.smul_apply, kDot_rsmul, huI k, mul_zero]
    · simp only [Finsupp.coe_smul, Pi.smul_apply, vecConj_rsmul, huR k]

/-- The continuum Navier–Stokes triad trilinear form on finitely supported Fourier fields
    `a, b, c : ℤ³ →₀ ℂ³`:
    `T_full(a, b, c) = ∑_{p ∈ supp(a)} ∑_{q ∈ supp(b)} i (a(p) · q) (conj(c(p+q)) · P_{p+q}(b(q)))`. -/
noncomputable def fullTriForm (a b c : FullModeField) : ℂ :=
  ∑ p ∈ a.support, ∑ q ∈ b.support,
    Complex.I * kDot q (a p) * cDot (vecConj (c (p + q))) (leray (p + q) (b q))

/-- Expanding the summation domain of `fullTriForm` to any supersets `S₁ ⊇ supp(a)`, `S₂ ⊇ supp(b)`. -/
lemma fullTriForm_eq_sum_of_subset {a b c : FullModeField} {S₁ S₂ : Finset WaveVec}
    (h1 : a.support ⊆ S₁) (h2 : b.support ⊆ S₂) :
    fullTriForm a b c =
      ∑ p ∈ S₁, ∑ q ∈ S₂,
        Complex.I * kDot q (a p) * cDot (vecConj (c (p + q))) (leray (p + q) (b q)) := by
  unfold fullTriForm
  have hinner : ∀ p,
      (∑ q ∈ b.support,
        Complex.I * kDot q (a p) * cDot (vecConj (c (p + q))) (leray (p + q) (b q))) =
      ∑ q ∈ S₂,
        Complex.I * kDot q (a p) * cDot (vecConj (c (p + q))) (leray (p + q) (b q)) := by
    intro p
    refine Finset.sum_subset h2 fun q _ hq => ?_
    have hbq : b q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hbq, leray_zero, cDot_zero_right, mul_zero]
  simp_rw [hinner]
  refine Finset.sum_subset h1 fun p _ hp => ?_
  have hap : a p = 0 := Finsupp.notMem_support_iff.mp hp
  exact Finset.sum_eq_zero fun q _ => by rw [hap, kDot_zero_right, mul_zero, zero_mul]

private lemma fullTriForm_add_left (a₁ a₂ b c : FullModeField) :
    fullTriForm (a₁ + a₂) b c = fullTriForm a₁ b c + fullTriForm a₂ b c := by
  let S := a₁.support ∪ a₂.support
  rw [fullTriForm_eq_sum_of_subset (S₁ := S) (S₂ := b.support) Finsupp.support_add Subset.rfl,
    fullTriForm_eq_sum_of_subset (S₁ := S) (S₂ := b.support) Finset.subset_union_left Subset.rfl,
    fullTriForm_eq_sum_of_subset (S₁ := S) (S₂ := b.support) Finset.subset_union_right Subset.rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, kDot_add_right]
  ring

private lemma fullTriForm_rsmul_left (r : ℝ) (a b c : FullModeField) :
    fullTriForm (r • a) b c = (r : ℂ) * fullTriForm a b c := by
  rw [fullTriForm_eq_sum_of_subset (S₁ := a.support) (S₂ := b.support)
    Finsupp.support_smul Subset.rfl]
  unfold fullTriForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, kDot_rsmul]
  ring

private lemma fullTriForm_add_mid (a b₁ b₂ c : FullModeField) :
    fullTriForm a (b₁ + b₂) c = fullTriForm a b₁ c + fullTriForm a b₂ c := by
  let S := b₁.support ∪ b₂.support
  rw [fullTriForm_eq_sum_of_subset (S₁ := a.support) (S₂ := S) Subset.rfl Finsupp.support_add,
    fullTriForm_eq_sum_of_subset (S₁ := a.support) (S₂ := S) Subset.rfl Finset.subset_union_left,
    fullTriForm_eq_sum_of_subset (S₁ := a.support) (S₂ := S) Subset.rfl Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, leray_add, cDot_add_right]
  ring

private lemma fullTriForm_rsmul_mid (r : ℝ) (a b c : FullModeField) :
    fullTriForm a (r • b) c = (r : ℂ) * fullTriForm a b c := by
  rw [fullTriForm_eq_sum_of_subset (S₁ := a.support) (S₂ := b.support)
    Subset.rfl Finsupp.support_smul]
  unfold fullTriForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hrb : (r • b) q = (r : ℂ) • b q := by ext j; simp [Complex.real_smul]
  rw [hrb, leray_smul, cDot_smul_right]
  ring

private lemma fullTriForm_add_right (a b c₁ c₂ : FullModeField) :
    fullTriForm a b (c₁ + c₂) = fullTriForm a b c₁ + fullTriForm a b c₂ := by
  unfold fullTriForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, vecConj_add, cDot_add_left]
  ring

private lemma fullTriForm_rsmul_right (r : ℝ) (a b c : FullModeField) :
    fullTriForm a b (r • c) = (r : ℂ) * fullTriForm a b c := by
  unfold fullTriForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hrc : vecConj ((r • c) (p + q)) = (r : ℂ) • vecConj (c (p + q)) := by
    ext j; simp [vecConj, Complex.real_smul]
  rw [hrc, cDot_smul_left]
  ring

/-- The raw continuum Navier–Stokes triad trilinear law on finitely supported solenoidal real
    fields over all of `ℤ³`. -/
noncomputable def fullTriadLaw :
    TrilinearLaw FullSolenoidalRealSpace FullSolenoidalRealSpace FullSolenoidalRealSpace where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c => (fullTriForm a.1 b.1 c.1).re
          map_add' := fun c₁ c₂ => by
            change (fullTriForm a.1 b.1 (c₁.1 + c₂.1)).re = _
            rw [fullTriForm_add_right, Complex.add_re]
          map_smul' := fun r c => by
            change (fullTriForm a.1 b.1 (r • c.1)).re = r * (fullTriForm a.1 b.1 c.1).re
            rw [fullTriForm_rsmul_right, Complex.re_ofReal_mul] }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        change (fullTriForm a.1 (b₁.1 + b₂.1) c.1).re = _
        rw [fullTriForm_add_mid, Complex.add_re]
      map_smul' := fun r b => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (fullTriForm a.1 (r • b.1) c.1).re = r * (fullTriForm a.1 b.1 c.1).re
        rw [fullTriForm_rsmul_mid, Complex.re_ofReal_mul] }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    change (fullTriForm (a₁.1 + a₂.1) b.1 c.1).re = _
    rw [fullTriForm_add_left, Complex.add_re]
  map_smul' r a := by
    apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (fullTriForm (r • a.1) b.1 c.1).re = r * (fullTriForm a.1 b.1 c.1).re
    rw [fullTriForm_rsmul_left, Complex.re_ofReal_mul]

/-- The polarized (symmetrized) continuum Navier–Stokes triad trilinear law on finitely
    supported solenoidal real fields over all of `ℤ³`. -/
noncomputable def fullSymTriadLaw :
    TrilinearLaw FullSolenoidalRealSpace FullSolenoidalRealSpace FullSolenoidalRealSpace :=
  symFirstTwo fullTriadLaw

/-- Zero-extension of a truncated Fourier field on `T` into `FullModeField := ℤ³ →₀ ℂ³`. -/
noncomputable def embedFullMode (T : Truncation) (u : ModeField T) : FullModeField :=
  Finsupp.onFinset T.K (fun k => if h : k ∈ T.K then u ⟨k, h⟩ else 0) (by
    intro k hk
    by_contra hnot
    exact hk (dite_eq_right hnot))

@[simp]
lemma embedFullMode_apply (T : Truncation) (u : ModeField T) (k : WaveVec) :
    embedFullMode T u k = if h : k ∈ T.K then u ⟨k, h⟩ else 0 :=
  Finsupp.onFinset_apply

lemma embedFullMode_support_subset (T : Truncation) (u : ModeField T) :
    (embedFullMode T u).support ⊆ T.K :=
  Finsupp.support_onFinset_subset

lemma embedFullMode_incomp (T : Truncation) {u : ModeField T} (hu : IsIncomp T u) :
    FullIsIncomp (embedFullMode T u) := by
  intro k
  rw [embedFullMode_apply]
  split_ifs with h
  · exact hu ⟨k, h⟩
  · exact kDot_zero_right k

lemma embedFullMode_real (T : Truncation) {u : ModeField T} (hu : IsReal T u) :
    FullIsReal (embedFullMode T u) := by
  intro k
  rw [embedFullMode_apply, embedFullMode_apply]
  have hiff : (-k ∈ T.K) ↔ (k ∈ T.K) :=
    ⟨fun h => by simpa using T.neg_mem h, fun h => T.neg_mem h⟩
  by_cases hk : k ∈ T.K
  · have hnk : -k ∈ T.K := hiff.mpr hk
    simp only [hk, hnk, ↓reduceDIte]
    exact hu ⟨k, hk⟩
  · have hnk : -k ∉ T.K := mt hiff.mp hk
    simp only [hk, hnk, ↓reduceDIte, vecConj_zero]

/-- Linear zero-extension embedding `SolenoidalRealSpace T →ₗ[ℝ] FullSolenoidalRealSpace`. -/
noncomputable def embedFullSol (T : Truncation) :
    SolenoidalRealSpace T →ₗ[ℝ] FullSolenoidalRealSpace where
  toFun u := ⟨embedFullMode T u.1, embedFullMode_incomp T u.2.1, embedFullMode_real T u.2.2⟩
  map_add' u v := by
    apply Subtype.ext; ext k j
    change embedFullMode T (u.1 + v.1) k j = embedFullMode T u.1 k j + embedFullMode T v.1 k j
    simp only [embedFullMode_apply]
    split_ifs <;> simp
  map_smul' r u := by
    apply Subtype.ext; ext k j
    change embedFullMode T (r • u.1) k j = r • embedFullMode T u.1 k j
    simp only [embedFullMode_apply]
    split_ifs <;> simp

/-- Evaluating `fullTriForm` on zero-extended modes from `T` recovers `triForm T` identically. -/
theorem fullTriForm_embedFullMode (T : Truncation) (a b c : ModeField T) :
    fullTriForm (embedFullMode T a) (embedFullMode T b) (embedFullMode T c) =
      triForm T a b c := by
  rw [fullTriForm_eq_sum_of_subset (embedFullMode_support_subset T a)
    (embedFullMode_support_subset T b)]
  rw [triForm_eq_double_sum T]
  rw [← Finset.sum_coe_sort T.K]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_coe_sort T.K]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [embedFullMode_apply, p.2, q.2, ↓reduceDIte]
  by_cases hpq : p.1 + q.1 ∈ T.K
  · simp [hpq]
  · simp [hpq, vecConj_zero, cDot_zero_left]

/-- (J1, finite-to-continuum) Every finite truncation's raw triad law is a restriction of the
    full finitely-supported `ℤ³` triad law. -/
theorem truncTriadLaw_isRestriction_full (T : Truncation) :
    IsRestriction (truncTriadLaw T) fullTriadLaw :=
  ⟨embedFullSol T, embedFullSol T, embedFullSol T, fun a b c => by
    change (triForm T a.1 b.1 c.1).re =
      (fullTriForm (embedFullMode T a.1) (embedFullMode T b.1) (embedFullMode T c.1)).re
    rw [fullTriForm_embedFullMode]⟩

/-- (J1, finite-to-continuum, symmetrized) Every finite truncation's polarized triad law is a
    restriction of `fullSymTriadLaw`. -/
theorem truncSymTriadLaw_isRestriction_full (T : Truncation) :
    IsRestriction (truncSymTriadLaw T) fullSymTriadLaw :=
  ⟨embedFullSol T, embedFullSol T, embedFullSol T, fun a b c => by
    change (1 / 2 : ℝ) * ((triForm T a.1 b.1 c.1).re + (triForm T b.1 a.1 c.1).re) =
      (1 / 2 : ℝ) * ((fullTriForm (embedFullMode T a.1) (embedFullMode T b.1) (embedFullMode T c.1)).re +
        (fullTriForm (embedFullMode T b.1) (embedFullMode T a.1) (embedFullMode T c.1)).re)
    rw [fullTriForm_embedFullMode, fullTriForm_embedFullMode]⟩

/-- (J1, nested finite truncations) For `T.K ⊆ T'.K` (both closed under negation), the raw
    triad law on `T` is a restriction of the raw triad law on `T'`. -/
theorem truncTriadLaw_isRestriction {T T' : Truncation} (hsub : T.K ⊆ T'.K) :
    IsRestriction (truncTriadLaw T) (truncTriadLaw T') := by
  refine ⟨extendSol hsub, extendSol hsub, extendSol hsub, fun a b c => ?_⟩
  change (triForm T a.1 b.1 c.1).re =
    (triForm T' (extendModeField hsub a.1) (extendModeField hsub b.1) (extendModeField hsub c.1)).re
  have hEmb : ∀ u : ModeField T, embedFullMode T' (extendModeField hsub u) = embedFullMode T u := by
    intro u; ext k j
    simp only [embedFullMode_apply, extendModeField]
    by_cases hk : k ∈ T.K
    · simp [hk, hsub hk]
    · by_cases hk' : k ∈ T'.K <;> simp [hk, hk']
  rw [← fullTriForm_embedFullMode T', ← fullTriForm_embedFullMode T, hEmb, hEmb, hEmb]

/-- (J1, nested finite truncations, symmetrized) For `T.K ⊆ T'.K`, `truncSymTriadLaw T` is a
    restriction of `truncSymTriadLaw T'`. -/
theorem truncSymTriadLaw_isRestriction {T T' : Truncation} (hsub : T.K ⊆ T'.K) :
    IsRestriction (truncSymTriadLaw T) (truncSymTriadLaw T') := by
  have hEmb : ∀ u : ModeField T, embedFullMode T' (extendModeField hsub u) = embedFullMode T u := by
    intro u; ext k j
    simp only [embedFullMode_apply, extendModeField]
    by_cases hk : k ∈ T.K
    · simp [hk, hsub hk]
    · by_cases hk' : k ∈ T'.K <;> simp [hk, hk']
  refine ⟨extendSol hsub, extendSol hsub, extendSol hsub, fun a b c => ?_⟩
  change (1 / 2 : ℝ) * ((triForm T a.1 b.1 c.1).re + (triForm T b.1 a.1 c.1).re) =
    (1 / 2 : ℝ) * ((triForm T' (extendModeField hsub a.1) (extendModeField hsub b.1)
      (extendModeField hsub c.1)).re +
      (triForm T' (extendModeField hsub b.1) (extendModeField hsub a.1)
      (extendModeField hsub c.1)).re)
  rw [← fullTriForm_embedFullMode T', ← fullTriForm_embedFullMode T',
    ← fullTriForm_embedFullMode T, ← fullTriForm_embedFullMode T, hEmb, hEmb, hEmb]

/-- (J1, border-rank monotonicity for nested truncations). -/
theorem truncTriadLaw_borderRank_mono {T T' : Truncation} (hsub : T.K ⊆ T'.K) :
    borderRank (truncTriadLaw T) ≤ borderRank (truncTriadLaw T') :=
  borderRank_mono_of_restriction (truncTriadLaw_isRestriction hsub)

theorem truncSymTriadLaw_borderRank_mono {T T' : Truncation} (hsub : T.K ⊆ T'.K) :
    borderRank (truncSymTriadLaw T) ≤ borderRank (truncSymTriadLaw T') :=
  borderRank_mono_of_restriction (truncSymTriadLaw_isRestriction hsub)

/-- (J1, border-rank monotonicity from every finite truncation to the continuum `ℤ³` law). -/
theorem truncTriadLaw_borderRank_le_full (T : Truncation) :
    borderRank (truncTriadLaw T) ≤ borderRank fullTriadLaw :=
  borderRank_mono_of_restriction (truncTriadLaw_isRestriction_full T)

theorem truncSymTriadLaw_borderRank_le_full (T : Truncation) :
    borderRank (truncSymTriadLaw T) ≤ borderRank fullSymTriadLaw :=
  borderRank_mono_of_restriction (truncSymTriadLaw_isRestriction_full T)

/-! ## Section 4: (J2) Unbounded Border Rank via Decoupled `3^t`-Scaled 3D Triad Blocks -/

/-- Scale a wavevector `k ∈ ℤ³` by an integer factor `c ∈ ℤ`. -/
def scaleWave (c : ℤ) (k : WaveVec) : WaveVec :=
  fun j => c * k j

lemma scaleWave_neg (c : ℤ) (k : WaveVec) : scaleWave c (-k) = -scaleWave c k := by
  ext j; simp [scaleWave]

lemma scaleWave_add (c : ℤ) (p q : WaveVec) :
    scaleWave c (p + q) = scaleWave c p + scaleWave c q := by
  ext j; simp [scaleWave, mul_add]

lemma kDot_scaleWave (c : ℤ) (k : WaveVec) (v : Vec3C) :
    kDot (scaleWave c k) v = (c : ℂ) * kDot k v := by
  unfold kDot scaleWave
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Every wavevector in `witnessK = {±(1,0,0), ±(0,1,0), ±(-1,-1,0)}` has coordinates in `{-1, 0, 1}`. -/
private lemma witnessK_coord_abs_le_one {w : WaveVec} (hw : w ∈ witnessK) (j : Fin 3) :
    |w j| ≤ 1 := by
  simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases j <;> norm_num [k1p, k1m, k2p, k2m, k3p, k3m]

/-- Every wavevector in `witnessK` has at least one coordinate of absolute value `1`. -/
private lemma witnessK_exists_coord_abs_eq_one {w : WaveVec} (hw : w ∈ witnessK) :
    ∃ j : Fin 3, |w j| = 1 := by
  simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num [k1p]⟩
  · exact ⟨0, by norm_num [k1m]⟩
  · exact ⟨1, by norm_num [k2p]⟩
  · exact ⟨1, by norm_num [k2m]⟩
  · exact ⟨0, by norm_num [k3p]⟩
  · exact ⟨0, by norm_num [k3m]⟩

/-- Core decoupling lemma: no closed triad `3^a u + 3^b v + 3^c w = 0` with `u, v, w ∈ witnessK`
    can have a strict maximum among the scales `a, b, c`. -/
private lemma scale_triad_no_strict_max {a b c : ℕ} {u v w : WaveVec}
    (hu : u ∈ witnessK) (hv : v ∈ witnessK) (hw : w ∈ witnessK)
    (hsum : scaleWave ((3 : ℤ) ^ a) u + scaleWave ((3 : ℤ) ^ b) v + scaleWave ((3 : ℤ) ^ c) w = 0)
    (hba : b ≤ a) (hca : c ≤ a) :
    b = a ∧ c = a := by
  by_cases hba_eq : b = a
  · subst hba_eq
    by_cases hca_eq : c = b
    · exact ⟨rfl, hca_eq⟩
    · exfalso
      have hlt : c < b := lt_of_le_of_ne hca hca_eq
      obtain ⟨j, hj⟩ := witnessK_exists_coord_abs_eq_one hw
      have hcoord := congrFun hsum j
      simp only [Pi.add_apply, Pi.zero_apply, scaleWave] at hcoord
      have hpow : (3 : ℤ) ^ b = (3 : ℤ) ^ c * (3 : ℤ) ^ (b - c) := by
        rw [← pow_add, Nat.add_sub_of_le hca]
      have h3c_pos : (0 : ℤ) < (3 : ℤ) ^ c := by positivity
      have hfactor : (3 : ℤ) ^ c * ((3 : ℤ) ^ (b - c) * (u j + v j) + w j) = 0 := by
        linear_combination hcoord - hpow * (u j + v j)
      have hzero : (3 : ℤ) ^ (b - c) * (u j + v j) + w j = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt h3c_pos)
      have h3ge : (3 : ℤ) ≤ (3 : ℤ) ^ (b - c) := by
        have h1 : 1 ≤ b - c := by omega
        calc
          (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (3 : ℤ) ^ (b - c) := pow_le_pow_right₀ (by norm_num) h1
      have habs : |(3 : ℤ) ^ (b - c) * (u j + v j)| = |w j| := by
        have hneg : (3 : ℤ) ^ (b - c) * (u j + v j) = -w j := by linarith
        rw [hneg, abs_neg]
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) h3ge), hj] at habs
      have hnn : 0 ≤ |u j + v j| := abs_nonneg _
      have hcases : |u j + v j| = 0 ∨ 1 ≤ |u j + v j| := by omega
      rcases hcases with h0 | h1
      · rw [h0, mul_zero] at habs; omega
      · nlinarith
  · by_cases hca_eq : c = a
    · subst hca_eq
      exfalso
      have hlt : b < c := lt_of_le_of_ne hba hba_eq
      obtain ⟨j, hj⟩ := witnessK_exists_coord_abs_eq_one hv
      have hcoord := congrFun hsum j
      simp only [Pi.add_apply, Pi.zero_apply, scaleWave] at hcoord
      have hpow : (3 : ℤ) ^ c = (3 : ℤ) ^ b * (3 : ℤ) ^ (c - b) := by
        rw [← pow_add, Nat.add_sub_of_le hba]
      have h3b_pos : (0 : ℤ) < (3 : ℤ) ^ b := by positivity
      have hfactor : (3 : ℤ) ^ b * ((3 : ℤ) ^ (c - b) * (u j + w j) + v j) = 0 := by
        linear_combination hcoord - hpow * (u j + w j)
      have hzero : (3 : ℤ) ^ (c - b) * (u j + w j) + v j = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt h3b_pos)
      have h3ge : (3 : ℤ) ≤ (3 : ℤ) ^ (c - b) := by
        have h1 : 1 ≤ c - b := by omega
        calc
          (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (3 : ℤ) ^ (c - b) := pow_le_pow_right₀ (by norm_num) h1
      have habs : |(3 : ℤ) ^ (c - b) * (u j + w j)| = |v j| := by
        have hneg : (3 : ℤ) ^ (c - b) * (u j + w j) = -v j := by linarith
        rw [hneg, abs_neg]
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) h3ge), hj] at habs
      have hnn : 0 ≤ |u j + w j| := abs_nonneg _
      have hcases : |u j + w j| = 0 ∨ 1 ≤ |u j + w j| := by omega
      rcases hcases with h0 | h1
      · rw [h0, mul_zero] at habs; omega
      · nlinarith
    · exfalso
      have hblt : b < a := lt_of_le_of_ne hba hba_eq
      have hclt : c < a := lt_of_le_of_ne hca hca_eq
      obtain ⟨j, hj⟩ := witnessK_exists_coord_abs_eq_one hu
      have hcoord := congrFun hsum j
      simp only [Pi.add_apply, Pi.zero_apply, scaleWave] at hcoord
      have h3a : (3 : ℤ) ^ a = 3 * (3 : ℤ) ^ (a - 1) := by
        have ha1 : a = (a - 1) + 1 := by omega
        conv_lhs => rw [ha1]
        rw [pow_succ, mul_comm]
      have h3b_le : (3 : ℤ) ^ b ≤ (3 : ℤ) ^ (a - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3c_le : (3 : ℤ) ^ c ≤ (3 : ℤ) ^ (a - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hv_le : |v j| ≤ 1 := witnessK_coord_abs_le_one hv j
      have hw_le : |w j| ≤ 1 := witnessK_coord_abs_le_one hw j
      have h1 : |(3 : ℤ) ^ a * u j| = (3 : ℤ) ^ a := by
        rw [abs_mul, abs_of_pos (by positivity), hj, mul_one]
      have h2 : |(3 : ℤ) ^ b * v j| ≤ (3 : ℤ) ^ (a - 1) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        nlinarith [show (0 : ℤ) < (3 : ℤ) ^ b by positivity]
      have h3 : |(3 : ℤ) ^ c * w j| ≤ (3 : ℤ) ^ (a - 1) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        nlinarith [show (0 : ℤ) < (3 : ℤ) ^ c by positivity]
      have htri : |(3 : ℤ) ^ a * u j| ≤ |(3 : ℤ) ^ b * v j| + |(3 : ℤ) ^ c * w j| := by
        have hneg : (3 : ℤ) ^ a * u j = -((3 : ℤ) ^ b * v j + (3 : ℤ) ^ c * w j) := by linarith
        rw [hneg, abs_neg]
        exact abs_add_le _ _
      have hpos : (0 : ℤ) < (3 : ℤ) ^ (a - 1) := by positivity
      linarith

/-- Full block-decoupling theorem: if three wavevectors from `3^a • witnessK`, `3^b • witnessK`,
    `3^c • witnessK` form a closed triad, then all three blocks coincide (`a = b ∧ b = c`). -/
theorem scale_triad_decouple {a b c : ℕ} {u v w : WaveVec}
    (hu : u ∈ witnessK) (hv : v ∈ witnessK) (hw : w ∈ witnessK)
    (hsum : scaleWave ((3 : ℤ) ^ a) u + scaleWave ((3 : ℤ) ^ b) v + scaleWave ((3 : ℤ) ^ c) w = 0) :
    a = b ∧ b = c := by
  by_cases hab : b ≤ a
  · by_cases hac : c ≤ a
    · obtain ⟨h1, h2⟩ := scale_triad_no_strict_max hu hv hw hsum hab hac
      exact ⟨h1.symm, h1.trans h2.symm⟩
    · have hsum' : scaleWave ((3 : ℤ) ^ c) w + scaleWave ((3 : ℤ) ^ a) u + scaleWave ((3 : ℤ) ^ b) v = 0 := by
        rw [← hsum]; abel
      obtain ⟨h1, h2⟩ := scale_triad_no_strict_max hw hu hv hsum' (by omega) (by omega)
      exact ⟨h1.trans h2.symm, h2⟩
  · by_cases hbc : c ≤ b
    · have hsum' : scaleWave ((3 : ℤ) ^ b) v + scaleWave ((3 : ℤ) ^ a) u + scaleWave ((3 : ℤ) ^ c) w = 0 := by
        rw [← hsum]; abel
      obtain ⟨h1, h2⟩ := scale_triad_no_strict_max hv hu hw hsum' (by omega) hbc
      exact ⟨h1, h2.symm⟩
    · have hsum' : scaleWave ((3 : ℤ) ^ c) w + scaleWave ((3 : ℤ) ^ a) u + scaleWave ((3 : ℤ) ^ b) v = 0 := by
        rw [← hsum]; abel
      obtain ⟨h1, h2⟩ := scale_triad_no_strict_max hw hu hv hsum' (by omega) (by omega)
      exact ⟨h1.trans h2.symm, h2⟩

/-- The finite set of wavevectors in `m` decoupled `3^t`-scaled 3D triad blocks (`6m` modes). -/
def blockK (m : ℕ) : Finset WaveVec :=
  (Finset.range m).biUnion fun t => witnessK.image (scaleWave ((3 : ℤ) ^ t))

/-- The finite Fourier truncation consisting of `m` decoupled `3^t`-scaled 3D triad blocks. -/
def blockTrunc (m : ℕ) : Truncation where
  K := blockK m
  neg_mem := by
    intro k hk
    simp only [blockK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hk ⊢
    rcases hk with ⟨t, ht, w, hw, rfl⟩
    refine ⟨t, ht, -w, witnessTrunc.neg_mem hw, ?_⟩
    exact scaleWave_neg ((3 : ℤ) ^ t) w

/-- Push an ambient witness field `f : WaveVec → Vec3C` forward onto block `t` (`3^t • witnessK`). -/
noncomputable def scaledField (t : ℕ) (f : WaveVec → Vec3C) : FullModeField :=
  Finsupp.onFinset (witnessK.image (scaleWave ((3 : ℤ) ^ t)))
    (fun k =>
      if k ∈ witnessK.image (scaleWave ((3 : ℤ) ^ t)) then
        f (fun j => k j / (3 : ℤ) ^ t)
      else 0)
    (by
      intro k hk
      by_contra hnot
      exact hk (ite_eq_right hnot))

lemma scaledField_apply_scaleWave (t : ℕ) (f : WaveVec → Vec3C) {w : WaveVec} (hw : w ∈ witnessK) :
    scaledField t f (scaleWave ((3 : ℤ) ^ t) w) = f w := by
  have hmem : scaleWave ((3 : ℤ) ^ t) w ∈ witnessK.image (scaleWave ((3 : ℤ) ^ t)) :=
    Finset.mem_image.mpr ⟨w, hw, rfl⟩
  rw [scaledField, Finsupp.onFinset_apply, ite_eq_left hmem]
  congr 1
  ext j
  simp only [scaleWave]
  have hne : ((3 : ℤ) ^ t) ≠ 0 := by positivity
  exact Int.mul_ediv_cancel_left (w j) hne

lemma scaledField_apply_of_not_mem (t : ℕ) (f : WaveVec → Vec3C) {k : WaveVec}
    (hk : k ∉ witnessK.image (scaleWave ((3 : ℤ) ^ t))) :
    scaledField t f k = 0 := by
  rw [scaledField, Finsupp.onFinset_apply, ite_eq_right hk]

lemma scaledField_support_subset (t : ℕ) (f : WaveVec → Vec3C) :
    (scaledField t f).support ⊆ witnessK.image (scaleWave ((3 : ℤ) ^ t)) :=
  Finsupp.support_onFinset_subset

lemma scaledField_incomp (t : ℕ) {f : WaveVec → Vec3C} (hf : ∀ k, kDot k (f k) = 0) :
    FullIsIncomp (scaledField t f) := by
  intro k
  by_cases hk : k ∈ witnessK.image (scaleWave ((3 : ℤ) ^ t))
  · rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    rw [scaledField_apply_scaleWave t f hw, kDot_scaleWave, hf w, mul_zero]
  · rw [scaledField_apply_of_not_mem t f hk, kDot_zero_right]

lemma scaledField_real (t : ℕ) {f : WaveVec → Vec3C} (hf : ∀ k, f (-k) = vecConj (f k)) :
    FullIsReal (scaledField t f) := by
  intro k
  by_cases hk : k ∈ witnessK.image (scaleWave ((3 : ℤ) ^ t))
  · rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    have hnw : -w ∈ witnessK := witnessTrunc.neg_mem hw
    rw [← scaleWave_neg, scaledField_apply_scaleWave t f hnw, scaledField_apply_scaleWave t f hw,
      hf w]
  · have hnk : -k ∉ witnessK.image (scaleWave ((3 : ℤ) ^ t)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hwEq⟩
      apply hk
      refine Finset.mem_image.mpr ⟨-w, witnessTrunc.neg_mem hw, ?_⟩
      rw [scaleWave_neg, hwEq, neg_neg]
    rw [scaledField_apply_of_not_mem t f hk, scaledField_apply_of_not_mem t f hnk, vecConj_zero]

/-- Restrict a `FullModeField` to `blockTrunc m` (provided its support lies in `blockK m`). -/
def restrictToBlock (m : ℕ) (u : FullModeField) : ModeField (blockTrunc m) :=
  fun k => u k.1

lemma embedFullMode_restrictToBlock {m : ℕ} {u : FullModeField} (hsupp : u.support ⊆ blockK m) :
    embedFullMode (blockTrunc m) (restrictToBlock m u) = u := by
  ext k j
  simp only [embedFullMode_apply, restrictToBlock]
  by_cases hk : k ∈ blockK m
  · simp [blockTrunc, hk]
  · simp only [blockTrunc, hk, ↓reduceDIte]
    have hnot : k ∉ u.support := fun hm => hk (hsupp hm)
    have hu0 : u k = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hu0]

/-- Block `t < m` basis solenoidal field `E_{(t, i)}` on `blockTrunc m`. -/
noncomputable def blockBasisSol (m : ℕ) (p : Fin m × Fin 2) :
    SolenoidalRealSpace (blockTrunc m) :=
  ⟨restrictToBlock m (scaledField p.1.val (wBasisVal p.2)),
    fun k => scaledField_incomp p.1.val (wBasisVal_incomp p.2) k.1,
    fun k => scaledField_real p.1.val (wBasisVal_real p.2) k.1⟩

/-- Global probe solenoidal field `P_r = ∑_{t : Fin m} scaledField t (wProbeVal r)` on `blockTrunc m`. -/
noncomputable def blockProbeFull (m : ℕ) (r : Fin 3) : FullModeField :=
  ∑ t : Fin m, scaledField t.val (wProbeVal r)

lemma blockBasis_support_subset (m : ℕ) (p : Fin m × Fin 2) :
    (scaledField p.1.val (wBasisVal p.2)).support ⊆ blockK m := by
  intro k hk
  have h1 := scaledField_support_subset p.1.val (wBasisVal p.2) hk
  exact Finset.mem_biUnion.mpr ⟨p.1.val, Finset.mem_range.mpr p.1.isLt, h1⟩

lemma blockProbeFull_support_subset (m : ℕ) (r : Fin 3) :
    (blockProbeFull m r).support ⊆ blockK m := by
  intro k hk
  have hmem : k ∈ (Finset.univ : Finset (Fin m)).biUnion
      (fun t => (scaledField t.val (wProbeVal r)).support) :=
    Finsupp.support_finsetSum hk
  rcases Finset.mem_biUnion.mp hmem with ⟨t, _, ht⟩
  exact Finset.mem_biUnion.mpr ⟨t.val, Finset.mem_range.mpr t.isLt,
    scaledField_support_subset t.val (wProbeVal r) ht⟩

lemma blockProbeFull_incomp (m : ℕ) (r : Fin 3) : FullIsIncomp (blockProbeFull m r) := by
  intro k
  unfold blockProbeFull
  rw [Finsupp.finsetSum_apply, kDot_sum_right]
  exact Finset.sum_eq_zero fun t _ => scaledField_incomp t.val (wProbeVal_incomp r) k

lemma blockProbeFull_real (m : ℕ) (r : Fin 3) : FullIsReal (blockProbeFull m r) := by
  intro k
  unfold blockProbeFull
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, vecConj_sum]
  exact Finset.sum_congr rfl fun t _ => scaledField_real t.val (wProbeVal_real r) k

noncomputable def blockProbeSol (m : ℕ) (r : Fin 3) : SolenoidalRealSpace (blockTrunc m) :=
  ⟨restrictToBlock m (blockProbeFull m r),
    fun k => blockProbeFull_incomp m r k.1,
    fun k => blockProbeFull_real m r k.1⟩

/-- Cross-block `fullTriForm` between scaled witness blocks vanishes whenever `t₁, t₂, t₃` are not
    all equal, and equals `3^t * triForm witnessTrunc` when `t₁ = t₂ = t₃ = t`. -/
lemma fullTriForm_scaled_blocks (t₁ t₂ t₃ : ℕ) (a b c : WaveVec → Vec3C)
    (hcI : ∀ k, kDot k (c k) = 0) (_hcR : ∀ k, c (-k) = vecConj (c k)) :
    fullTriForm (scaledField t₁ a) (scaledField t₂ b) (scaledField t₃ c) =
      if t₁ = t₂ ∧ t₂ = t₃ then
        ((3 : ℤ) ^ t₁ : ℂ) *
          triForm witnessTrunc (restrictField witnessTrunc a)
            (restrictField witnessTrunc b) (restrictField witnessTrunc c)
      else 0 := by
  rw [fullTriForm_eq_sum_of_subset (scaledField_support_subset t₁ a)
    (scaledField_support_subset t₂ b)]
  have hinj : ∀ t : ℕ, Function.Injective (scaleWave ((3 : ℤ) ^ t)) := by
    intro t x y hxy
    ext j
    have hj := congrFun hxy j
    simp only [scaleWave] at hj
    exact mul_left_cancel₀ (by positivity : ((3 : ℤ) ^ t) ≠ 0) hj
  rw [Finset.sum_image (fun x _ y _ h => hinj t₁ h)]
  simp_rw [Finset.sum_image (fun x _ y _ h => hinj t₂ h)]
  by_cases heq : t₁ = t₂ ∧ t₂ = t₃
  · rcases heq with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    rw [triForm_eq_double_sum witnessTrunc]
    rw [Finset.mul_sum]
    change (∑ p ∈ witnessTrunc.K, ∑ q ∈ witnessTrunc.K, _) = _
    rw [← Finset.sum_coe_sort witnessTrunc.K]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort witnessTrunc.K]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [scaledField_apply_scaleWave t₁ a p.2, scaledField_apply_scaleWave t₁ b q.2,
      ← scaleWave_add, kDot_scaleWave]
    by_cases hpq : p.1 + q.1 ∈ witnessTrunc.K
    · rw [dite_eq_left hpq, scaledField_apply_scaleWave t₁ c hpq]
      have hleray1 : cDot (vecConj (c (p.1 + q.1)))
          (leray (scaleWave ((3 : ℤ) ^ t₁) (p.1 + q.1)) (b q.1)) =
          cDot (vecConj (c (p.1 + q.1))) (b q.1) :=
        cDot_vecConj_leray_of_incomp (by rw [kDot_scaleWave, hcI, mul_zero]) _
      have hleray2 : cDot (vecConj (c (p.1 + q.1))) (leray (p.1 + q.1) (b q.1)) =
          cDot (vecConj (c (p.1 + q.1))) (b q.1) :=
        cDot_vecConj_leray_of_incomp (hcI (p.1 + q.1)) _
      dsimp only [restrictField]
      rw [hleray1, hleray2]
      push_cast
      ring
    · rw [dite_eq_right hpq]
      have hnotmem : scaleWave ((3 : ℤ) ^ t₁) (p.1 + q.1) ∉
          witnessK.image (scaleWave ((3 : ℤ) ^ t₁)) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨w, hw, hwEq⟩
        have hEq : w = p.1 + q.1 := hinj t₁ hwEq
        exact hpq (hEq ▸ hw)
      rw [scaledField_apply_of_not_mem t₁ c hnotmem, vecConj_zero, cDot_zero_left, mul_zero,
        mul_zero]
  · rw [ite_eq_right heq]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have hnotmem : scaleWave ((3 : ℤ) ^ t₁) p + scaleWave ((3 : ℤ) ^ t₂) q ∉
        witnessK.image (scaleWave ((3 : ℤ) ^ t₃)) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, hwEq⟩
      have hnw : -w ∈ witnessK := witnessTrunc.neg_mem hw
      have hsum0 : scaleWave ((3 : ℤ) ^ t₁) p + scaleWave ((3 : ℤ) ^ t₂) q +
          scaleWave ((3 : ℤ) ^ t₃) (-w) = 0 := by
        rw [scaleWave_neg, hwEq, add_neg_cancel]
      exact heq (scale_triad_decouple hp hq hnw hsum0)
    rw [scaledField_apply_of_not_mem t₃ c hnotmem, vecConj_zero, cDot_zero_left, mul_zero]

/-- The `2m × 2m` block-diagonal slice triple extracted from `truncSymTriadLaw (blockTrunc m)`:
    `M_r ((t₁, i), (t₂, j)) = δ_{t₁, t₂} · 3^{t₁} · nsSlicesR witnessTrunc r i j`. -/
noncomputable def blockSlices (m : ℕ) : SliceTriple (Fin m × Fin 2) ℝ :=
  fun r p q =>
    if p.1 = q.1 then (3 : ℝ) ^ p.1.val * nsSlicesR witnessTrunc r p.2 q.2 else 0

/-- Exact evaluation of `truncSymTriadLaw (blockTrunc m)` on the `2m` basis fields and 3 probes. -/
theorem truncSymTriadLaw_block_eval (m : ℕ) (r : Fin 3) (p q : Fin m × Fin 2) :
    truncSymTriadLaw (blockTrunc m) (blockBasisSol m p) (blockBasisSol m q) (blockProbeSol m r) =
      blockSlices m r p q := by
  have htri : ∀ (p' q' : Fin m × Fin 2),
      triForm (blockTrunc m) (blockBasisSol m p').1 (blockBasisSol m q').1 (blockProbeSol m r).1 =
        if p'.1 = q'.1 then
          ((3 : ℤ) ^ p'.1.val : ℂ) *
            triForm witnessTrunc (wBasis witnessTrunc p'.2).1 (wBasis witnessTrunc q'.2).1
              (wProbe witnessTrunc r).1
        else 0 := by
    intro p' q'
    rw [← fullTriForm_embedFullMode (blockTrunc m)]
    change fullTriForm
      (embedFullMode (blockTrunc m) (restrictToBlock m (scaledField p'.1.val (wBasisVal p'.2))))
      (embedFullMode (blockTrunc m) (restrictToBlock m (scaledField q'.1.val (wBasisVal q'.2))))
      (embedFullMode (blockTrunc m) (restrictToBlock m (blockProbeFull m r))) = _
    rw [embedFullMode_restrictToBlock (blockBasis_support_subset m p'),
      embedFullMode_restrictToBlock (blockBasis_support_subset m q'),
      embedFullMode_restrictToBlock (blockProbeFull_support_subset m r)]
    unfold blockProbeFull
    have hsum : ∀ (S : Finset (Fin m)),
        fullTriForm (scaledField p'.1.val (wBasisVal p'.2))
          (scaledField q'.1.val (wBasisVal q'.2))
          (∑ t ∈ S, scaledField t.val (wProbeVal r)) =
        ∑ t ∈ S, fullTriForm (scaledField p'.1.val (wBasisVal p'.2))
          (scaledField q'.1.val (wBasisVal q'.2))
          (scaledField t.val (wProbeVal r)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold fullTriForm
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
          simp [vecConj_zero, cDot_zero_left]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, fullTriForm_add_right, ih]
    rw [hsum Finset.univ]
    simp_rw [fullTriForm_scaled_blocks _ _ _ _ _ _ (wProbeVal_incomp r) (wProbeVal_real r)]
    by_cases hpq : p'.1 = q'.1
    · rw [ite_eq_left hpq]
      rw [Finset.sum_eq_single p'.1]
      · simp [hpq, wBasis, wProbe]
      · intro t _ ht
        have hne : ¬ (p'.1.val = q'.1.val ∧ q'.1.val = t.val) := by
          rintro ⟨_, h2⟩
          exact ht (Fin.ext (h2.symm.trans (congrArg Fin.val hpq.symm)))
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hpq]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : ¬ (p'.1.val = q'.1.val ∧ q'.1.val = t.val) := by
        rintro ⟨h1, _⟩
        exact hpq (Fin.ext h1)
      rw [ite_eq_right hne]
  rw [truncSymTriadLaw_apply]
  unfold symTriForm blockSlices nsSlicesR nsSlicesC symTriForm
  rw [htri p q, htri q p]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left hpq, ite_eq_left hpq.symm, ite_eq_left hpq]
    have hcast : (((3 : ℤ) ^ p.1.val : ℂ) : ℂ) = (((3 : ℝ) ^ p.1.val : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpq]
    have hfactor :
        (1 / 2 : ℂ) * ((((3 : ℤ) ^ q.1.val : ℂ)) *
            triForm witnessTrunc (wBasis witnessTrunc p.2).1 (wBasis witnessTrunc q.2).1
              (wProbe witnessTrunc r).1 +
          (((3 : ℤ) ^ q.1.val : ℂ)) *
            triForm witnessTrunc (wBasis witnessTrunc q.2).1 (wBasis witnessTrunc p.2).1
              (wProbe witnessTrunc r).1) =
        (((3 : ℝ) ^ q.1.val : ℝ) : ℂ) *
          ((1 / 2 : ℂ) *
            (triForm witnessTrunc (wBasis witnessTrunc p.2).1 (wBasis witnessTrunc q.2).1
              (wProbe witnessTrunc r).1 +
             triForm witnessTrunc (wBasis witnessTrunc q.2).1 (wBasis witnessTrunc p.2).1
              (wProbe witnessTrunc r).1)) := by
      push_cast; ring
    rw [hfactor, Complex.re_ofReal_mul]
  · have hqp : q.1 ≠ p.1 := Ne.symm hpq
    rw [ite_eq_right hpq, ite_eq_right hqp, ite_eq_right hpq]
    simp

/-- `sliceTripleLaw (blockSlices m)` is a restriction of `cycleSlots312 (truncSymTriadLaw (blockTrunc m))`. -/
theorem blockSlices_isRestriction (m : ℕ) :
    IsRestriction (sliceTripleLaw (blockSlices m))
      (cycleSlots312 (truncSymTriadLaw (blockTrunc m))) :=
  sliceTripleLaw_isRestriction_of_eval _ (blockSlices m)
    (blockProbeSol m) (blockBasisSol m) (blockBasisSol m)
    (fun r p q => truncSymTriadLaw_block_eval m r p q)

/-- Exact nonvanishing of the separating test on the `2m × 2m` decoupled triad block slices
    for every `m ≥ 1`. -/
theorem blockSlices_separatingTest_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    Whole.separatingTest (blockSlices m 0) (blockSlices m 1) (blockSlices m 2) ≠ 0 := by
  let d0 : Fin m × Fin 2 → ℝ := fun x => -2 * (3 : ℝ) ^ x.1.val
  let d1 : Fin m × Fin 2 → ℝ := fun x => if x.2 = 0 then -2 * (3 : ℝ) ^ x.1.val else 0
  have hM0 : blockSlices m 0 = Matrix.diagonal d0 := by
    ext p q
    unfold blockSlices d0
    rw [nsSlicesR_zero witnessTrunc Subset.rfl]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      rcases p with ⟨p1, p2⟩
      fin_cases p2 <;> norm_num <;> ring
    · simp only [Matrix.diagonal_apply_ne _ hpq]
      by_cases h1 : p.1 = q.1
      · rw [ite_eq_left h1]
        have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        fin_cases p2 <;> fin_cases q2 <;> simp_all
      · rw [ite_eq_right h1]
  have hM1 : blockSlices m 1 = Matrix.diagonal d1 := by
    ext p q
    unfold blockSlices d1
    rw [nsSlicesR_one witnessTrunc Subset.rfl]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      rcases p with ⟨p1, p2⟩
      fin_cases p2
      · simp; ring
      · simp
    · simp only [Matrix.diagonal_apply_ne _ hpq]
      by_cases h1 : p.1 = q.1
      · rw [ite_eq_left h1]
        have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        fin_cases p2 <;> fin_cases q2 <;> simp_all
      · rw [ite_eq_right h1]
  have hM2_01 : blockSlices m 2 (⟨0, hm⟩, 0) (⟨0, hm⟩, 1) = -1 := by
    unfold blockSlices
    rw [nsSlicesR_two witnessTrunc Subset.rfl]
    simp
  let p0 : Fin m × Fin 2 := (⟨0, hm⟩, 0)
  let p1 : Fin m × Fin 2 := (⟨0, hm⟩, 1)
  have hadj : adjugate (blockSlices m 0) =
      Matrix.diagonal (fun x => ∏ y ∈ Finset.univ.erase x, d0 y) := by
    rw [hM0, Matrix.adjugate_diagonal]
  have hentry : Whole.separatingTest (blockSlices m 0) (blockSlices m 1) (blockSlices m 2) p0 p1 =
      2 * ∏ y ∈ Finset.univ.erase p0, d0 y := by
    unfold Whole.separatingTest
    rw [Matrix.sub_apply, hM1, hadj, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hd1_p0 : d1 p0 = -2 := by simp [d1, p0]
    have hd1_p1 : d1 p1 = 0 := by simp [d1, p1]
    rw [hd1_p0, hd1_p1, hM2_01]
    ring
  intro hzero
  have h0 := congrFun (congrFun hzero p0) p1
  rw [Matrix.zero_apply, hentry] at h0
  have hprod_ne : (∏ y ∈ Finset.univ.erase p0, d0 y) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro y _
    dsimp only [d0]
    have hpow : (0 : ℝ) < (3 : ℝ) ^ y.1.val := by positivity
    linarith
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  exact mul_ne_zero h2_ne hprod_ne h0

/-- (J2, polarized Fourier truncation lower bound) For every `m ≥ 1`, `blockTrunc m` contains
    (as a restriction) a `2m × 2m` slice triple with `S ≠ 0`, so its polarized triad law has
    border rank at least `2 * m + 1`. -/
theorem blockTrunc_sym_borderRank_ge {m : ℕ} (hm : 1 ≤ m) :
    (∀ r : ℕ, HasBorderRankLe r (truncSymTriadLaw (blockTrunc m)) → 2 * m + 1 ≤ r) ∧
    ((2 * m + 1 : ℕ) : ℕ∞) ≤ borderRank (truncSymTriadLaw (blockTrunc m)) := by
  have hS := blockSlices_separatingTest_ne_zero hm
  have hcard : Fintype.card (Fin m × Fin 2) = 2 * m := by
    simp [Fintype.card_prod, mul_comm]
  have hcyc := borderRank_ge_card_succ_of_separatingTest_ne_zero hS (blockSlices_isRestriction m)
  rw [hcard] at hcyc
  have hbound : ∀ r : ℕ, HasBorderRankLe r (truncSymTriadLaw (blockTrunc m)) → 2 * m + 1 ≤ r :=
    fun r hr => hcyc.1 r hr.cycleSlots312
  exact ⟨hbound, le_iInf₂ fun r hr => Nat.cast_le.mpr (hbound r hr)⟩

/-- (J2, raw Fourier truncation lower bound) For every `m ≥ 1`, the raw triad law on
    `blockTrunc m` has border rank at least `m + 1`. -/
theorem blockTrunc_raw_borderRank_ge {m : ℕ} (hm : 1 ≤ m) :
    (∀ r : ℕ, HasBorderRankLe r (truncTriadLaw (blockTrunc m)) → m + 1 ≤ r) ∧
    ((m + 1 : ℕ) : ℕ∞) ≤ borderRank (truncTriadLaw (blockTrunc m)) := by
  have hsym := (blockTrunc_sym_borderRank_ge hm).1
  have hbound : ∀ r : ℕ, HasBorderRankLe r (truncTriadLaw (blockTrunc m)) → m + 1 ≤ r := by
    intro r hr
    have h2 : 2 * m + 1 ≤ 2 * r := hsym (2 * r) hr.symFirstTwo
    omega
  exact ⟨hbound, le_iInf₂ fun r hr => Nat.cast_le.mpr (hbound r hr)⟩

/-- (J2, unboundedness across finite truncations) For every `n : ℕ`, there exists a finite
    Fourier truncation `T` (closed under negation) whose polarized and raw triad laws both
    have border rank strictly greater than `n`. -/
theorem truncations_borderRank_unbounded (n : ℕ) :
    ∃ T : Truncation,
      ((n : ℕ∞) < borderRank (truncSymTriadLaw T)) ∧
      ((n : ℕ∞) < borderRank (truncTriadLaw T)) := by
  refine ⟨blockTrunc (n + 1), ?_, ?_⟩
  · have hge := (blockTrunc_sym_borderRank_ge (m := n + 1) (by omega)).2
    have hlt : (n : ℕ∞) < ((2 * (n + 1) + 1 : ℕ) : ℕ∞) := by
      exact Nat.cast_lt.mpr (by omega)
    exact lt_of_lt_of_le hlt hge
  · have hge := (blockTrunc_raw_borderRank_ge (m := n + 1) (by omega)).2
    have hlt : (n : ℕ∞) < (((n + 1) + 1 : ℕ) : ℕ∞) := by
      exact Nat.cast_lt.mpr (by omega)
    exact lt_of_lt_of_le hlt hge

/-! ## Section 5: (J3) No Finite Record for the Continuum Fluid Law -/

/-- (J3) The full polarized continuum triad law on finitely supported fields over `ℤ³` has
    no finite border rank. -/
theorem fullSymTriadLaw_no_finite_borderRank (r : ℕ) :
    ¬ HasBorderRankLe r fullSymTriadLaw := by
  intro hr
  have htrunc : HasBorderRankLe r (truncSymTriadLaw (blockTrunc (r + 1))) :=
    hr.of_restriction (truncSymTriadLaw_isRestriction_full (blockTrunc (r + 1)))
  have hge := (blockTrunc_sym_borderRank_ge (m := r + 1) (by omega)).1 r htrunc
  omega

/-- (J3) The full polarized continuum triad law has no finite separated-product rank. -/
theorem fullSymTriadLaw_no_finite_rank (r : ℕ) :
    ¬ HasRankLe r fullSymTriadLaw :=
  fun hr => fullSymTriadLaw_no_finite_borderRank r (HasBorderRankLe.of_rankLe hr)

/-- (J3) `borderRank fullSymTriadLaw = ⊤`. -/
theorem fullSymTriadLaw_borderRank_eq_top :
    borderRank fullSymTriadLaw = ⊤ :=
  borderRank_eq_top_iff.mpr fullSymTriadLaw_no_finite_borderRank

/-- (J3) The full raw continuum triad law on finitely supported fields over `ℤ³` has no
    finite border rank. -/
theorem fullTriadLaw_no_finite_borderRank (r : ℕ) :
    ¬ HasBorderRankLe r fullTriadLaw := by
  intro hr
  exact fullSymTriadLaw_no_finite_borderRank (2 * r) hr.symFirstTwo

/-- (J3) The full raw continuum triad law has no finite separated-product rank. -/
theorem fullTriadLaw_no_finite_rank (r : ℕ) :
    ¬ HasRankLe r fullTriadLaw :=
  fun hr => fullTriadLaw_no_finite_borderRank r (HasBorderRankLe.of_rankLe hr)

/-- (J3) `borderRank fullTriadLaw = ⊤`. -/
theorem fullTriadLaw_borderRank_eq_top :
    borderRank fullTriadLaw = ⊤ :=
  borderRank_eq_top_iff.mpr fullTriadLaw_no_finite_borderRank

/-- (J3, every finite record is a cut) Any trilinear law `R` on `FullSolenoidalRealSpace` of
    finite separated-product rank or finite border rank strictly disagrees with both
    `fullSymTriadLaw` and `fullTriadLaw` on some triple of finitely supported solenoidal fields. -/
theorem continuum_finite_record_is_cut
    {r : ℕ}
    {R : TrilinearLaw FullSolenoidalRealSpace FullSolenoidalRealSpace FullSolenoidalRealSpace}
    (hR : HasBorderRankLe r R) :
    (R ≠ fullSymTriadLaw ∧ ∃ a b c, R a b c ≠ fullSymTriadLaw a b c) ∧
    (R ≠ fullTriadLaw ∧ ∃ a b c, R a b c ≠ fullTriadLaw a b c) := by
  have hne_sym : R ≠ fullSymTriadLaw := by
    intro hEq
    rw [hEq] at hR
    exact fullSymTriadLaw_no_finite_borderRank r hR
  have hne_raw : R ≠ fullTriadLaw := by
    intro hEq
    rw [hEq] at hR
    exact fullTriadLaw_no_finite_borderRank r hR
  have hex_sym : ∃ a b c, R a b c ≠ fullSymTriadLaw a b c := by
    by_contra h
    push Not at h
    apply hne_sym
    ext a b c
    exact h a b c
  have hex_raw : ∃ a b c, R a b c ≠ fullTriadLaw a b c := by
    by_contra h
    push Not at h
    apply hne_raw
    ext a b c
    exact h a b c
  exact ⟨⟨hne_sym, hex_sym⟩, ⟨hne_raw, hex_raw⟩⟩

/-! ## Section 6: (J4 & Zeitlin Embedding) Finite `T_n`, Zeitlin `u(2m)`, and Infinite Matrices -/

/-- The `n × n` real matrix-multiplication trilinear law `T_n(A, B, C) = trace(A * B * C)`. -/
def matMulLaw (n : ℕ) :
    TrilinearLaw (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) where
  toFun A :=
    { toFun := fun B =>
        { toFun := fun C => Matrix.trace (A * B * C)
          map_add' := fun C₁ C₂ => by simp [mul_add, Matrix.trace_add]
          map_smul' := fun r C => by simp }
      map_add' := fun B₁ B₂ => by ext C; simp [mul_add, add_mul, Matrix.trace_add]
      map_smul' := fun r B => by ext C; simp }
  map_add' A₁ A₂ := by ext B C; simp [add_mul, Matrix.trace_add]
  map_smul' r A := by ext B C; simp

/-- The `n² × n²` separating-test witness slice triple `(L I, L E₀₁, L E₁₀)` of `T_n` for `n ≥ 2`. -/
noncomputable def matMulWitness (n : ℕ) (hn : 2 ≤ n) : SliceTriple (Fin n × Fin n) ℝ :=
  ![Whole.leftMulMatrix (1 : Matrix (Fin n) (Fin n) ℝ),
    Whole.leftMulMatrix (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : ℝ)),
    Whole.leftMulMatrix (Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ (1 : ℝ))]

/-- Helper: reindexing a product of square matrices along an equivalence `e`. -/
private lemma reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => by simp

private lemma reindex_sub_self {α β R : Type*} [Sub R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by
  ext i j; rfl

private lemma trace_reindex_self {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (A : Matrix α α R) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  unfold Matrix.trace Matrix.diag
  rw [← Equiv.sum_comp e]
  simp [Matrix.reindex_apply]

private lemma trace_fromBlocks_zero {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (A : Matrix α α R) :
    Matrix.trace (Matrix.fromBlocks A (0 : Matrix α β R) (0 : Matrix β α R) (0 : Matrix β β R)) =
      Matrix.trace A := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp

/-- For every `n ≥ 2`, the `n² × n²` witness slices of `T_n` have nonvanishing separating test. -/
theorem matMulWitness_separatingTest_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    Whole.separatingTest (matMulWitness n hn 0) (matMulWitness n hn 1) (matMulWitness n hn 2) ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
  have h0 : matMulWitness n hn 0 = Whole.leftMulMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
  have h1 : matMulWitness n hn 1 = Whole.leftMulMatrix (Matrix.single i0 i1 (1 : ℝ)) := rfl
  have h2 : matMulWitness n hn 2 = Whole.leftMulMatrix (Matrix.single i1 i0 (1 : ℝ)) := rfl
  have hS : Whole.separatingTest (matMulWitness n hn 0) (matMulWitness n hn 1) (matMulWitness n hn 2) =
      Whole.leftMulMatrix (Matrix.single i0 i0 (1 : ℝ) - Matrix.single i1 i1 (1 : ℝ)) := by
    unfold Whole.separatingTest
    rw [h0, h1, h2, Whole.leftMulMatrix_one, Matrix.adjugate_one, mul_one, mul_one,
      ← Whole.leftMulMatrix_mul, ← Whole.leftMulMatrix_mul, ← Whole.leftMulMatrix_sub]
    simp [Matrix.single_mul_single_same]
  intro hzero
  rw [hS] at hzero
  have hentry := congrFun (congrFun hzero (i0, i0)) (i0, i0)
  rw [Whole.leftMulMatrix_apply, Matrix.zero_apply] at hentry
  simp [Matrix.single, h01.symm] at hentry

/-- `sliceTripleLaw (matMulWitness n hn)` is a restriction of `matMulLaw n`. -/
theorem matMulWitness_isRestriction {n : ℕ} (hn : 2 ≤ n) :
    IsRestriction (sliceTripleLaw (matMulWitness n hn)) (matMulLaw n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let X : Fin 3 → Matrix (Fin n) (Fin n) ℝ :=
    ![1, Matrix.single i0 i1 (1 : ℝ), Matrix.single i1 i0 (1 : ℝ)]
  refine sliceTripleLaw_isRestriction_of_eval (matMulLaw n) (matMulWitness n hn)
    (fun k => (X k)ᵀ)
    (fun p => Matrix.single p.1 p.2 (1 : ℝ))
    (fun q => Matrix.single q.2 q.1 (1 : ℝ)) ?_
  intro k p q
  have hX : matMulWitness n hn k = Whole.leftMulMatrix (X k) := by
    fin_cases k <;> rfl
  rw [hX, Whole.leftMulMatrix_apply]
  change Matrix.trace ((X k)ᵀ * Matrix.single p.1 p.2 (1 : ℝ) * Matrix.single q.2 q.1 (1 : ℝ)) =
    if p.2 = q.2 then X k p.1 q.1 else 0
  rw [Matrix.mul_assoc]
  by_cases hbd : p.2 = q.2
  · rw [ite_eq_left hbd, ← hbd, Matrix.single_mul_single_same, mul_one]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single]
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single p.1]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ q.1) h
  · rw [ite_eq_right hbd, Matrix.single_mul_single_of_ne _ _ _ _ hbd, Matrix.mul_zero, Matrix.trace_zero]

/-- (J4, cuts-versus-whole border-rank lower bound for `T_n`) For every `n ≥ 2`, `n × n` matrix
    multiplication has border rank strictly exceeding the cut size `n²`: `n² + 1 ≤ borderRank T_n`. -/
theorem matMulLaw_borderRank_ge {n : ℕ} (hn : 2 ≤ n) :
    (∀ r : ℕ, HasBorderRankLe r (matMulLaw n) → n ^ 2 + 1 ≤ r) ∧
    ((n ^ 2 + 1 : ℕ) : ℕ∞) ≤ borderRank (matMulLaw n) := by
  have h := borderRank_ge_card_succ_of_separatingTest_ne_zero
    (matMulWitness_separatingTest_ne_zero hn) (matMulWitness_isRestriction hn)
  have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [hcard] at h
  exact h

/-! ### Zeitlin / Block-Commutator Embeddings into Matrix-Fluid Brackets -/

/-- The real matrix-commutator bracket trilinear law `([P, Z], W) ↦ trace((P Z - Z P) W)`. -/
def matCommLaw (N : ℕ) :
    TrilinearLaw (Matrix (Fin N) (Fin N) ℝ) (Matrix (Fin N) (Fin N) ℝ) (Matrix (Fin N) (Fin N) ℝ) where
  toFun P :=
    { toFun := fun Z =>
        { toFun := fun W => Matrix.trace ((P * Z - Z * P) * W)
          map_add' := fun W₁ W₂ => by simp [mul_add, Matrix.trace_add]
          map_smul' := fun r W => by simp }
      map_add' := fun Z₁ Z₂ => by
        ext W
        have h : (P * (Z₁ + Z₂) - (Z₁ + Z₂) * P) * W =
            (P * Z₁ - Z₁ * P) * W + (P * Z₂ - Z₂ * P) * W := by
          simp only [mul_add, add_mul, sub_mul]; abel
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, h, Matrix.trace_add]
      map_smul' := fun r Z => by
        ext W
        have h : (P * (r • Z) - (r • Z) * P) * W = r • ((P * Z - Z * P) * W) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, h, Matrix.trace_smul] }
  map_add' P₁ P₂ := by
    ext Z W
    have h : ((P₁ + P₂) * Z - Z * (P₁ + P₂)) * W =
        (P₁ * Z - Z * P₁) * W + (P₂ * Z - Z * P₂) * W := by
      simp only [mul_add, add_mul, sub_mul]; abel
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, h, Matrix.trace_add]
  map_smul' r P := by
    ext Z W
    have h : ((r • P) * Z - Z * (r • P)) * W = r • ((P * Z - Z * P) * W) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, h, Matrix.trace_smul]

/-- Helper equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` for `2 × 2` block matrices. -/
private def blockEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  (finSumFinEquiv (m := m) (n := m)).trans (finCongr (by omega))

/-- Reindex a `(Fin m ⊕ Fin m)` square matrix to `Fin (2 * m)` via `blockEquiv m`. -/
private def reindexBlock {R : Type*} (m : ℕ) (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.reindex (blockEquiv m) (blockEquiv m) M

/-- (J2, block-commutator embedding via `Whole.block_commutator`) `T_m` is a restriction of the
    `2m × 2m` real matrix commutator law `matCommLaw (2 * m)`. -/
theorem matMulLaw_isRestriction_matCommLaw (m : ℕ) :
    IsRestriction (matMulLaw m) (matCommLaw (2 * m)) := by
  let f : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    { toFun := fun A => reindexBlock m (Matrix.fromBlocks 0 A 0 0)
      map_add' := fun A₁ A₂ => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp
      map_smul' := fun r A => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          RingHom.id_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp }
  let g : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    { toFun := fun B => reindexBlock m (Matrix.fromBlocks 0 0 B 0)
      map_add' := fun B₁ B₂ => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp
      map_smul' := fun r B => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          RingHom.id_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp }
  let h : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    { toFun := fun C => reindexBlock m (Matrix.fromBlocks C 0 0 0)
      map_add' := fun C₁ C₂ => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp
      map_smul' := fun r C => by
        ext i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          RingHom.id_apply]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp }
  refine ⟨f, g, h, fun A B C => ?_⟩
  change Matrix.trace (A * B * C) =
    Matrix.trace ((reindexBlock m (Matrix.fromBlocks 0 A 0 0) *
      reindexBlock m (Matrix.fromBlocks 0 0 B 0) -
      reindexBlock m (Matrix.fromBlocks 0 0 B 0) *
      reindexBlock m (Matrix.fromBlocks 0 A 0 0)) *
      reindexBlock m (Matrix.fromBlocks C 0 0 0))
  unfold reindexBlock
  rw [reindex_mul_self, reindex_mul_self, reindex_sub_self,
    Whole.block_commutator A B, reindex_mul_self, Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero]
  rw [trace_reindex_self, trace_fromBlocks_zero]

/-- Skew-Hermitian `N × N` complex matrices `u(N) = { X : Matrix (Fin N) (Fin N) ℂ | Xᴴ = -X }`
    as a real vector space (the Lie algebra of Zeitlin's matrix-Euler truncation). -/
def SkewHermMat (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := { X | Xᴴ = -X }
  zero_mem' := by simp
  add_mem' := by
    rintro X Y (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    show (X + Y)ᴴ = -(X + Y)
    rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  smul_mem' := by
    rintro r X (hX : Xᴴ = -X)
    show (r • X)ᴴ = -(r • X)
    ext i j
    have hji := congrFun (congrFun hX i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hji
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hji]
    ring

private noncomputable def zeitlinFun {N : ℕ} (P Z W : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace ((P * Z - Z * P) * W)).re

private lemma rsmul_matC {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (r • M : Matrix (Fin N) (Fin N) ℂ) = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- Zeitlin's `u(N)` matrix-fluid commutator trilinear law:
    `zeitlinLaw N P Z W = (1 / 2) * Re(trace((P * Z - Z * P) * W))`. -/
noncomputable def zeitlinLaw (N : ℕ) :
    TrilinearLaw (SkewHermMat N) (SkewHermMat N) (SkewHermMat N) where
  toFun P :=
    { toFun := fun Z =>
        { toFun := fun W => zeitlinFun P.1 Z.1 W.1
          map_add' := fun W₁ W₂ => by
            change zeitlinFun P.1 Z.1 (W₁.1 + W₂.1) = zeitlinFun P.1 Z.1 W₁.1 + zeitlinFun P.1 Z.1 W₂.1
            unfold zeitlinFun
            rw [mul_add, Matrix.trace_add, Complex.add_re]; ring
          map_smul' := fun r W => by
            change zeitlinFun P.1 Z.1 (r • W.1) = r * zeitlinFun P.1 Z.1 W.1
            unfold zeitlinFun
            rw [rsmul_matC, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
            ring }
      map_add' := fun Z₁ Z₂ => by
        apply LinearMap.ext; intro W
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        change zeitlinFun P.1 (Z₁.1 + Z₂.1) W.1 = zeitlinFun P.1 Z₁.1 W.1 + zeitlinFun P.1 Z₂.1 W.1
        unfold zeitlinFun
        have h : (P.1 * (Z₁.1 + Z₂.1) - (Z₁.1 + Z₂.1) * P.1) * W.1 =
            (P.1 * Z₁.1 - Z₁.1 * P.1) * W.1 + (P.1 * Z₂.1 - Z₂.1 * P.1) * W.1 := by
          simp only [mul_add, add_mul, sub_mul]; abel
        rw [h, Matrix.trace_add, Complex.add_re]; ring
      map_smul' := fun r Z => by
        apply LinearMap.ext; intro W
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        change zeitlinFun P.1 (r • Z.1) W.1 = r * zeitlinFun P.1 Z.1 W.1
        unfold zeitlinFun
        rw [rsmul_matC, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring }
  map_add' P₁ P₂ := by
    apply LinearMap.ext; intro Z; apply LinearMap.ext; intro W
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    change zeitlinFun (P₁.1 + P₂.1) Z.1 W.1 = zeitlinFun P₁.1 Z.1 W.1 + zeitlinFun P₂.1 Z.1 W.1
    unfold zeitlinFun
    have h : ((P₁.1 + P₂.1) * Z.1 - Z.1 * (P₁.1 + P₂.1)) * W.1 =
        (P₁.1 * Z.1 - Z.1 * P₁.1) * W.1 + (P₂.1 * Z.1 - Z.1 * P₂.1) * W.1 := by
      simp only [mul_add, add_mul, sub_mul]; abel
    rw [h, Matrix.trace_add, Complex.add_re]; ring
  map_smul' r P := by
    apply LinearMap.ext; intro Z; apply LinearMap.ext; intro W
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    change zeitlinFun (r • P.1) Z.1 W.1 = r * zeitlinFun P.1 Z.1 W.1
    unfold zeitlinFun
    rw [rsmul_matC, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring

/-- Skew-Hermitian probe block `W(C) = (1/2) ((C - Cᵀ) - i (C + Cᵀ)) ∈ u(m)` recovering
    `2 * trace(A * B * C)` when paired against `Whole.physical_block`. -/
private noncomputable def physicalW {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (((1 / 2 : ℂ)) • (Whole.complexify (C - Cᵀ) - Complex.I • Whole.complexify (C + Cᵀ)))
    0 0 0

private lemma physicalW_skew {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    (physicalW C)ᴴ = -physicalW C := by
  ext i j
  cases i <;> cases j <;>
    simp [physicalW, Matrix.conjTranspose_apply, Whole.complexify, Matrix.fromBlocks]
  ring

/-- (J2, Zeitlin `u(2m)` real-form embedding via `Whole.physicalP`, `Whole.physicalZ`,
    `Whole.physical_block`) For every `m`, `T_m` is a restriction of Zeitlin's `u(2m)`
    matrix-fluid bracket `zeitlinLaw (2 * m)`. -/
theorem matMulLaw_isRestriction_zeitlinLaw (m : ℕ) :
    IsRestriction (matMulLaw m) (zeitlinLaw (2 * m)) := by
  have hreindex_skew : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
      Mᴴ = -M → (reindexBlock m M)ᴴ = -reindexBlock m M := by
    intro M hM
    ext i j
    simp only [reindexBlock, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.neg_apply]
    exact congrFun (congrFun hM ((blockEquiv m).symm i)) ((blockEquiv m).symm j)
  let f : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] SkewHermMat (2 * m) :=
    { toFun := fun A => ⟨reindexBlock m (Whole.physicalP A), hreindex_skew _ (Whole.physicalP_skew A)⟩
      map_add' := fun A₁ A₂ => by
        apply Subtype.ext; ext i j
        change reindexBlock m (Whole.physicalP (A₁ + A₂)) i j =
          reindexBlock m (Whole.physicalP A₁) i j + reindexBlock m (Whole.physicalP A₂) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Whole.physicalP,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> (simp; try ring)
      map_smul' := fun r A => by
        apply Subtype.ext; ext i j
        change reindexBlock m (Whole.physicalP (r • A)) i j =
          (r : ℂ) * reindexBlock m (Whole.physicalP A) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Whole.physicalP,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> simp }
  let g : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] SkewHermMat (2 * m) :=
    { toFun := fun B => ⟨reindexBlock m (Whole.physicalZ B), hreindex_skew _ (Whole.physicalZ_skew B)⟩
      map_add' := fun B₁ B₂ => by
        apply Subtype.ext; ext i j
        change reindexBlock m (Whole.physicalZ (B₁ + B₂)) i j =
          reindexBlock m (Whole.physicalZ B₁) i j + reindexBlock m (Whole.physicalZ B₂) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Whole.physicalZ,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> (simp; try ring)
      map_smul' := fun r B => by
        apply Subtype.ext; ext i j
        change reindexBlock m (Whole.physicalZ (r • B)) i j =
          (r : ℂ) * reindexBlock m (Whole.physicalZ B) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Whole.physicalZ,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> (simp; try ring) }
  let h : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] SkewHermMat (2 * m) :=
    { toFun := fun C => ⟨reindexBlock m (physicalW C), hreindex_skew _ (physicalW_skew C)⟩
      map_add' := fun C₁ C₂ => by
        apply Subtype.ext; ext i j
        change reindexBlock m (physicalW (C₁ + C₂)) i j =
          reindexBlock m (physicalW C₁) i j + reindexBlock m (physicalW C₂) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, physicalW,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> (simp; try ring)
      map_smul' := fun r C => by
        apply Subtype.ext; ext i j
        change reindexBlock m (physicalW (r • C)) i j =
          (r : ℂ) * reindexBlock m (physicalW C) i j
        simp only [reindexBlock, Matrix.reindex_apply, Matrix.submatrix_apply, physicalW,
          Whole.complexify]
        cases (blockEquiv m).symm i <;> cases (blockEquiv m).symm j <;> (simp; try ring) }
  refine ⟨f, g, h, fun A B C => ?_⟩
  change Matrix.trace (A * B * C) =
    (1 / 2 : ℝ) * (Matrix.trace ((reindexBlock m (Whole.physicalP A) *
      reindexBlock m (Whole.physicalZ B) -
      reindexBlock m (Whole.physicalZ B) *
      reindexBlock m (Whole.physicalP A)) *
      reindexBlock m (physicalW C))).re
  unfold reindexBlock
  rw [reindex_mul_self, reindex_mul_self, reindex_sub_self,
    reindex_mul_self, trace_reindex_self]
  -- Evaluate the trace using only the `(1,1)` block of `[physicalP A, physicalZ B]`
  let D := Whole.physicalP A * Whole.physicalZ B - Whole.physicalZ B * Whole.physicalP A
  let W₁₁ : Matrix (Fin m) (Fin m) ℂ :=
    ((1 / 2 : ℂ)) • (Whole.complexify (C - Cᵀ) - Complex.I • Whole.complexify (C + Cᵀ))
  have htrace_block : Matrix.trace (D * physicalW C) = Matrix.trace (D.toBlocks₁₁ * W₁₁) := by
    unfold Matrix.trace Matrix.diag
    rw [Fintype.sum_sum_type]
    have hright : (∑ x : Fin m, (D * physicalW C) (Sum.inr x) (Sum.inr x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [physicalW]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [physicalW, W₁₁, Matrix.toBlocks₁₁]
  rw [htrace_block, show D.toBlocks₁₁ =
    (1 + Complex.I) • Whole.complexify (A * B) - (1 - Complex.I) • (Whole.complexify (A * B))ᵀ
    from Whole.physical_block A B]
  -- Compute Re(trace(X * W₁₁)) = 2 * trace(A * B * C)
  let M : Matrix (Fin m) (Fin m) ℝ := A * B
  have hre : (Matrix.trace (((1 + Complex.I) • Whole.complexify M -
      (1 - Complex.I) • (Whole.complexify M)ᵀ) * W₁₁)).re =
      2 * Matrix.trace (M * C) := by
    have hre_entry : ∀ i k : Fin m,
        ((((1 + Complex.I) • Whole.complexify M -
          (1 - Complex.I) • (Whole.complexify M)ᵀ) * W₁₁) i k).re =
        (M * C + Mᵀ * Cᵀ) i k := by
      intro i k
      simp only [Matrix.mul_apply, Matrix.add_apply, W₁₁, Whole.complexify, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        smul_eq_mul, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    unfold Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    simp_rw [hre_entry]
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    have hT : (∑ i : Fin m, (Mᵀ * Cᵀ) i i) = ∑ i : Fin m, (M * C) i i := by
      change Matrix.trace (Mᵀ * Cᵀ) = Matrix.trace (M * C)
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    rw [hT, two_mul]
  rw [hre]
  ring

/-- (J2, Zeitlin / commutator border-rank lower bounds) For every `m ≥ 2`, both the `2m × 2m`
    real matrix commutator law and Zeitlin's `u(2m)` matrix-fluid bracket have border rank at
    least `m² + 1`. -/
theorem matCommLaw_borderRank_ge {m : ℕ} (hm : 2 ≤ m) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ borderRank (matCommLaw (2 * m)) :=
  (matMulLaw_borderRank_ge hm).2.trans
    (borderRank_mono_of_restriction (matMulLaw_isRestriction_matCommLaw m))

theorem zeitlinLaw_borderRank_ge {m : ℕ} (hm : 2 ≤ m) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ borderRank (zeitlinLaw (2 * m)) :=
  (matMulLaw_borderRank_ge hm).2.trans
    (borderRank_mono_of_restriction (matMulLaw_isRestriction_zeitlinLaw m))

/-! ### (J4) Infinite Finitely-Supported `ℕ × ℕ` Matrices -/

/-- Finitely supported real `ℕ × ℕ` matrices. -/
abbrev InfMat := (ℕ × ℕ) →₀ ℝ

/-- Matrix-multiplication trace form `trace(A * B * C)` on finitely supported `ℕ × ℕ` matrices:
    `∑_{(i, j) ∈ supp A} ∑_{(j', k) ∈ supp B} δ_{j, j'} A_{ij} B_{j'k} C_{ki}`. -/
noncomputable def infMatMulFun (A B C : InfMat) : ℝ :=
  ∑ p ∈ A.support, ∑ q ∈ B.support,
    if p.2 = q.1 then A p * B q * C (q.2, p.1) else 0

lemma infMatMulFun_eq_sum_of_subset {A B C : InfMat} {S₁ S₂ : Finset (ℕ × ℕ)}
    (h1 : A.support ⊆ S₁) (h2 : B.support ⊆ S₂) :
    infMatMulFun A B C =
      ∑ p ∈ S₁, ∑ q ∈ S₂,
        if p.2 = q.1 then A p * B q * C (q.2, p.1) else 0 := by
  unfold infMatMulFun
  have hinner : ∀ p,
      (∑ q ∈ B.support, if p.2 = q.1 then A p * B q * C (q.2, p.1) else 0) =
      ∑ q ∈ S₂, if p.2 = q.1 then A p * B q * C (q.2, p.1) else 0 := by
    intro p
    refine Finset.sum_subset h2 fun q _ hq => ?_
    have hbq : B q = 0 := Finsupp.notMem_support_iff.mp hq
    simp [hbq]
  simp_rw [hinner]
  refine Finset.sum_subset h1 fun p _ hp => ?_
  have hap : A p = 0 := Finsupp.notMem_support_iff.mp hp
  exact Finset.sum_eq_zero fun q _ => by simp [hap]

/-- Infinite matrix multiplication as a real trilinear law on `InfMat := (ℕ × ℕ) →₀ ℝ`. -/
noncomputable def infMatMulLaw : TrilinearLaw InfMat InfMat InfMat where
  toFun A :=
    { toFun := fun B =>
        { toFun := fun C => infMatMulFun A B C
          map_add' := fun C₁ C₂ => by
            unfold infMatMulFun
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp only [Finsupp.coe_add, Pi.add_apply]; ring
            · simp
          map_smul' := fun r C => by
            unfold infMatMulFun
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
            · simp }
      map_add' := fun B₁ B₂ => by
        apply LinearMap.ext; intro C
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        let S := B₁.support ∪ B₂.support
        rw [infMatMulFun_eq_sum_of_subset Subset.rfl Finsupp.support_add,
          infMatMulFun_eq_sum_of_subset Subset.rfl (S₂ := S) Finset.subset_union_left,
          infMatMulFun_eq_sum_of_subset Subset.rfl (S₂ := S) Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · simp only [Finsupp.coe_add, Pi.add_apply]; ring
        · simp
      map_smul' := fun r B => by
        apply LinearMap.ext; intro C
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [infMatMulFun_eq_sum_of_subset Subset.rfl Finsupp.support_smul]
        unfold infMatMulFun
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
        · simp }
  map_add' A₁ A₂ := by
    apply LinearMap.ext; intro B; apply LinearMap.ext; intro C
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    let S := A₁.support ∪ A₂.support
    rw [infMatMulFun_eq_sum_of_subset Finsupp.support_add Subset.rfl,
      infMatMulFun_eq_sum_of_subset (S₁ := S) Finset.subset_union_left Subset.rfl,
      infMatMulFun_eq_sum_of_subset (S₁ := S) Finset.subset_union_right Subset.rfl,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [Finsupp.coe_add, Pi.add_apply]; ring
    · simp
  map_smul' r A := by
    apply LinearMap.ext; intro B; apply LinearMap.ext; intro C
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [infMatMulFun_eq_sum_of_subset Finsupp.support_smul Subset.rfl]
    unfold infMatMulFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp

/-- Linear embedding of `n × n` matrices into the top-left `n × n` block of `InfMat`. -/
noncomputable def embedInfMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] InfMat where
  toFun M :=
    Finsupp.onFinset (Finset.range n ×ˢ Finset.range n)
      (fun p => if h1 : p.1 < n then if h2 : p.2 < n then M ⟨p.1, h1⟩ ⟨p.2, h2⟩ else 0 else 0)
      (by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range]
        by_contra hnot
        by_cases h1 : p.1 < n
        · have h2 : ¬ p.2 < n := fun h2 => hnot ⟨h1, h2⟩
          exact hp (by simp [h1, h2])
        · exact hp (by simp [h1]))
  map_add' M₁ M₂ := by
    ext p
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r M := by
    ext p
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.onFinset_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- (J4, restriction) Every finite `n × n` matrix-multiplication law `T_n` is a restriction of
    `infMatMulLaw`. -/
theorem matMulLaw_isRestriction_infMatMulLaw (n : ℕ) :
    IsRestriction (matMulLaw n) infMatMulLaw := by
  refine ⟨embedInfMat n, embedInfMat n, embedInfMat n, fun A B C => ?_⟩
  change Matrix.trace (A * B * C) = infMatMulFun (embedInfMat n A) (embedInfMat n B) (embedInfMat n C)
  have hsupp : ∀ M, (embedInfMat n M).support ⊆ Finset.range n ×ˢ Finset.range n := fun M => by
    dsimp only [embedInfMat, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finsupp.support_onFinset_subset
  rw [infMatMulFun_eq_sum_of_subset (hsupp A) (hsupp B)]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_product, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  trans ∑ j : Fin n, ∑ k : Fin n, A i j * B j k * C k i
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Finset.sum_range]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [embedInfMat, i.isLt, j.isLt, k.isLt]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : j.val ≠ j'.val := fun h => hj' (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Finset.sum_comm]

/-- (J4) Infinite matrix multiplication on finitely supported `ℕ × ℕ` matrices has no finite
    border rank. -/
theorem infMatMulLaw_no_finite_borderRank (r : ℕ) :
    ¬ HasBorderRankLe r infMatMulLaw := by
  intro hr
  let n := r + 2
  have hn_eq : n = r + 2 := rfl
  have hn : 2 ≤ n := by omega
  have hTn : HasBorderRankLe r (matMulLaw n) :=
    hr.of_restriction (matMulLaw_isRestriction_infMatMulLaw n)
  have hge := (matMulLaw_borderRank_ge hn).1 r hTn
  nlinarith

/-- (J4) Infinite matrix multiplication has no finite separated-product rank. -/
theorem infMatMulLaw_no_finite_rank (r : ℕ) :
    ¬ HasRankLe r infMatMulLaw :=
  fun hr => infMatMulLaw_no_finite_borderRank r (HasBorderRankLe.of_rankLe hr)

/-- (J4) `borderRank infMatMulLaw = ⊤`. -/
theorem infMatMulLaw_borderRank_eq_top :
    borderRank infMatMulLaw = ⊤ :=
  borderRank_eq_top_iff.mpr infMatMulLaw_no_finite_borderRank

/-- (J3 and J4, no finite separated-product record) No finite record `R : Finset Cell` separates the continuum fluid
    triad law or infinite matrix multiplication. -/
theorem no_finite_separated_record {Cell : Type*} :
    (¬ ∃ R : Finset Cell, HasBorderRankLe R.card fullSymTriadLaw) ∧
    (¬ ∃ R : Finset Cell, HasBorderRankLe R.card fullTriadLaw) ∧
    (¬ ∃ R : Finset Cell, HasBorderRankLe R.card infMatMulLaw) :=
  ⟨fun ⟨R, hR⟩ => fullSymTriadLaw_no_finite_borderRank R.card hR,
   fun ⟨R, hR⟩ => fullTriadLaw_no_finite_borderRank R.card hR,
   fun ⟨R, hR⟩ => infMatMulLaw_no_finite_borderRank R.card hR⟩

/-! ## Section 7: (J5) Thermodynamic Registration Heat Exceeds Every Finite Bound -/

/-- Helper: given `Q : ℝ` and a positive per-cell cost `c > 0`, find `m ≥ 1` with `Q < (2m + 1) * c`. -/
private lemma exists_scale_heat_gt {c : ℝ} (hc : 0 < c) (Q : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ Q < ((2 * m + 1 : ℕ) : ℝ) * c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Q / c)
  refine ⟨N + 1, by omega, ?_⟩
  have h1 : Q / c < ((2 * (N + 1) + 1 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((2 * (N + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2 * (N + 1) + 1 by omega)
    exact lt_of_lt_of_le hN hle
  exact (div_lt_iff₀ hc).mp h1

/-- (J5, continuum fluid registration heat) Under Landauer's principle (`Unification.Registration.Registrar`),
    for every finite heat bound `Q : ℝ`, there exists a finite Fourier truncation `T` such that
    every finite record `R` holding enough separated-product cells to represent `truncSymTriadLaw T`
    dissipates strictly more heat than `Q`. -/
theorem continuum_registration_heat_unbounded {Cell : Type*} (reg : Registrar Cell) (Q : ℝ) :
    ∃ T : Truncation,
      ∀ R : Finset Cell,
        HasBorderRankLe R.card (truncSymTriadLaw T) → Q < reg.recordHeat R := by
  obtain ⟨m, hm, hQm⟩ := exists_scale_heat_gt reg.landauerBit_pos Q
  refine ⟨blockTrunc m, fun R hR => ?_⟩
  have hcard : 2 * m + 1 ≤ R.card := (blockTrunc_sym_borderRank_ge hm).1 R.card hR
  have hcast : ((2 * m + 1 : ℕ) : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr hcard
  calc
    Q < ((2 * m + 1 : ℕ) : ℝ) * (reg.kT * Real.log 2) := hQm
    _ ≤ (R.card : ℝ) * (reg.kT * Real.log 2) :=
        mul_le_mul_of_nonneg_right hcast reg.landauerBit_pos.le
    _ ≤ reg.recordHeat R := reg.recordHeat_ge_card_mul_landauer R

/-- (J5, raw triad registration heat) Same unbounded heat lower bound for `truncTriadLaw T`. -/
theorem continuum_raw_registration_heat_unbounded {Cell : Type*} (reg : Registrar Cell) (Q : ℝ) :
    ∃ T : Truncation,
      ∀ R : Finset Cell,
        HasBorderRankLe R.card (truncTriadLaw T) → Q < reg.recordHeat R := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Q / (reg.kT * Real.log 2))
  refine ⟨blockTrunc (N + 1), fun R hR => ?_⟩
  have hcard : (N + 1) + 1 ≤ R.card := (blockTrunc_raw_borderRank_ge (m := N + 1) (by omega)).1 R.card hR
  have hlt : Q / (reg.kT * Real.log 2) < (R.card : ℝ) := by
    have hle : (N : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr (by omega)
    exact lt_of_lt_of_le hN hle
  calc
    Q < (R.card : ℝ) * (reg.kT * Real.log 2) := (div_lt_iff₀ reg.landauerBit_pos).mp hlt
    _ ≤ reg.recordHeat R := reg.recordHeat_ge_card_mul_landauer R

/-- (J5, infinite-matrix / Zeitlin registration heat) For every finite heat bound `Q : ℝ`,
    there exists `n ≥ 2` such that registering `T_n` (or Zeitlin's `u(2n)` bracket) in separated
    products dissipates strictly more heat than `Q`. -/
theorem infMat_registration_heat_unbounded {Cell : Type*} (reg : Registrar Cell) (Q : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧
      (∀ R : Finset Cell, HasBorderRankLe R.card (matMulLaw n) → Q < reg.recordHeat R) ∧
      (∀ R : Finset Cell, HasBorderRankLe R.card (zeitlinLaw (2 * n)) → Q < reg.recordHeat R) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Q / (reg.kT * Real.log 2))
  let n := N + 2
  have hn_eq : n = N + 2 := rfl
  have hn : 2 ≤ n := by omega
  have hN_le : N ≤ n ^ 2 + 1 := by nlinarith
  refine ⟨n, hn, fun R hR => ?_, fun R hR => ?_⟩
  · have hcard : n ^ 2 + 1 ≤ R.card := (matMulLaw_borderRank_ge hn).1 R.card hR
    have hlt : Q / (reg.kT * Real.log 2) < (R.card : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (hN_le.trans hcard))
    exact lt_of_lt_of_le ((div_lt_iff₀ reg.landauerBit_pos).mp hlt)
      (reg.recordHeat_ge_card_mul_landauer R)
  · have hR' : HasBorderRankLe R.card (matMulLaw n) :=
      hR.of_restriction (matMulLaw_isRestriction_zeitlinLaw n)
    have hcard : n ^ 2 + 1 ≤ R.card := (matMulLaw_borderRank_ge hn).1 R.card hR'
    have hlt : Q / (reg.kT * Real.log 2) < (R.card : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (hN_le.trans hcard))
    exact lt_of_lt_of_le ((div_lt_iff₀ reg.landauerBit_pos).mp hlt)
      (reg.recordHeat_ge_card_mul_landauer R)

/-! ## Section 8: (J6) Unbounded Measurement Time for Finite Truncations -/

/-- A rate-bounded registration channel writing at most `B > 0` record cells per unit registered
    time (instantiated directly from `Unification.CodeTiming.CodeLayer.bandwidth`). -/
structure BoundedRateChannel where
  /-- Maximum registration rate `B > 0` (cells per unit registered time). -/
  rate : ℝ
  /-- Positivity of the maximum registration rate (`B > 0`). -/
  rate_pos : 0 < rate

/-- Construct a `BoundedRateChannel` directly from a `Unification.CodeTiming.CodeLayer`. -/
def BoundedRateChannel.ofCodeLayer (L : CodeLayer) : BoundedRateChannel where
  rate := L.bandwidth
  rate_pos := L.bandwidth_pos

/-- Any protocol writing `cells` cells in duration `Δt` at rate bounded by `B > 0` requires
    time at least `cells / B`. -/
theorem measurement_time_ge_of_rate_bound {B : ℝ} (hB : 0 < B) {cells : ℕ} {Δt : ℝ}
    (hrate : (cells : ℝ) ≤ B * Δt) :
    (cells : ℝ) / B ≤ Δt :=
  (div_le_iff₀' hB).mpr hrate

/-- (J6, unbounded measurement time for continuum fluid truncations) At any bounded registration
    rate `B > 0` (`ch.rate`), for every finite time bound `T_max : ℝ`, there exists a finite
    Fourier truncation `T` such that writing a separated-product record of `truncSymTriadLaw T`
    takes strictly longer than `T_max`. -/
theorem continuum_measurement_time_unbounded (ch : BoundedRateChannel) (T_max : ℝ) :
    ∃ T : Truncation,
      ∀ (cells : ℕ) (Δt : ℝ),
        HasBorderRankLe cells (truncSymTriadLaw T) →
        (cells : ℝ) ≤ ch.rate * Δt →
        T_max < Δt := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T_max * ch.rate)
  refine ⟨blockTrunc (N + 1), fun cells Δt hcells hrate => ?_⟩
  have hcard : 2 * (N + 1) + 1 ≤ cells :=
    (blockTrunc_sym_borderRank_ge (m := N + 1) (by omega)).1 cells hcells
  have hN_lt : T_max * ch.rate < (cells : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (by omega))
  have hlt_mul : T_max * ch.rate < ch.rate * Δt := lt_of_lt_of_le hN_lt hrate
  have hlt_mul' : T_max * ch.rate < Δt * ch.rate := by linarith
  exact (mul_lt_mul_iff_left₀ ch.rate_pos).mp hlt_mul'

/-- (J6, direct `Unification.CodeTiming.CodeLayer` form) Under any `CodeLayer` `L` of
    bandwidth `L.bandwidth > 0`, for every finite duration `T_max : ℝ`, there exists a finite
    Fourier truncation `T` such that any interval `[a, b]` on which `L.recordsWritten v a b`
    suffices to separate `truncSymTriadLaw T` must satisfy `T_max < b - a`. -/
theorem continuum_codeLayer_recordsWritten_time_unbounded (L : CodeLayer) (T_max : ℝ) :
    ∃ T : Truncation,
      ∀ (v : ℝ → ℝ) (a b : ℝ),
        a ≤ b →
        IntervalIntegrable v MeasureTheory.volume a b →
        (∀ τ ∈ Set.Icc a b, 0 ≤ v τ) →
        HasBorderRankLe (L.recordsWritten v a b) (truncSymTriadLaw T) →
        T_max < b - a := by
  obtain ⟨T, hT⟩ := continuum_measurement_time_unbounded (BoundedRateChannel.ofCodeLayer L) T_max
  refine ⟨T, fun v a b hab hv hnn hrec => ?_⟩
  have hfloor : (L.recordsWritten v a b : ℝ) ≤ L.registeredTime v a b :=
    Nat.floor_le (L.registeredTime_nonneg hab hnn)
  have hbw : L.registeredTime v a b ≤ L.bandwidth * (b - a) :=
    L.registeredTime_le_bandwidth_mul hab hv hnn
  exact hT (L.recordsWritten v a b) (b - a) hrec (hfloor.trans hbw)

/-- (J6, infinite-matrix measurement time) At any bounded registration rate `B > 0`, the time
    needed to write a separated-product record of `T_n` exceeds every finite bound `T_max : ℝ`. -/
theorem infMat_measurement_time_unbounded (ch : BoundedRateChannel) (T_max : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧
      ∀ (cells : ℕ) (Δt : ℝ),
        HasBorderRankLe cells (matMulLaw n) →
        (cells : ℝ) ≤ ch.rate * Δt →
        T_max < Δt := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T_max * ch.rate)
  let n := N + 2
  have hn_eq : n = N + 2 := rfl
  have hn : 2 ≤ n := by omega
  have hN_le : N ≤ n ^ 2 + 1 := by nlinarith
  refine ⟨n, hn, fun cells Δt hcells hrate => ?_⟩
  have hcard : n ^ 2 + 1 ≤ cells := (matMulLaw_borderRank_ge hn).1 cells hcells
  have hN_lt : T_max * ch.rate < (cells : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (hN_le.trans hcard))
  have hlt_mul : T_max * ch.rate < Δt * ch.rate := by linarith
  exact (mul_lt_mul_iff_left₀ ch.rate_pos).mp hlt_mul

/-- A single finite Fourier truncation exceeds any given heat and time bounds for
every adequate separated-product record written within the channel bandwidth. -/
theorem continuum_registration_heat_and_time_unbounded {Cell : Type*}
    (reg : Registrar Cell) (ch : BoundedRateChannel) (Q T_max : ℝ) :
    ∃ T : Truncation, IsRestriction (truncSymTriadLaw T) fullSymTriadLaw ∧
      ∀ (R : Finset Cell) (Δt : ℝ),
        HasBorderRankLe R.card (truncSymTriadLaw T) →
        (R.card : ℝ) ≤ ch.rate * Δt →
        Q < reg.recordHeat R ∧ T_max < Δt := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Q / (reg.kT * Real.log 2)) (T_max * ch.rate))
  refine ⟨blockTrunc (N + 1), truncSymTriadLaw_isRestriction_full _, fun R Δt hR hrate => ?_⟩
  have hcard : 2 * (N + 1) + 1 ≤ R.card :=
    (blockTrunc_sym_borderRank_ge (m := N + 1) (by omega)).1 R.card hR
  have hbound : max (Q / (reg.kT * Real.log 2)) (T_max * ch.rate) < (R.card : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (by omega))
  refine ⟨?_, ?_⟩
  · have hQ := (div_lt_iff₀ reg.landauerBit_pos).mp ((le_max_left _ _).trans_lt hbound)
    exact hQ.trans_le (reg.recordHeat_ge_card_mul_landauer R)
  · have htime := ((le_max_right _ _).trans_lt hbound).trans_le hrate
    exact (mul_lt_mul_iff_left₀ ch.rate_pos).mp (by simpa [mul_comm] using htime)

/-! ## Section 9: (J7) Synchronisation as Linear Equivalence -/

/-! ### Part 9A: General Trilinear Synchronisation (Groupoid, Border Rank, Triangle Obstruction) -/

/-- A synchronisation between two trilinear wholes `L₁` and `L₂` is a triple of invertible
    real linear maps `(e₁, e₂, e₃)` (one per leg) carrying `L₁` identically to `L₂`
    (tensor isomorphism). It couples the two wholes structurally without factoring either
    one into separated record cells. -/
structure TrilinearSync {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (L₁ : TrilinearLaw U₁ V₁ W₁) (L₂ : TrilinearLaw U₂ V₂ W₂) where
  /-- Invertible linear map on leg 1. -/
  e₁ : U₁ ≃ₗ[ℝ] U₂
  /-- Invertible linear map on leg 2. -/
  e₂ : V₁ ≃ₗ[ℝ] V₂
  /-- Invertible linear map on leg 3. -/
  e₃ : W₁ ≃ₗ[ℝ] W₂
  /-- Compatibility: `(e₁, e₂, e₃)` carries `L₁` onto `L₂`. -/
  map_law : ∀ u v w, L₂ (e₁ u) (e₂ v) (e₃ w) = L₁ u v w

namespace TrilinearSync

/-- Identity synchronisation (groupoid identity). -/
def refl {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) : TrilinearSync L L where
  e₁ := LinearEquiv.refl ℝ U
  e₂ := LinearEquiv.refl ℝ V
  e₃ := LinearEquiv.refl ℝ W
  map_law := fun _ _ _ => rfl

/-- Composition of synchronisations (groupoid composition). -/
def trans {U₁ V₁ W₁ U₂ V₂ W₂ U₃ V₃ W₃ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    [AddCommGroup U₃] [Module ℝ U₃] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup W₃] [Module ℝ W₃]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂} {L₃ : TrilinearLaw U₃ V₃ W₃}
    (s₁ : TrilinearSync L₁ L₂) (s₂ : TrilinearSync L₂ L₃) : TrilinearSync L₁ L₃ where
  e₁ := s₁.e₁.trans s₂.e₁
  e₂ := s₁.e₂.trans s₂.e₂
  e₃ := s₁.e₃.trans s₂.e₃
  map_law := fun u v w => by
    change L₃ (s₂.e₁ (s₁.e₁ u)) (s₂.e₂ (s₁.e₂ v)) (s₂.e₃ (s₁.e₃ w)) = L₁ u v w
    rw [s₂.map_law, s₁.map_law]

/-- Inverse synchronisation (groupoid inverse). -/
def symm {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) : TrilinearSync L₂ L₁ where
  e₁ := s.e₁.symm
  e₂ := s.e₂.symm
  e₃ := s.e₃.symm
  map_law := fun u v w => by
    have h := s.map_law (s.e₁.symm u) (s.e₂.symm v) (s.e₃.symm w)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- Groupoid associativity, unit, and inverse laws for `TrilinearSync`. -/
theorem trans_assoc {U₁ V₁ W₁ U₂ V₂ W₂ U₃ V₃ W₃ U₄ V₄ W₄ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    [AddCommGroup U₃] [Module ℝ U₃] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup W₃] [Module ℝ W₃]
    [AddCommGroup U₄] [Module ℝ U₄] [AddCommGroup V₄] [Module ℝ V₄] [AddCommGroup W₄] [Module ℝ W₄]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    {L₃ : TrilinearLaw U₃ V₃ W₃} {L₄ : TrilinearLaw U₄ V₄ W₄}
    (s₁ : TrilinearSync L₁ L₂) (s₂ : TrilinearSync L₂ L₃) (s₃ : TrilinearSync L₃ L₄) :
    (s₁.trans s₂).trans s₃ = s₁.trans (s₂.trans s₃) := by
  cases s₁; cases s₂; cases s₃; rfl

theorem refl_trans {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    (refl L₁).trans s = s := by
  cases s; rfl

theorem trans_refl {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    s.trans (refl L₂) = s := by
  cases s; rfl

theorem trans_symm {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    s.trans s.symm = refl L₁ := by
  cases s
  simp [trans, symm, refl]

theorem symm_trans {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    s.symm.trans s = refl L₂ := by
  cases s
  simp [trans, symm, refl]

/-- Every synchronisation induces a restriction in both directions. -/
theorem isRestriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    IsRestriction L₁ L₂ :=
  ⟨s.e₁.toLinearMap, s.e₂.toLinearMap, s.e₃.toLinearMap, fun u v w => (s.map_law u v w).symm⟩

/-- Synchronisation preserves exact separated-product rank. -/
theorem hasRankLe_iff {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) (r : ℕ) :
    HasRankLe r L₁ ↔ HasRankLe r L₂ :=
  ⟨fun h => h.of_restriction s.symm.isRestriction,
   fun h => h.of_restriction s.isRestriction⟩

/-- Synchronisation preserves border-rank bounds `HasBorderRankLe r`. -/
theorem hasBorderRankLe_iff {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) (r : ℕ) :
    HasBorderRankLe r L₁ ↔ HasBorderRankLe r L₂ :=
  ⟨fun h => h.of_restriction s.symm.isRestriction,
   fun h => h.of_restriction s.isRestriction⟩

/-- Synchronisation preserves `ENat`-valued border rank identically. -/
theorem borderRank_eq {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    borderRank L₁ = borderRank L₂ :=
  le_antisymm (borderRank_mono_of_restriction s.isRestriction)
    (borderRank_mono_of_restriction s.symm.isRestriction)

end TrilinearSync

/-- Basis-independent triangle obstruction for a general (possibly infinite-dimensional)
    trilinear law `L`: `L` restricts to a finite `n × n` slice triple whose separating-test
    commutator is nonzero (`S(M) ≠ 0`). -/
def HasSeparatingWitness {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : TrilinearLaw U V W) : Prop :=
  ∃ (n : ℕ) (M : SliceTriple (Fin n) ℝ),
    Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0 ∧ IsRestriction (sliceTripleLaw M) L

/-- Synchronisation preserves `HasSeparatingWitness` identically. -/
theorem TrilinearSync.hasSeparatingWitness_iff {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) :
    HasSeparatingWitness L₁ ↔ HasSeparatingWitness L₂ := by
  constructor
  · rintro ⟨n, M, hS, hres⟩
    exact ⟨n, M, hS, hres.trans s.isRestriction⟩
  · rintro ⟨n, M, hS, hres⟩
    exact ⟨n, M, hS, hres.trans s.symm.isRestriction⟩

/-- Both `cycleSlots312 fullSymTriadLaw` and `infMatMulLaw` carry separating-test witnesses. -/
theorem fullSymTriadLaw_hasSeparatingWitness :
    HasSeparatingWitness (cycleSlots312 fullSymTriadLaw) := by
  refine ⟨2, nsSlicesR witnessTrunc, witness_separatingTest_ne_zero, ?_⟩
  have h1 : IsRestriction (sliceTripleLaw (nsSlicesR witnessTrunc))
      (cycleSlots312 (truncSymTriadLaw witnessTrunc)) := by
    refine sliceTripleLaw_isRestriction_of_eval _ (nsSlicesR witnessTrunc)
      (wProbe witnessTrunc) (wBasis witnessTrunc) (wBasis witnessTrunc) fun r i j => ?_
    change truncSymTriadLaw witnessTrunc (wBasis witnessTrunc i) (wBasis witnessTrunc j)
      (wProbe witnessTrunc r) = nsSlicesR witnessTrunc r i j
    rw [truncSymTriadLaw_apply]; rfl
  have h2 : IsRestriction (cycleSlots312 (truncSymTriadLaw witnessTrunc))
      (cycleSlots312 fullSymTriadLaw) := by
    rcases truncSymTriadLaw_isRestriction_full witnessTrunc with ⟨f, g, h, hEq⟩
    exact ⟨h, f, g, fun w u v => hEq u v w⟩
  exact h1.trans h2

/-- A separating witness of a restriction also witnesses the larger law. -/
theorem HasSeparatingWitness.of_restriction {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (h : HasSeparatingWitness L₁) (hres : IsRestriction L₁ L₂) :
    HasSeparatingWitness L₂ := by
  rcases h with ⟨n, M, hS, hM⟩
  exact ⟨n, M, hS, hM.trans hres⟩

/-- Matrix multiplication has a separating witness on a single `Fin` index. -/
theorem matMulLaw_hasSeparatingWitness {n : ℕ} (hn : 2 ≤ n) :
    HasSeparatingWitness (matMulLaw n) := by
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let M : SliceTriple (Fin (n * n)) ℝ := fun r => Matrix.reindex e e (matMulWitness n hn r)
  have hS : Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0 := by
    intro h0
    have hre : Whole.separatingTest (M 0) (M 1) (M 2) =
        Matrix.reindex e e (Whole.separatingTest (matMulWitness n hn 0)
          (matMulWitness n hn 1) (matMulWitness n hn 2)) := by
      unfold Whole.separatingTest M
      rw [Matrix.adjugate_reindex, reindex_mul_self, reindex_mul_self,
        reindex_mul_self, reindex_mul_self, reindex_sub_self]
    rw [hre] at h0
    apply matMulWitness_separatingTest_ne_zero hn
    ext p q
    have h := congrFun (congrFun h0 (e p)) (e q)
    simpa [Matrix.reindex_apply] using h
  have hres1 : IsRestriction (sliceTripleLaw M) (sliceTripleLaw (matMulWitness n hn)) := by
    refine sliceTripleLaw_isRestriction_of_eval _ M
      (fun i => Pi.single i 1)
      (fun p => Pi.single (e.symm p) 1)
      (fun q => Pi.single (e.symm q) 1) fun i p q => ?_
    rw [sliceTripleLaw_single]
    rfl
  exact ⟨n * n, M, hS, hres1.trans (matMulWitness_isRestriction hn)⟩

theorem infMatMulLaw_hasSeparatingWitness :
    HasSeparatingWitness infMatMulLaw :=
  (matMulLaw_hasSeparatingWitness (n := 2) (by omega)).of_restriction
    (matMulLaw_isRestriction_infMatMulLaw 2)

/-! ### Part 9B: Equivariance of `Whole.separatingTest` & Slice-Triple Synchronisation -/

/-- Action of a `3 × 3` matrix `A` on the slice leg of a `SliceTriple ι ℝ`. -/
def mixSlices {ι : Type*} (A : Matrix (Fin 3) (Fin 3) ℝ) (W : SliceTriple ι ℝ) :
    SliceTriple ι ℝ :=
  fun i => ∑ j : Fin 3, A i j • W j

lemma mixSlices_one {ι : Type*} (W : SliceTriple ι ℝ) : mixSlices 1 W = W := by
  funext i; ext p q
  unfold mixSlices
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma mixSlices_mul {ι : Type*} (A B : Matrix (Fin 3) (Fin 3) ℝ) (W : SliceTriple ι ℝ) :
    mixSlices (A * B) W = mixSlices A (mixSlices B W) := by
  funext i; ext p q
  unfold mixSlices
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact equivariance of `Whole.separatingTest` under left and right matrix multiplication
    `(M₀, M₁, M₂) ↦ (P * M₀ * Q, P * M₁ * Q, P * M₂ * Q)`. -/
theorem separatingTest_mul_left_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q M₀ M₁ M₂ : Matrix ι ι ℝ) :
    Whole.separatingTest (P * M₀ * Q) (P * M₁ * Q) (P * M₂ * Q) =
      (P.det * Q.det) • (P * Whole.separatingTest M₀ M₁ M₂ * Q) := by
  have hterm : ∀ X Y : Matrix ι ι ℝ,
      (P * X * Q) * adjugate (P * M₀ * Q) * (P * Y * Q) =
        (P.det * Q.det) • (P * (X * adjugate M₀ * Y) * Q) := by
    intro X Y
    rw [adjugate_mul_distrib, adjugate_mul_distrib]
    calc
      (P * X * Q) * (adjugate Q * (adjugate M₀ * adjugate P)) * (P * Y * Q)
        = P * X * (Q * adjugate Q) * adjugate M₀ * (adjugate P * P) * Y * Q := by
            simp only [Matrix.mul_assoc]
      _ = P * X * (Q.det • (1 : Matrix ι ι ℝ)) * adjugate M₀ *
            (P.det • (1 : Matrix ι ι ℝ)) * Y * Q := by
            rw [mul_adjugate, adjugate_mul]
      _ = (P.det * Q.det) • (P * (X * adjugate M₀ * Y) * Q) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, Matrix.mul_assoc]
  unfold Whole.separatingTest
  rw [hterm M₁ M₂, hterm M₂ M₁, ← smul_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- Helper: adding a multiple of `M₀` to `M₁` or `M₂` leaves `Whole.separatingTest M₀ M₁ M₂`
    unchanged (because `M₀ * adjugate M₀ = det(M₀) • I = adjugate M₀ * M₀` is central). -/
lemma separatingTest_add_base_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ M₁ M₂ : Matrix ι ι ℝ) (u : ℝ) :
    Whole.separatingTest M₀ (u • M₀ + M₁) M₂ = Whole.separatingTest M₀ M₁ M₂ := by
  unfold Whole.separatingTest
  have h0 : (u • M₀) * adjugate M₀ * M₂ - M₂ * adjugate M₀ * (u • M₀) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc M₂, mul_adjugate, adjugate_mul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, sub_self]
  calc
    (u • M₀ + M₁) * adjugate M₀ * M₂ - M₂ * adjugate M₀ * (u • M₀ + M₁)
      = ((u • M₀) * adjugate M₀ * M₂ - M₂ * adjugate M₀ * (u • M₀)) +
        (M₁ * adjugate M₀ * M₂ - M₂ * adjugate M₀ * M₁) := by
          simp only [add_mul, mul_add]; abel
    _ = M₁ * adjugate M₀ * M₂ - M₂ * adjugate M₀ * M₁ := by rw [h0, zero_add]

lemma separatingTest_add_base_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ M₁ M₂ : Matrix ι ι ℝ) (v : ℝ) :
    Whole.separatingTest M₀ M₁ (v • M₀ + M₂) = Whole.separatingTest M₀ M₁ M₂ := by
  unfold Whole.separatingTest
  have h0 : M₁ * adjugate M₀ * (v • M₀) - (v • M₀) * adjugate M₀ * M₁ = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc M₁,
      adjugate_mul, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self]
  calc
    M₁ * adjugate M₀ * (v • M₀ + M₂) - (v • M₀ + M₂) * adjugate M₀ * M₁
      = (M₁ * adjugate M₀ * (v • M₀) - (v • M₀) * adjugate M₀ * M₁) +
        (M₁ * adjugate M₀ * M₂ - M₂ * adjugate M₀ * M₁) := by
          simp only [add_mul, mul_add]; abel
    _ = M₁ * adjugate M₀ * M₂ - M₂ * adjugate M₀ * M₁ := by rw [h0, zero_add]

/-- Exact equivariance of `Whole.separatingTest` under any linear combination of `(M₁, M₂)`. -/
lemma separatingTest_linear_comb_12 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ M₁ M₂ : Matrix ι ι ℝ) (a b c d : ℝ) :
    Whole.separatingTest M₀ (a • M₁ + b • M₂) (c • M₁ + d • M₂) =
      (a * d - b * c) • Whole.separatingTest M₀ M₁ M₂ := by
  unfold Whole.separatingTest
  let K := adjugate M₀
  change (a • M₁ + b • M₂) * K * (c • M₁ + d • M₂) -
      (c • M₁ + d • M₂) * K * (a • M₁ + b • M₂) =
    (a * d - b * c) • (M₁ * K * M₂ - M₂ * K * M₁)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Scaling `M₀` by `c₀ : ℝ` scales `adjugate M₀` by `c₀ ^ (Fintype.card ι - 1)` when `Nonempty ι`. -/
lemma adjugate_smul_of_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) (M : Matrix ι ι ℝ) :
    adjugate (c • M) = c ^ (Fintype.card ι - 1) • adjugate M := by
  ext r s
  simp only [Matrix.adjugate_apply, Matrix.smul_apply, smul_eq_mul]
  have hrow : (c • M).updateRow s (Pi.single r 1) =
      (Matrix.diagonal (fun p : ι => if p = s then (1 : ℝ) else c)) *
        M.updateRow s (Pi.single r 1) := by
    ext p q
    rw [Matrix.diagonal_mul]
    by_cases hp : p = s
    · subst hp; simp
    · simp [hp]
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ p : ι, if p = s then (1 : ℝ) else c) = c ^ (Fintype.card ι - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [↓reduceIte, one_mul]
    have hcongr : (∏ p ∈ Finset.univ.erase s, if p = s then (1 : ℝ) else c) =
        ∏ _p ∈ Finset.univ.erase s, c := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hp).1]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  rw [hprod]

/-- A base-slice-preserving synchronisation between two slice triples `W₁, W₂ : SliceTriple ι ℝ`:
    a triple of invertible linear maps `(A, P, Q) ∈ GL(3) × GL(ι) × GL(ι)` carrying `W₁` to `W₂`
    with `A` preserving the base-slice direction (`A 0 1 = 0 ∧ A 0 2 = 0`). This subgroupoid
    preserves `Whole.separatingTest ≠ 0` directly via exact equivariance. -/
structure BaseSliceSync {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₁ W₂ : SliceTriple ι ℝ) where
  /-- Invertible `3 × 3` slice-mixing matrix preserving the base-slice line. -/
  A : Matrix.GeneralLinearGroup (Fin 3) ℝ
  /-- Base-slice line preservation: `(A : Matrix _ _ ℝ) 0 1 = 0`. -/
  hA01 : (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0
  /-- Base-slice line preservation: `(A : Matrix _ _ ℝ) 0 2 = 0`. -/
  hA02 : (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0
  /-- Invertible row-leg matrix `P ∈ GL(ι)`. -/
  P : Matrix.GeneralLinearGroup ι ℝ
  /-- Invertible column-leg matrix `Q ∈ GL(ι)`. -/
  Q : Matrix.GeneralLinearGroup ι ℝ
  /-- Action carrying `W₁` onto `W₂`. -/
  map_slices : ∀ i,
    W₂ i = (P : Matrix ι ι ℝ) * mixSlices (A : Matrix (Fin 3) (Fin 3) ℝ) W₁ i *
      (Q : Matrix ι ι ℝ)

/-- Full unrestricted slice-triple synchronisation: any triple of invertible linear maps
    `(A, P, Q) ∈ GL(3) × GL(ι) × GL(ι)` carrying `W₁` to `W₂` (full tensor isomorphism). -/
structure SliceSync {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₁ W₂ : SliceTriple ι ℝ) where
  /-- Invertible `3 × 3` slice-leg matrix `A ∈ GL(3)`. -/
  A : Matrix.GeneralLinearGroup (Fin 3) ℝ
  /-- Invertible row-leg matrix `P ∈ GL(ι)`. -/
  P : Matrix.GeneralLinearGroup ι ℝ
  /-- Invertible column-leg matrix `Q ∈ GL(ι)`. -/
  Q : Matrix.GeneralLinearGroup ι ℝ
  /-- Action carrying `W₁` onto `W₂`. -/
  map_slices : ∀ i,
    W₂ i = (P : Matrix ι ι ℝ) * mixSlices (A : Matrix (Fin 3) (Fin 3) ℝ) W₁ i *
      (Q : Matrix ι ι ℝ)

namespace SliceSync

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identity slice synchronisation. -/
def refl (W : SliceTriple ι ℝ) : SliceSync W W where
  A := 1
  P := 1
  Q := 1
  map_slices := fun i => by simp [mixSlices_one]

/-- Composition of slice synchronisations (groupoid composition). -/
def trans {W₁ W₂ W₃ : SliceTriple ι ℝ} (s₁ : SliceSync W₁ W₂) (s₂ : SliceSync W₂ W₃) :
    SliceSync W₁ W₃ where
  A := s₂.A * s₁.A
  P := s₂.P * s₁.P
  Q := s₁.Q * s₂.Q
  map_slices := fun i => by
    rw [s₂.map_slices i]
    have hmix : mixSlices s₂.A.val W₂ i =
        s₁.P.val * mixSlices (s₂.A * s₁.A).val W₁ i * s₁.Q.val := by
      rw [Units.val_mul, mixSlices_mul]
      unfold mixSlices
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s₁.map_slices j, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [hmix]
    simp only [Units.val_mul, Matrix.mul_assoc]

/-- Inverse slice synchronisation (groupoid inverse). -/
def symm {W₁ W₂ : SliceTriple ι ℝ} (s : SliceSync W₁ W₂) : SliceSync W₂ W₁ where
  A := s.A⁻¹
  P := s.P⁻¹
  Q := s.Q⁻¹
  map_slices := fun i => by
    have hAinv : s.A⁻¹.val * s.A.val = 1 := Units.inv_mul s.A
    have hPinv : s.P⁻¹.val * s.P.val = 1 := Units.inv_mul s.P
    have hQinv : s.Q.val * s.Q⁻¹.val = 1 := Units.mul_inv s.Q
    have hmix : mixSlices s.A⁻¹.val W₂ i = s.P.val * W₁ i * s.Q.val := by
      calc
        mixSlices s.A⁻¹.val W₂ i
          = ∑ j : Fin 3, s.A⁻¹.val i j • (s.P.val * mixSlices s.A.val W₁ j * s.Q.val) := by
              unfold mixSlices
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [s.map_slices j]
              rfl
        _ = s.P.val * mixSlices (s.A⁻¹.val * s.A.val) W₁ i * s.Q.val := by
              rw [mixSlices_mul]
              unfold mixSlices
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = s.P.val * W₁ i * s.Q.val := by rw [hAinv, mixSlices_one]
    rw [hmix]
    calc
      W₁ i = 1 * W₁ i * 1 := by simp
      _ = (s.P⁻¹.val * s.P.val) * W₁ i * (s.Q.val * s.Q⁻¹.val) := by rw [hPinv, hQinv]
      _ = s.P⁻¹.val * (s.P.val * W₁ i * s.Q.val) * s.Q⁻¹.val := by simp only [Matrix.mul_assoc]

/-- Convert any `SliceSync W₁ W₂` into a `TrilinearSync (sliceTripleLaw W₁) (sliceTripleLaw W₂)`. -/
def toTrilinearSync {W₁ W₂ : SliceTriple ι ℝ} (s : SliceSync W₁ W₂) :
    TrilinearSync (sliceTripleLaw W₁) (sliceTripleLaw W₂) := by
  have hAinv : s.A⁻¹.val * s.A.val = 1 := Units.inv_mul s.A
  have hAmul : s.A.val * s.A⁻¹.val = 1 := Units.mul_inv s.A
  have hPinv : s.P⁻¹.val * s.P.val = 1 := Units.inv_mul s.P
  have hPmul : s.P.val * s.P⁻¹.val = 1 := Units.mul_inv s.P
  have hQinv : s.Q⁻¹.val * s.Q.val = 1 := Units.inv_mul s.Q
  have hQmul : s.Q.val * s.Q⁻¹.val = 1 := Units.mul_inv s.Q
  let e₁ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun a => s.A⁻¹.valᵀ.mulVec a
      invFun := fun a => s.A.valᵀ.mulVec a
      left_inv := fun a => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAinv, Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun a => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAmul, Matrix.transpose_one, Matrix.one_mulVec]
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }
  let e₂ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x => s.P⁻¹.valᵀ.mulVec x
      invFun := fun x => s.P.valᵀ.mulVec x
      left_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPinv, Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPmul, Matrix.transpose_one, Matrix.one_mulVec]
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }
  let e₃ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y => s.Q⁻¹.val.mulVec y
      invFun := fun y => s.Q.val.mulVec y
      left_inv := fun y => by
        dsimp only
        rw [Matrix.mulVec_mulVec, hQmul, Matrix.one_mulVec]
      right_inv := fun y => by
        dsimp only
        rw [Matrix.mulVec_mulVec, hQinv, Matrix.one_mulVec]
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }
  refine ⟨e₁, e₂, e₃, fun a x y => ?_⟩
  change (∑ i : Fin 3, ∑ p : ι, ∑ q : ι,
      (s.A⁻¹.valᵀ.mulVec a) i * (s.P⁻¹.valᵀ.mulVec x) p * (s.Q⁻¹.val.mulVec y) q * W₂ i p q) =
    ∑ i : Fin 3, ∑ p : ι, ∑ q : ι, a i * x p * y q * W₁ i p q
  have hquad : ∀ M : Matrix ι ι ℝ, ∀ u v : ι → ℝ,
      (∑ p : ι, ∑ q : ι, u p * v q * M p q) = dotProduct u (M.mulVec v) := by
    intro M u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hL : ∀ i : Fin 3,
      (∑ p : ι, ∑ q : ι,
        (s.P⁻¹.valᵀ.mulVec x) p * (s.Q⁻¹.val.mulVec y) q * W₂ i p q) =
      ∑ p : ι, ∑ q : ι, x p * y q * mixSlices s.A.val W₁ i p q := by
    intro i
    rw [hquad, hquad, s.map_slices i]
    set M := mixSlices s.A.val W₁ i
    have hmul : s.P⁻¹.val * (s.P.val * M * s.Q.val * s.Q⁻¹.val) = M := by
      calc
        s.P⁻¹.val * (s.P.val * M * s.Q.val * s.Q⁻¹.val)
          = (s.P⁻¹.val * s.P.val) * M * (s.Q.val * s.Q⁻¹.val) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hPinv, hQmul, one_mul, mul_one]
    calc
      dotProduct (s.P⁻¹.valᵀ.mulVec x) ((s.P.val * M * s.Q.val).mulVec (s.Q⁻¹.val.mulVec y))
        = dotProduct (x ᵥ* s.P⁻¹.val) ((s.P.val * M * s.Q.val * s.Q⁻¹.val).mulVec y) := by
          rw [Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct x (s.P⁻¹.val.mulVec ((s.P.val * M * s.Q.val * s.Q⁻¹.val).mulVec y)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct x ((s.P⁻¹.val * (s.P.val * M * s.Q.val * s.Q⁻¹.val)).mulVec y) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct x (M.mulVec y) := by rw [hmul]
  have hpull : ∀ f : Fin 3 → ℝ, ∀ M : Fin 3 → Matrix ι ι ℝ, ∀ u v : ι → ℝ,
      (∑ i : Fin 3, ∑ p : ι, ∑ q : ι, f i * u p * v q * M i p q) =
      ∑ i : Fin 3, f i * (∑ p : ι, ∑ q : ι, u p * v q * M i p q) := by
    intro f M u v
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hpull, hpull]
  simp_rw [hL]
  let c : Fin 3 → ℝ := fun j => ∑ p : ι, ∑ q : ι, x p * y q * W₁ j p q
  have hmix_sum' : ∀ i : Fin 3,
      (∑ p : ι, ∑ q : ι, x p * y q * mixSlices s.A.val W₁ i p q) =
      ∑ j : Fin 3, s.A.val i j * c j := by
    intro i
    unfold mixSlices c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      (∑ p : ι, ∑ q : ι, x p * y q * (∑ j : Fin 3, s.A.val i j * W₁ j p q))
        = ∑ p : ι, ∑ j : Fin 3, ∑ q : ι, s.A.val i j * (x p * y q * W₁ j p q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          trans ∑ q : ι, ∑ j : Fin 3, s.A.val i j * (x p * y q * W₁ j p q)
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ p : ι, ∑ q : ι, s.A.val i j * (x p * y q * W₁ j p q) :=
          Finset.sum_comm
      _ = ∑ j : Fin 3, s.A.val i j * (∑ p : ι, ∑ q : ι, x p * y q * W₁ j p q) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
  simp_rw [hmix_sum']
  change dotProduct (s.A⁻¹.valᵀ.mulVec a) (s.A.val.mulVec c) = dotProduct a c
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAinv,
    Matrix.one_mulVec]

/-- Slice synchronisation preserves border rank identically. -/
theorem borderRank_eq {W₁ W₂ : SliceTriple ι ℝ} (s : SliceSync W₁ W₂) :
    borderRank (sliceTripleLaw W₁) = borderRank (sliceTripleLaw W₂) :=
  s.toTrilinearSync.borderRank_eq

/-- Basis-independent separating-test obstruction for a slice triple `W`: some invertible
    slice-basis change `B ∈ GL(3)` yields `Whole.separatingTest ≠ 0`. -/
def HasSliceObstruction (W : SliceTriple ι ℝ) : Prop :=
  ∃ B : Matrix.GeneralLinearGroup (Fin 3) ℝ,
    Whole.separatingTest (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) W 0)
      (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) W 1)
      (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) W 2) ≠ 0

/-- Full `GL(3) × GL(ι) × GL(ι)` slice synchronisation preserves `HasSliceObstruction`. -/
theorem hasSliceObstruction_iff {W₁ W₂ : SliceTriple ι ℝ} (s : SliceSync W₁ W₂) :
    HasSliceObstruction W₁ ↔ HasSliceObstruction W₂ := by
  have himp : ∀ {X Y : SliceTriple ι ℝ}, SliceSync X Y →
      HasSliceObstruction X → HasSliceObstruction Y := by
    intro X Y t ⟨B, hB⟩
    refine ⟨B * t.A⁻¹, ?_⟩
    have hmix : ∀ i, mixSlices ((B * t.A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) Y i =
        (t.P : Matrix ι ι ℝ) * mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X i *
          (t.Q : Matrix ι ι ℝ) := by
      intro i
      unfold mixSlices
      calc
        ∑ j : Fin 3, ((B * t.A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j • Y j
          = ∑ j : Fin 3, ((B * t.A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j •
              ((t.P : Matrix ι ι ℝ) * mixSlices (t.A : Matrix (Fin 3) (Fin 3) ℝ) X j * (t.Q : Matrix ι ι ℝ)) := by
            exact Finset.sum_congr rfl fun j _ => by rw [t.map_slices j]
        _ = (t.P : Matrix ι ι ℝ) *
              mixSlices (((B * t.A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
                (t.A : Matrix (Fin 3) (Fin 3) ℝ)) X i * (t.Q : Matrix ι ι ℝ) := by
            rw [mixSlices_mul]; unfold mixSlices
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (t.P : Matrix ι ι ℝ) * mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X i * (t.Q : Matrix ι ι ℝ) := by
            have hcancel : ((B * t.A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
                (t.A : Matrix (Fin 3) (Fin 3) ℝ) = (B : Matrix (Fin 3) (Fin 3) ℝ) := by
              have h : (B * t.A⁻¹) * t.A = B := by group
              exact_mod_cast h
            rw [hcancel]
    rw [hmix 0, hmix 1, hmix 2, separatingTest_mul_left_right]
    intro h0
    apply hB
    have hPdet : (t.P : Matrix ι ι ℝ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp t.P.isUnit |>.ne_zero
    have hQdet : (t.Q : Matrix ι ι ℝ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp t.Q.isUnit |>.ne_zero
    have hmat0 : (t.P : Matrix ι ι ℝ) * Whole.separatingTest
        (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 0)
        (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 1)
        (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 2) * (t.Q : Matrix ι ι ℝ) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (mul_ne_zero hPdet hQdet)
    have hPinv : t.P⁻¹.val * t.P.val = 1 := Units.inv_mul t.P
    have hQinv : t.Q.val * t.Q⁻¹.val = 1 := Units.mul_inv t.Q
    set S := Whole.separatingTest
      (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 0)
      (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 1)
      (mixSlices (B : Matrix (Fin 3) (Fin 3) ℝ) X 2)
    calc
      S = 1 * S * 1 := by simp
      _ = (t.P⁻¹.val * t.P.val) * S * (t.Q.val * t.Q⁻¹.val) := by rw [hPinv, hQinv]
      _ = t.P⁻¹.val * (t.P.val * S * t.Q.val) * t.Q⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmat0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨himp s, himp s.symm⟩

end SliceSync

namespace BaseSliceSync

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forget base-slice preservation to view `BaseSliceSync` as a `SliceSync`. -/
def toSliceSync {W₁ W₂ : SliceTriple ι ℝ} (s : BaseSliceSync W₁ W₂) : SliceSync W₁ W₂ where
  A := s.A
  P := s.P
  Q := s.Q
  map_slices := s.map_slices

/-- Identity `BaseSliceSync`. -/
def refl (W : SliceTriple ι ℝ) : BaseSliceSync W W where
  A := 1
  hA01 := by simp
  hA02 := by simp
  P := 1
  Q := 1
  map_slices := fun i => by simp [mixSlices_one]

/-- Composition of `BaseSliceSync` (subgroupoid composition). -/
def trans {W₁ W₂ W₃ : SliceTriple ι ℝ} (s₁ : BaseSliceSync W₁ W₂) (s₂ : BaseSliceSync W₂ W₃) :
    BaseSliceSync W₁ W₃ where
  A := s₂.A * s₁.A
  hA01 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, s₂.hA01, s₂.hA02, s₁.hA01]
    ring
  hA02 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, s₂.hA01, s₂.hA02, s₁.hA02]
    ring
  P := s₂.P * s₁.P
  Q := s₁.Q * s₂.Q
  map_slices := (s₁.toSliceSync.trans s₂.toSliceSync).map_slices

/-- Inverse of `BaseSliceSync` (subgroupoid inverse). -/
def symm {W₁ W₂ : SliceTriple ι ℝ} (s : BaseSliceSync W₁ W₂) : BaseSliceSync W₂ W₁ where
  A := s.A⁻¹
  hA01 := by
    have hmul' : s.A.val * s.A⁻¹.val = 1 := Units.mul_inv s.A
    have hdet : s.A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp s.A.isUnit).ne_zero
    have hA00_ne : s.A.val 0 0 ≠ 0 := by
      intro h0
      apply hdet
      rw [Matrix.det_fin_three, h0, s.hA01, s.hA02]; ring
    have h01 := congrFun (congrFun hmul' 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, s.hA01, s.hA02, zero_mul, add_zero,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
    exact (mul_eq_zero.mp h01).resolve_left hA00_ne
  hA02 := by
    have hmul' : s.A.val * s.A⁻¹.val = 1 := Units.mul_inv s.A
    have hdet : s.A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp s.A.isUnit).ne_zero
    have hA00_ne : s.A.val 0 0 ≠ 0 := by
      intro h0
      apply hdet
      rw [Matrix.det_fin_three, h0, s.hA01, s.hA02]; ring
    have h02 := congrFun (congrFun hmul' 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, s.hA01, s.hA02, zero_mul, add_zero,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at h02
    exact (mul_eq_zero.mp h02).resolve_left hA00_ne
  P := s.P⁻¹
  Q := s.Q⁻¹
  map_slices := s.toSliceSync.symm.map_slices

/-- (J7, exact equivariance of `Whole.separatingTest` under `BaseSliceSync`)
    For any `Nonempty ι` and `s : BaseSliceSync W₁ W₂`:
    `S(W₂) = (A₀₀^(|ι|-1) * (A₁₁ A₂₂ - A₁₂ A₂₁) * det P * det Q) • (P * S(W₁) * Q)`. -/
theorem separatingTest_eq [Nonempty ι] {W₁ W₂ : SliceTriple ι ℝ} (s : BaseSliceSync W₁ W₂) :
    let A := s.A.val
    let P := s.P.val
    let Q := s.Q.val
    Whole.separatingTest (W₂ 0) (W₂ 1) (W₂ 2) =
      (A 0 0 ^ (Fintype.card ι - 1) * (A 1 1 * A 2 2 - A 1 2 * A 2 1) * P.det * Q.det) •
        (P * Whole.separatingTest (W₁ 0) (W₁ 1) (W₁ 2) * Q) := by
  dsimp only
  rw [s.map_slices 0, s.map_slices 1, s.map_slices 2, separatingTest_mul_left_right]
  have hm0 : mixSlices s.A.val W₁ 0 = s.A.val 0 0 • W₁ 0 := by
    unfold mixSlices; rw [Fin.sum_univ_three, s.hA01, s.hA02]; simp
  have hm1 : mixSlices s.A.val W₁ 1 = s.A.val 1 0 • W₁ 0 + (s.A.val 1 1 • W₁ 1 + s.A.val 1 2 • W₁ 2) := by
    unfold mixSlices; rw [Fin.sum_univ_three]; abel
  have hm2 : mixSlices s.A.val W₁ 2 = s.A.val 2 0 • W₁ 0 + (s.A.val 2 1 • W₁ 1 + s.A.val 2 2 • W₁ 2) := by
    unfold mixSlices; rw [Fin.sum_univ_three]; abel
  rw [hm0, hm1, hm2]
  have hscale : ∀ X Y : Matrix ι ι ℝ,
      Whole.separatingTest (s.A.val 0 0 • W₁ 0) X Y =
        s.A.val 0 0 ^ (Fintype.card ι - 1) • Whole.separatingTest (W₁ 0) X Y := by
    intro X Y
    unfold Whole.separatingTest
    rw [adjugate_smul_of_nonempty, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_sub]
  rw [hscale, separatingTest_add_base_left, separatingTest_add_base_right,
    separatingTest_linear_comb_12]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

/-- (J7, exact `S(W₁) ≠ 0 ↔ S(W₂) ≠ 0` preservation under `BaseSliceSync`). -/
theorem separatingTest_ne_zero_iff {W₁ W₂ : SliceTriple ι ℝ} (s : BaseSliceSync W₁ W₂) :
    Whole.separatingTest (W₁ 0) (W₁ 1) (W₁ 2) ≠ 0 ↔
      Whole.separatingTest (W₂ 0) (W₂ 1) (W₂ 2) ≠ 0 := by
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    have hEq := s.separatingTest_eq
    dsimp only at hEq
    have hAdet : s.A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp s.A.isUnit).ne_zero
    have hAdet_eq : s.A.val.det = s.A.val 0 0 * (s.A.val 1 1 * s.A.val 2 2 - s.A.val 1 2 * s.A.val 2 1) := by
      rw [Matrix.det_fin_three, s.hA01, s.hA02]; ring
    have hA00 : s.A.val 0 0 ≠ 0 := fun h => hAdet (by rw [hAdet_eq, h, zero_mul])
    have hAsub : s.A.val 1 1 * s.A.val 2 2 - s.A.val 1 2 * s.A.val 2 1 ≠ 0 :=
      fun h => hAdet (by rw [hAdet_eq, h, mul_zero])
    have hPdet : s.P.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp s.P.isUnit).ne_zero
    have hQdet : s.Q.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp s.Q.isUnit).ne_zero
    have hscalar : s.A.val 0 0 ^ (Fintype.card ι - 1) *
        (s.A.val 1 1 * s.A.val 2 2 - s.A.val 1 2 * s.A.val 2 1) * s.P.val.det * s.Q.val.det ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA00) hAsub) hPdet) hQdet
    have hPinv : s.P⁻¹.val * s.P.val = 1 := Units.inv_mul s.P
    have hQinv : s.Q.val * s.Q⁻¹.val = 1 := Units.mul_inv s.Q
    rw [hEq, not_iff_not, smul_eq_zero, or_iff_right hscalar]
    constructor
    · intro h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · intro h0
      set S := Whole.separatingTest (W₁ 0) (W₁ 1) (W₁ 2)
      calc
        S = 1 * S * 1 := by simp
        _ = (s.P⁻¹.val * s.P.val) * S * (s.Q.val * s.Q⁻¹.val) := by rw [hPinv, hQinv]
        _ = s.P⁻¹.val * (s.P.val * S * s.Q.val) * s.Q⁻¹.val := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h1 : Whole.separatingTest (W₁ 0) (W₁ 1) (W₁ 2) = 0 := Subsingleton.elim _ _
    have h2 : Whole.separatingTest (W₂ 0) (W₂ 1) (W₂ 2) = 0 := Subsingleton.elim _ _
    rw [h1, h2]

theorem borderRank_eq {W₁ W₂ : SliceTriple ι ℝ} (s : BaseSliceSync W₁ W₂) :
    borderRank (sliceTripleLaw W₁) = borderRank (sliceTripleLaw W₂) :=
  s.toSliceSync.borderRank_eq

end BaseSliceSync

/-! ### Part 9C: Empty and Separated-Product Records -/

/-- The empty record has zero heat under the registrar model. -/
theorem empty_record_heat_eq_zero {Cell : Type*} (reg : Registrar Cell) :
    reg.recordHeat (∅ : Finset Cell) = 0 :=
  reg.recordHeat_empty

/-- Contrast: writing a separated-product record of any finite slice triple with `S(W) ≠ 0`
    dissipates at least `(|ι| + 1) * kT * log 2 > 0` of heat. -/
theorem separated_record_heat_ge_of_separatingTest_ne_zero {ι Cell : Type*}
    [Fintype ι] [DecidableEq ι] (reg : Registrar Cell)
    {W : SliceTriple ι ℝ} (hS : Whole.separatingTest (W 0) (W 1) (W 2) ≠ 0)
    {R : Finset Cell} (hR : HasBorderRankLe R.card (sliceTripleLaw W)) :
    ((Fintype.card ι + 1 : ℕ) : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R := by
  have hcard : Fintype.card ι + 1 ≤ R.card :=
    (borderRank_ge_card_succ_of_separatingTest_ne_zero hS (IsRestriction.refl _)).1 R.card hR
  exact reg.recordHeat_ge_of_le_card R (Nat.cast_le.mpr hcard)

/-- Synchronised trilinear laws retain their common infinite border rank and their
separating witnesses. Neither admits a finite separated-product description. -/
theorem TrilinearSync.infinite_borderRank_and_witness
    {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : TrilinearLaw U₁ V₁ W₁} {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync L₁ L₂) (hinf : borderRank L₁ = ⊤) (hS : HasSeparatingWitness L₁) :
    (borderRank L₁ = borderRank L₂ ∧ borderRank L₂ = ⊤) ∧
    (HasSeparatingWitness L₁ ∧ HasSeparatingWitness L₂) ∧
    ((∀ r : ℕ, ¬ HasBorderRankLe r L₁) ∧ (∀ r : ℕ, ¬ HasBorderRankLe r L₂)) := by
  have hbr : borderRank L₁ = borderRank L₂ := s.borderRank_eq
  have hinf₂ : borderRank L₂ = ⊤ := hbr.symm.trans hinf
  exact ⟨⟨hbr, hinf₂⟩, ⟨hS, s.hasSeparatingWitness_iff.mp hS⟩,
    ⟨borderRank_eq_top_iff.mp hinf, borderRank_eq_top_iff.mp hinf₂⟩⟩

/-- A law synchronised with the permuted continuum Fourier triad law has infinite
border rank, retains a separating witness, and admits no finite separated-product record. -/
theorem continuum_fluid_sync_invariants
    {U₂ V₂ W₂ : Type*}
    [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₂ : TrilinearLaw U₂ V₂ W₂}
    (s : TrilinearSync (cycleSlots312 fullSymTriadLaw) L₂) :
    borderRank L₂ = ⊤ ∧ HasSeparatingWitness L₂ ∧ (∀ r : ℕ, ¬ HasBorderRankLe r L₂) := by
  have hinf : borderRank (cycleSlots312 fullSymTriadLaw) = ⊤ := by
    rw [borderRank_eq_top_iff]
    intro r hr
    exact fullSymTriadLaw_no_finite_borderRank r hr.cycleSlots312.cycleSlots312
  have h := s.infinite_borderRank_and_witness hinf fullSymTriadLaw_hasSeparatingWitness
  exact ⟨h.1.2, h.2.1.2, h.2.2.2⟩

end Unification.InfiniteWhole

#print axioms Unification.InfiniteWhole.IsRestriction.refl
#print axioms Unification.InfiniteWhole.IsRestriction.trans
#print axioms Unification.InfiniteWhole.HasRankLe.mono
#print axioms Unification.InfiniteWhole.HasRankLe.of_restriction
#print axioms Unification.InfiniteWhole.HasBorderRankLe.of_rankLe
#print axioms Unification.InfiniteWhole.HasBorderRankLe.mono
#print axioms Unification.InfiniteWhole.HasBorderRankLe.of_restriction
#print axioms Unification.InfiniteWhole.borderRank_le_of_hasBorderRankLe
#print axioms Unification.InfiniteWhole.hasBorderRankLe_of_borderRank_le
#print axioms Unification.InfiniteWhole.borderRank_le_iff
#print axioms Unification.InfiniteWhole.borderRank_mono_of_restriction
#print axioms Unification.InfiniteWhole.borderRank_eq_top_iff
#print axioms Unification.InfiniteWhole.HasRankLe.cycleSlots312
#print axioms Unification.InfiniteWhole.HasBorderRankLe.cycleSlots312
#print axioms Unification.InfiniteWhole.borderRank_cycleSlots312_le
#print axioms Unification.InfiniteWhole.HasRankLe.symFirstTwo
#print axioms Unification.InfiniteWhole.HasBorderRankLe.symFirstTwo
#print axioms Unification.InfiniteWhole.hasRankLe_imp_simultaneous_diagonal
#print axioms Unification.InfiniteWhole.separatingTest_eq_zero_of_hasBorderRankLe
#print axioms Unification.InfiniteWhole.borderRank_ge_card_succ_of_separatingTest_ne_zero
#print axioms Unification.InfiniteWhole.sliceTripleLaw_isRestriction_of_eval
#print axioms Unification.InfiniteWhole.fullTriForm_embedFullMode
#print axioms Unification.InfiniteWhole.truncTriadLaw_isRestriction_full
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_isRestriction_full
#print axioms Unification.InfiniteWhole.truncTriadLaw_isRestriction
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_isRestriction
#print axioms Unification.InfiniteWhole.truncTriadLaw_borderRank_mono
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_borderRank_mono
#print axioms Unification.InfiniteWhole.truncTriadLaw_borderRank_le_full
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_borderRank_le_full
#print axioms Unification.InfiniteWhole.scale_triad_decouple
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_block_eval
#print axioms Unification.InfiniteWhole.blockSlices_isRestriction
#print axioms Unification.InfiniteWhole.blockSlices_separatingTest_ne_zero
#print axioms Unification.InfiniteWhole.blockTrunc_sym_borderRank_ge
#print axioms Unification.InfiniteWhole.blockTrunc_raw_borderRank_ge
#print axioms Unification.InfiniteWhole.truncations_borderRank_unbounded
#print axioms Unification.InfiniteWhole.fullSymTriadLaw_no_finite_borderRank
#print axioms Unification.InfiniteWhole.fullSymTriadLaw_no_finite_rank
#print axioms Unification.InfiniteWhole.fullSymTriadLaw_borderRank_eq_top
#print axioms Unification.InfiniteWhole.fullTriadLaw_no_finite_borderRank
#print axioms Unification.InfiniteWhole.fullTriadLaw_no_finite_rank
#print axioms Unification.InfiniteWhole.fullTriadLaw_borderRank_eq_top
#print axioms Unification.InfiniteWhole.continuum_finite_record_is_cut
#print axioms Unification.InfiniteWhole.matMulWitness_separatingTest_ne_zero
#print axioms Unification.InfiniteWhole.matMulWitness_isRestriction
#print axioms Unification.InfiniteWhole.matMulLaw_borderRank_ge
#print axioms Unification.InfiniteWhole.matMulLaw_isRestriction_matCommLaw
#print axioms Unification.InfiniteWhole.matMulLaw_isRestriction_zeitlinLaw
#print axioms Unification.InfiniteWhole.matCommLaw_borderRank_ge
#print axioms Unification.InfiniteWhole.zeitlinLaw_borderRank_ge
#print axioms Unification.InfiniteWhole.matMulLaw_isRestriction_infMatMulLaw
#print axioms Unification.InfiniteWhole.infMatMulLaw_no_finite_borderRank
#print axioms Unification.InfiniteWhole.infMatMulLaw_no_finite_rank
#print axioms Unification.InfiniteWhole.infMatMulLaw_borderRank_eq_top
#print axioms Unification.InfiniteWhole.continuum_registration_heat_unbounded
#print axioms Unification.InfiniteWhole.continuum_raw_registration_heat_unbounded
#print axioms Unification.InfiniteWhole.infMat_registration_heat_unbounded
#print axioms Unification.InfiniteWhole.no_finite_separated_record
#print axioms Unification.InfiniteWhole.measurement_time_ge_of_rate_bound
#print axioms Unification.InfiniteWhole.continuum_measurement_time_unbounded
#print axioms Unification.InfiniteWhole.continuum_codeLayer_recordsWritten_time_unbounded
#print axioms Unification.InfiniteWhole.infMat_measurement_time_unbounded
#print axioms Unification.InfiniteWhole.continuum_registration_heat_and_time_unbounded
#print axioms Unification.InfiniteWhole.TrilinearSync.trans_assoc
#print axioms Unification.InfiniteWhole.TrilinearSync.refl_trans
#print axioms Unification.InfiniteWhole.TrilinearSync.trans_refl
#print axioms Unification.InfiniteWhole.TrilinearSync.trans_symm
#print axioms Unification.InfiniteWhole.TrilinearSync.symm_trans
#print axioms Unification.InfiniteWhole.TrilinearSync.isRestriction
#print axioms Unification.InfiniteWhole.TrilinearSync.hasRankLe_iff
#print axioms Unification.InfiniteWhole.TrilinearSync.hasBorderRankLe_iff
#print axioms Unification.InfiniteWhole.TrilinearSync.borderRank_eq
#print axioms Unification.InfiniteWhole.TrilinearSync.hasSeparatingWitness_iff
#print axioms Unification.InfiniteWhole.fullSymTriadLaw_hasSeparatingWitness
#print axioms Unification.InfiniteWhole.infMatMulLaw_hasSeparatingWitness
#print axioms Unification.InfiniteWhole.separatingTest_mul_left_right
#print axioms Unification.InfiniteWhole.SliceSync.borderRank_eq
#print axioms Unification.InfiniteWhole.SliceSync.hasSliceObstruction_iff
#print axioms Unification.InfiniteWhole.BaseSliceSync.separatingTest_eq
#print axioms Unification.InfiniteWhole.BaseSliceSync.separatingTest_ne_zero_iff
#print axioms Unification.InfiniteWhole.BaseSliceSync.borderRank_eq
#print axioms Unification.InfiniteWhole.empty_record_heat_eq_zero
#print axioms Unification.InfiniteWhole.separated_record_heat_ge_of_separatingTest_ne_zero
#print axioms Unification.InfiniteWhole.TrilinearSync.infinite_borderRank_and_witness
#print axioms Unification.InfiniteWhole.continuum_fluid_sync_invariants
#print axioms Unification.InfiniteWhole.sum_fin_pad
#print axioms Unification.InfiniteWhole.pullbackLaw_apply
#print axioms Unification.InfiniteWhole.cycleSlots312_apply
#print axioms Unification.InfiniteWhole.sliceTripleLaw_single
#print axioms Unification.InfiniteWhole.advectRaw_add_left
#print axioms Unification.InfiniteWhole.advectRaw_rsmul_left
#print axioms Unification.InfiniteWhole.advectRaw_add_right
#print axioms Unification.InfiniteWhole.advectRaw_rsmul_right
#print axioms Unification.InfiniteWhole.triForm_add_left
#print axioms Unification.InfiniteWhole.triForm_rsmul_left
#print axioms Unification.InfiniteWhole.triForm_add_mid
#print axioms Unification.InfiniteWhole.triForm_rsmul_mid
#print axioms Unification.InfiniteWhole.triForm_add_right
#print axioms Unification.InfiniteWhole.triForm_rsmul_right
#print axioms Unification.InfiniteWhole.truncSymTriadLaw_apply
#print axioms Unification.InfiniteWhole.extendModeField_incomp
#print axioms Unification.InfiniteWhole.extendModeField_real
#print axioms Unification.InfiniteWhole.triForm_eq_double_sum
#print axioms Unification.InfiniteWhole.fullTriForm_eq_sum_of_subset
#print axioms Unification.InfiniteWhole.fullTriForm_add_left
#print axioms Unification.InfiniteWhole.fullTriForm_rsmul_left
#print axioms Unification.InfiniteWhole.fullTriForm_add_mid
#print axioms Unification.InfiniteWhole.fullTriForm_rsmul_mid
#print axioms Unification.InfiniteWhole.fullTriForm_add_right
#print axioms Unification.InfiniteWhole.fullTriForm_rsmul_right
#print axioms Unification.InfiniteWhole.embedFullMode_apply
#print axioms Unification.InfiniteWhole.embedFullMode_support_subset
#print axioms Unification.InfiniteWhole.embedFullMode_incomp
#print axioms Unification.InfiniteWhole.embedFullMode_real
#print axioms Unification.InfiniteWhole.scaleWave_neg
#print axioms Unification.InfiniteWhole.scaleWave_add
#print axioms Unification.InfiniteWhole.kDot_scaleWave
#print axioms Unification.InfiniteWhole.witnessK_coord_abs_le_one
#print axioms Unification.InfiniteWhole.witnessK_exists_coord_abs_eq_one
#print axioms Unification.InfiniteWhole.scale_triad_no_strict_max
#print axioms Unification.InfiniteWhole.scaledField_apply_scaleWave
#print axioms Unification.InfiniteWhole.scaledField_apply_of_not_mem
#print axioms Unification.InfiniteWhole.scaledField_support_subset
#print axioms Unification.InfiniteWhole.scaledField_incomp
#print axioms Unification.InfiniteWhole.scaledField_real
#print axioms Unification.InfiniteWhole.embedFullMode_restrictToBlock
#print axioms Unification.InfiniteWhole.blockBasis_support_subset
#print axioms Unification.InfiniteWhole.blockProbeFull_support_subset
#print axioms Unification.InfiniteWhole.blockProbeFull_incomp
#print axioms Unification.InfiniteWhole.blockProbeFull_real
#print axioms Unification.InfiniteWhole.fullTriForm_scaled_blocks
#print axioms Unification.InfiniteWhole.reindex_mul_self
#print axioms Unification.InfiniteWhole.reindex_sub_self
#print axioms Unification.InfiniteWhole.trace_reindex_self
#print axioms Unification.InfiniteWhole.trace_fromBlocks_zero
#print axioms Unification.InfiniteWhole.rsmul_matC
#print axioms Unification.InfiniteWhole.physicalW_skew
#print axioms Unification.InfiniteWhole.infMatMulFun_eq_sum_of_subset
#print axioms Unification.InfiniteWhole.exists_scale_heat_gt
#print axioms Unification.InfiniteWhole.mixSlices_one
#print axioms Unification.InfiniteWhole.mixSlices_mul
#print axioms Unification.InfiniteWhole.separatingTest_add_base_left
#print axioms Unification.InfiniteWhole.separatingTest_add_base_right
#print axioms Unification.InfiniteWhole.separatingTest_linear_comb_12
#print axioms Unification.InfiniteWhole.adjugate_smul_of_nonempty
#print axioms Unification.InfiniteWhole.HasSeparatingWitness.of_restriction
#print axioms Unification.InfiniteWhole.matMulLaw_hasSeparatingWitness

#print axioms Unification.InfiniteWhole.sliceTriple_eq
