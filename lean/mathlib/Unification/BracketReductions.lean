import Unification.OmegaMoves
import Unification.CenteredKernel
import Unification.ZeitlinIntegrators

/-!
# Bracket Reductions: 2D Zeitlin MHD and Quasi-Geostrophic (QG) Zeitlin

This module closes the MHD / quasi-geostrophic row of the bracket classification by proving
linear vector-field restrictions, composition with matrix-multiplication restrictions, and
screened Helmholtz `SideLift` and `InverseModScalars` transfers:

1. **Composable linear restrictions of vector fields** (`FieldRestriction`, `RestrictsToMatMul`,
   `FieldRestriction.trans`, `FieldRestriction.restrictsToMatMul`):
   A linear restriction `FieldRestriction K G F` (`D (G (E x)) = F x`) composes transitively,
   pulls back `Whole.ProductForm` without increasing multiplication count, and transfers both
   single-evaluation and polarized `m × m` matrix-multiplication restrictions
   (`RestrictsToMatMul`) from `F` to `G`.

2. **Zeitlin 2D MHD** (`mhdField`, `mhd_zero_magnetic_slice`, `mhd_restricts_euler`,
   `mhd_restricts_matmul`, `mhd_induction_restricts_matmul`, `mhd_cost_bounds`, `mhd_exponent`):
   On `Square N K × Square N K` with state `(W, Θ)`, streamfunction `Ψ = inv W`, and current
   `J = Δ Θ`, the 2D Zeitlin MHD vector field `W' = [Ψ, W] + [Θ, J]`, `Θ' = [Ψ, Θ]` leaves
   the unmagnetized slice `Θ = 0` invariant and reduces identically to `Whole.zeitlinField`.
   Hence `mhdField` restricts linearly to Euler–Zeitlin (`mhd_restricts_euler`), inherits its
   matrix-multiplication restriction by composition (`mhd_restricts_matmul`), satisfies the
   normal-form cost sandwich `R(MM m) ≤ 2 L(mhdField) ≤ 12 R(MM N)` (`mhd_cost_bounds`) with
   asymptotic exponent `ω` (`mhd_exponent`), and independently embeds rectangular `p × N × q`
   matrix multiplication on the induction leg `Θ' = [Ψ, Θ]` from `InverseModScalars` alone
   (`mhd_induction_restricts_matmul`).

3. **Quasi-geostrophic (QG) Zeitlin** (`helmholtz`, `qgField`, `qgField_zero`,
   `qgStreamField_eq_euler`, `qg_restricts_euler`, `qg_sideLift`, `qg_restricts_matmul`,
   `qg_hardness`, `helmholtz_exists_inverseModScalars_iff`, `centered_qg_restricts_euler`,
   `centered_qg_hardness`):
   With `Q = (Δ - μ • id) Ψ` (`μ = λ⁻²`) and `Q' = [Ψ, Q]`:
   - At `μ = 0` (`λ⁻² = 0`), `qgField` is definitionally `Whole.zeitlinField` (`qgField_zero`);
   - In streamfunction coordinates, `[Ψ, (Δ - μ) Ψ] = [Ψ, Δ Ψ]` identically for all `μ`
     (`qgStreamField_eq_euler`);
   - For general `μ`, `qgField` restricts linearly to `Whole.zeitlinField` whenever `inv`
     right-inverts `Δ` modulo scalars (`RightInverseModScalars`) and `inv_μ` left-inverts
     `Δ - μ • id` modulo scalars (`qg_restricts_euler`), and every Euler `SideLift` transfers
     verbatim to `Δ - μ • id` (`qg_sideLift`), yielding `qg_restricts_matmul` and `qg_hardness`;
   - Over a field (`N ≥ 1`), `Δ - μ • id` admits `InverseModScalars` iff
     `ker (Δ - μ • id) ≤ K ∙ 1` (`helmholtz_exists_inverseModScalars_iff`), which holds
     unconditionally for all `μ : ℂ` with `μ.re ≤ 0` (all physical Rossby screening parameters
     `λ⁻² ≥ 0`) on Zeitlin's centered torus Laplacian (`centered_qg_exists_inverseModScalars`,
     `centered_qg_restricts_euler`, `centered_qg_hardness`).
-/

namespace Unification.BracketReductions

open Matrix Whole Finset Filter Topology
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 1: Linear Field Restrictions, Composition, and Exponent `ω` Transfer -/

section Restrictions

/-- Exact `K`-linear restriction of a vector field `G : V₂ → W₂` to `F : V₁ → W₁`:
there exist linear maps `E : V₁ →ₗ[K] V₂` and `D : W₂ →ₗ[K] W₁` such that
`D (G (E x)) = F x` for every `x`. -/
def FieldRestriction (K : Type*) [CommRing K]
    {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]
    (G : V₂ → W₂) (F : V₁ → W₁) : Prop :=
  ∃ (E : V₁ →ₗ[K] V₂) (D : W₂ →ₗ[K] W₁), ∀ x, D (G (E x)) = F x

/-- A vector field `Q : V → W` restricts to `m × m` matrix multiplication both by a single
evaluation `D (Q (E X + F Y)) = X * Y` and by polarization
`D (Q (E X + F Y) - Q (E X) - Q (F Y)) = X * Y`. -/
def RestrictsToMatMul (K : Type*) [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (Q : V → W) (m : ℕ) : Prop :=
  ∃ (E F : Square m K →ₗ[K] V) (D : W →ₗ[K] Square m K),
    (∀ X Y, D (Q (E X + F Y)) = X * Y) ∧
    (∀ X Y, D (Q (E X + F Y) - Q (E X) - Q (F Y)) = X * Y)

/-- Identity restriction of any vector field to itself. -/
theorem FieldRestriction.refl {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : V → W) : FieldRestriction K F F :=
  ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩

/-- Linear restrictions of vector fields compose transitively. -/
theorem FieldRestriction.trans {K : Type*} [CommRing K]
    {V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup W₃] [Module K W₃]
    {H : V₃ → W₃} {G : V₂ → W₂} {F : V₁ → W₁}
    (hHG : FieldRestriction K H G) (hGF : FieldRestriction K G F) :
    FieldRestriction K H F := by
  obtain ⟨E₁, D₁, h₁⟩ := hHG
  obtain ⟨E₂, D₂, h₂⟩ := hGF
  refine ⟨E₁.comp E₂, D₂.comp D₁, fun x => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [h₁ (E₂ x), h₂ x]

/-- Composing a linear field restriction `FieldRestriction K G Q` with a matrix-multiplication
restriction `RestrictsToMatMul K Q m` yields `RestrictsToMatMul K G m`. -/
theorem FieldRestriction.restrictsToMatMul {K : Type*} [CommRing K]
    {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]
    {G : V₂ → W₂} {Q : V₁ → W₁} {m : ℕ}
    (hGQ : FieldRestriction K G Q) (hQm : RestrictsToMatMul K Q m) :
    RestrictsToMatMul K G m := by
  obtain ⟨E₀, D₀, h₀⟩ := hGQ
  obtain ⟨E, F, D, hone, hpol⟩ := hQm
  refine ⟨E₀.comp E, E₀.comp F, D.comp D₀, fun X Y => ?_, fun X Y => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [← map_add E₀, h₀, hone]
  · simp only [LinearMap.comp_apply]
    rw [← map_add E₀, map_sub D₀, map_sub D₀, h₀, h₀, h₀, hpol]

/-- Any `Whole.ProductForm` pulls back along `FieldRestriction` with unchanged channel set. -/
theorem FieldRestriction.productForm {K : Type*} [CommRing K]
    {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]
    {G : V₂ → W₂} {F : V₁ → W₁} {ι : Type*} [Fintype ι]
    (hGF : FieldRestriction K G F) (hpf : Whole.ProductForm K G ι) :
    Whole.ProductForm K F ι := by
  obtain ⟨E, D, hED⟩ := hGF
  obtain ⟨p, q, w, hform⟩ := hpf
  refine ⟨fun i => (p i).comp E, fun i => (q i).comp E, fun i => D (w i), fun x => ?_⟩
  rw [← hED x, hform (E x), map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [map_smul]

/-- Sum of two quadratic maps in `Whole.ProductForm` has a `ProductForm` on `ι₁ ⊕ ι₂`. -/
theorem productForm_add {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ Q₂ : V → W} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : Whole.ProductForm K Q₁ ι₁) (h₂ : Whole.ProductForm K Q₂ ι₂) :
    Whole.ProductForm K (fun x => Q₁ x + Q₂ x) (ι₁ ⊕ ι₂) := by
  obtain ⟨p₁, q₁, w₁, f₁⟩ := h₁
  obtain ⟨p₂, q₂, w₂, f₂⟩ := h₂
  refine ⟨Sum.elim p₁ p₂, Sum.elim q₁ q₂, Sum.elim w₁ w₂, fun x => ?_⟩
  dsimp only
  rw [f₁ x, f₂ x, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Any matrix commutator `[A x, B x]` of `K`-linear legs routed through a `K`-linear output map
`out` uses `2 * card ι` products whenever `matMul N K` uses `card ι` separated products. -/
theorem commutator_productForm {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {N : ℕ} {ι : Type*} [Fintype ι]
    (A B : V →ₗ[K] Square N K) (out : Square N K →ₗ[K] W)
    (scheme : Whole.Separated K (Whole.matMul N K) ι) :
    Whole.ProductForm K (fun x => out (A x * B x - B x * A x)) (ι ⊕ ι) := by
  obtain ⟨u, v, w, law⟩ := scheme
  refine ⟨Sum.elim (fun i => (u i).comp A) (fun i => (u i).comp B),
    Sum.elim (fun i => (v i).comp B) (fun i => (v i).comp A),
    Sum.elim (fun i => out (w i)) (fun i => -out (w i)), fun x => ?_⟩
  have h1 : A x * B x = ∑ i, (u i (A x) * v i (B x)) • w i := law (A x) (B x)
  have h2 : B x * A x = ∑ i, (u i (B x) * v i (A x)) • w i := law (B x) (A x)
  dsimp only
  rw [map_sub, h1, h2, map_sum, map_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, map_smul, smul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Polarizing any `Whole.ProductForm` of a vector field `Q` satisfying `RestrictsToMatMul K Q m`
bounds `Whole.separatedRank K m ≤ 2 * Fintype.card ι`. -/
theorem RestrictsToMatMul.separatedRank_le_two_mul_card {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : V → W} {m : ℕ} {ι : Type} [Fintype ι]
    (hQ : RestrictsToMatMul K Q m) (hpf : Whole.ProductForm K Q ι) :
    Whole.separatedRank K m ≤ 2 * Fintype.card ι := by
  obtain ⟨E, F, D, _, hpol⟩ := hQ
  obtain ⟨p, q, w, form⟩ := Whole.product_reindex K (Fintype.equivFin ι) hpf
  obtain ⟨u, v, out, sep⟩ := Whole.side_polar_product_count p q w Q form E F D
    (Whole.matMul m K) (fun X Y => (hpol X Y).symm)
  have hle : Whole.separatedRank K m ≤ Fintype.card ι + Fintype.card ι := by
    apply Nat.sInf_le
    exact ⟨Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι), inferInstance, by simp, ⟨u, v, out, sep⟩⟩
  simpa only [two_mul] using hle

/-- Whenever `Q` has at least one finite `ProductForm` and satisfies `RestrictsToMatMul K Q m`,
`Whole.separatedRank K m ≤ 2 * Whole.quadraticCount K Q`. -/
theorem RestrictsToMatMul.separatedRank_le_quadraticCount {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : V → W} {m : ℕ}
    (hQ : RestrictsToMatMul K Q m)
    (hne : ∃ (ι : Type) (_ : Fintype ι), Whole.ProductForm K Q ι) :
    Whole.separatedRank K m ≤ 2 * Whole.quadraticCount K Q := by
  rcases hne with ⟨ι₀, hι₀, hpf₀⟩
  let _ : Fintype ι₀ := hι₀
  obtain ⟨ι, hι, hcard, scheme⟩ :=
    Nat.sInf_mem
      (s := {d | ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧ Whole.ProductForm K Q ι})
      ⟨Fintype.card ι₀, ι₀, hι₀, rfl, hpf₀⟩
  let _ : Fintype ι := hι
  change Fintype.card ι = Whole.quadraticCount K Q at hcard
  rw [← hcard]
  exact hQ.separatedRank_le_two_mul_card scheme

/-- Bridge from `Whole.sideLift_field_restriction`: any `SideLift` and `InverseModScalars`
witness `RestrictsToMatMul` for `Whole.zeitlinField`. -/
theorem zeitlinField_restrictsToMatMul {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) (inverse : Whole.InverseModScalars K Δ inv) :
    RestrictsToMatMul K (Whole.zeitlinField K Δ inv) m := by
  obtain ⟨E, F, D, h⟩ := Whole.sideLift_field_restriction Δ inv I J apart hj H inverse
  exact ⟨E, F, D, fun X Y => (h X Y).1, fun X Y => (h X Y).2⟩

/-- Dependent-family exponent `ω` transfer over any commutative ring `K` with
`StrongRankCondition K` (in particular `ℝ` or `ℂ`): for `N`-indexed vector fields
`Q N : V N → W N`, an eventual half-side rank lower bound and linear-in-`separatedRank K N`
upper bound force `log (quadraticCount K (Q N)) / log N → ω` whenever
`log (separatedRank K n) / log n → ω`. -/
theorem family_exponent_omega_over (K : Type*) [CommRing K] [StrongRankCondition K]
    {V W : ℕ → Type*} [∀ N, AddCommGroup (V N)] [∀ N, Module K (V N)]
    [∀ N, AddCommGroup (W N)] [∀ N, Module K (W N)]
    (Q : ∀ N, V N → W N) (C : ℕ) (hC : 1 ≤ C) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank K n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (low : ∀ᶠ N in atTop, Whole.separatedRank K (N / 2) ≤ 2 * Whole.quadraticCount K (Q N))
    (up : ∀ᶠ N in atTop, Whole.quadraticCount K (Q N) ≤ C * Whole.separatedRank K N) :
    Tendsto (fun N : ℕ => Real.log ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) / Real.log N)
      atTop (𝓝 ω) := by
  have halfInf : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b => ⟨2 * b, fun a ha => by omega⟩
  have composed : Tendsto (fun N : ℕ =>
      Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ))
      atTop (𝓝 ω) :=
    exponent.comp halfInf
  have logInf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (c : ℝ) : Tendsto (fun N : ℕ => c / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logInf
  have ratio : Tendsto (fun N : ℕ => Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - Real.log 4 / Real.log (N : ℝ))
      (h := fun _ : ℕ => (1 : ℝ))
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (small (Real.log 4)))
      tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have npos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have quarter : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        exact_mod_cast (by omega : N ≤ (N / 2) * 4)
      have hlog : Real.log (N : ℝ) - Real.log 4 ≤ Real.log ((N / 2 : ℕ) : ℝ) := by
        rw [← Real.log_div npos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
        exact Real.log_le_log (div_pos npos (by norm_num)) quarter
      calc
        1 - Real.log 4 / Real.log (N : ℝ) =
            (Real.log (N : ℝ) - Real.log 4) / Real.log (N : ℝ) := by
          rw [sub_div, div_self e.ne']
        _ ≤ Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hlog e.le
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      calc
        Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ) ≤ Real.log (N : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 2))
              (by exact_mod_cast Nat.div_le_self N 2)) e.le
        _ = 1 := div_self e.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ =>
      (Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)) *
        (Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) - Real.log 2 / Real.log (N : ℝ))
    (h := fun N : ℕ =>
      Real.log ((Whole.separatedRank K N : ℕ) : ℝ) / Real.log (N : ℝ) +
        Real.log (C : ℝ) / Real.log (N : ℝ))
    (by simpa only [mul_one, sub_zero] using (composed.mul ratio).sub (small (Real.log 2)))
    (by simpa only [add_zero] using exponent.add (small (Real.log (C : ℝ))))
  · filter_upwards [low, eventually_ge_atTop 4] with N hl hN
    have hr := Whole.separated_side_le_rank K (N / 2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have n1 : (1 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N / 2)
    have lpos : 0 < ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.quadraticCount K (Q N))
    have hmnz : Real.log ((N / 2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos n1).ne'
    have hl' : ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) ≤
        2 * ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) := by
      exact_mod_cast hl
    have rpos : 0 < ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.separatedRank K (N / 2))
    have step := Real.log_le_log rpos hl'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) lpos.ne'] at step
    have hlog : Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) - Real.log 2 ≤
        Real.log ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) := by linarith
    have ident :
        (Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)) *
          (Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) =
        Real.log ((Whole.separatedRank K (N / 2) : ℕ) : ℝ) / Real.log (N : ℝ) := by
      field_simp [hmnz, e.ne']
    rw [ident, ← sub_div]
    exact div_le_div_of_nonneg_right hlog e.le
  · filter_upwards [up, low, eventually_ge_atTop 4] with N hu hl hN
    have hr := Whole.separated_side_le_rank K N
    have hrHalf := Whole.separated_side_le_rank K (N / 2)
    have e : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have rpos : 0 < ((Whole.separatedRank K N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.separatedRank K N)
    have lpos : 0 < ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Whole.quadraticCount K (Q N))
    have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
    have hu' : ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) ≤
        (C : ℝ) * ((Whole.separatedRank K N : ℕ) : ℝ) := by
      exact_mod_cast hu
    have step := Real.log_le_log lpos hu'
    rw [Real.log_mul hC0 rpos.ne'] at step
    have hlog : Real.log ((Whole.quadraticCount K (Q N) : ℕ) : ℝ) ≤
        Real.log ((Whole.separatedRank K N : ℕ) : ℝ) + Real.log (C : ℝ) := by linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog e.le

/-- Dependent-family exponent `ω` transfer: for `N`-indexed real vector fields
`Q N : V N → W N`, an eventual half-side rank lower bound and linear-in-`separatedRank ℝ N`
upper bound force `log (quadraticCount ℝ (Q N)) / log N → ω` whenever
`log (separatedRank ℝ n) / log n → ω`. -/
theorem family_exponent_omega
    {V W : ℕ → Type*} [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    [∀ N, AddCommGroup (W N)] [∀ N, Module ℝ (W N)]
    (Q : ∀ N, V N → W N) (C : ℕ) (hC : 1 ≤ C) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℝ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (low : ∀ᶠ N in atTop, Whole.separatedRank ℝ (N / 2) ≤ 2 * Whole.quadraticCount ℝ (Q N))
    (up : ∀ᶠ N in atTop, Whole.quadraticCount ℝ (Q N) ≤ C * Whole.separatedRank ℝ N) :
    Tendsto (fun N : ℕ => Real.log ((Whole.quadraticCount ℝ (Q N) : ℕ) : ℝ) / Real.log N)
      atTop (𝓝 ω) :=
  family_exponent_omega_over ℝ Q C hC ω exponent low up

/-- Dependent-family exponent `ω` transfer for any Euler–Zeitlin family satisfying
`Whole.Hardness K (Δ N) (inv N) (N / 2)` eventually. -/
theorem zeitlin_family_exponent_omega (K : Type*) [CommRing K] [StrongRankCondition K]
    (Δ inv : ∀ N, Square N K →ₗ[K] Square N K) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank K n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (hard : ∀ᶠ N in atTop, Whole.Hardness K (Δ N) (inv N) (N / 2)) :
    Tendsto (fun N : ℕ =>
        Real.log ((Whole.quadraticCount K (Whole.zeitlinField K (Δ N) (inv N)) : ℕ) : ℝ) /
          Real.log N)
      atTop (𝓝 ω) := by
  refine family_exponent_omega_over K (fun N => Whole.zeitlinField K (Δ N) (inv N))
    2 (by decide) ω exponent ?_ ?_
  · filter_upwards [hard] with N hN
    exact hN.2.1
  · filter_upwards [hard] with N hN
    exact hN.2.2

end Restrictions

/-! ### Section 2: Zeitlin 2D Magnetohydrodynamics (`mhd_restricts_euler`, `mhd_restricts_matmul`) -/

section MHD

/-- State pair `(W, Θ)` of 2D Zeitlin MHD on `Square N K`: vorticity `W` and magnetic
flux potential `Θ`. -/
abbrev MHDState (N : ℕ) (K : Type*) := Square N K × Square N K

/-- Zeitlin 2D MHD vector field on a matrix Lie algebra:
with `Ψ = inv W` (`Δ⁻¹ W`) and `J = Δ Θ`,
`W' = [Ψ, W] + [Θ, J]` and `Θ' = [Ψ, Θ]`. -/
def mhdField (K : Type*) [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (state : MHDState N K) : MHDState N K :=
  let W := state.1
  let Θ := state.2
  let Ψ := inv W
  let J := Δ Θ
  ((Ψ * W - W * Ψ) + (Θ * J - J * Θ), Ψ * Θ - Θ * Ψ)

/-- Both output components of `mhdField` are traceless (`∈ sl(N, K) × sl(N, K)`). -/
theorem mhdField_trace_zero {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) (state : MHDState N K) :
    Matrix.trace (mhdField K Δ inv state).1 = 0 ∧
      Matrix.trace (mhdField K Δ inv state).2 = 0 := by
  refine ⟨?_, ?_⟩
  · change Matrix.trace ((inv state.1 * state.1 - state.1 * inv state.1) +
        (state.2 * Δ state.2 - Δ state.2 * state.2)) = 0
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm (inv state.1) state.1,
      Matrix.trace_mul_comm state.2 (Δ state.2), sub_self, sub_self, add_zero]
  · change Matrix.trace (inv state.1 * state.2 - state.2 * inv state.1) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- On skew-Hermitian states `(W, Θ)` whose `Ψ = inv W` and `J = Δ Θ` are skew-Hermitian,
`mhdField` preserves `su(N) × su(N)` (`Xᴴ = -X` and `tr X = 0` on both components). -/
theorem mhdField_skewHermitian {N : ℕ}
    (Δ inv : Square N ℂ →ₗ[ℝ] Square N ℂ) (W Θ : Square N ℂ)
    (hW : Wᴴ = -W) (hΘ : Θᴴ = -Θ) (hΨ : (inv W)ᴴ = -inv W) (hJ : (Δ Θ)ᴴ = -Δ Θ) :
    let out := ((inv W * W - W * inv W) + (Θ * Δ Θ - Δ Θ * Θ), inv W * Θ - Θ * inv W)
    out.1ᴴ = -out.1 ∧ out.2ᴴ = -out.2 := by
  intro out
  have hcomm (X Y : Square N ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
      (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX, hY]
    simp [sub_eq_add_neg]
  refine ⟨?_, hcomm (inv W) Θ hΨ hΘ⟩
  dsimp [out]
  rw [conjTranspose_add, hcomm (inv W) W hΨ hW, hcomm Θ (Δ Θ) hΘ hJ, neg_add]

/-- On the zero-magnetic-field slice `Θ = 0` (`B = 0`), `mhdField` leaves `{Θ = 0}` invariant
and coincides identically with the Euler–Zeitlin vector field `Whole.zeitlinField`. -/
@[simp] theorem mhd_zero_magnetic_slice {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) (W : Square N K) :
    mhdField K Δ inv (W, 0) = (Whole.zeitlinField K Δ inv W, 0) := by
  simp [mhdField, Whole.zeitlinField]

/-- **Zeitlin 2D MHD restricts to Euler–Zeitlin (`mhd_restricts_euler`)**:
via `W ↦ (W, 0)` and `(W', Θ') ↦ W'`, `mhdField K Δ inv` restricts linearly to
`Whole.zeitlinField K Δ inv`. -/
theorem mhd_restricts_euler {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) :
    FieldRestriction K (mhdField K Δ inv) (Whole.zeitlinField K Δ inv) := by
  refine ⟨LinearMap.inl K (Square N K) (Square N K),
    LinearMap.fst K (Square N K) (Square N K), fun W => ?_⟩
  simp [mhd_zero_magnetic_slice]

/-- **Matrix-multiplication corollary for 2D Zeitlin MHD (`mhd_restricts_matmul`)**:
composing `mhd_restricts_euler` with `zeitlinField_restrictsToMatMul` gives both
single-evaluation and polarized `m × m` matrix-multiplication restrictions of `mhdField`. -/
theorem mhd_restricts_matmul {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) (inverse : Whole.InverseModScalars K Δ inv) :
    RestrictsToMatMul K (mhdField K Δ inv) m :=
  (mhd_restricts_euler Δ inv).restrictsToMatMul
    (zeitlinField_restrictsToMatMul Δ inv I J apart hj H inverse)

/-- Independent-leg restriction via the magnetic induction equation `Θ' = [Ψ, Θ]`:
given `Whole.InverseModScalars K Δ inv` alone (with no `SideLift` hypothesis on `Δ`),
`mhdField` restricts to rectangular `p × N × q` matrix multiplication for any disjoint
row/column index sets `I : Fin p ↪ Fin N`, `J : Fin q ↪ Fin N`. -/
theorem mhd_induction_restricts_matmul {K : Type*} [CommRing K] {N p q : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (inverse : Whole.InverseModScalars K Δ inv)
    (I : Fin p ↪ Fin N) (J : Fin q ↪ Fin N) (apart : ∀ i j, I i ≠ J j) :
    ∃ (E : Matrix (Fin p) (Fin N) K →ₗ[K] MHDState N K)
      (F : Matrix (Fin N) (Fin q) K →ₗ[K] MHDState N K)
      (D : MHDState N K →ₗ[K] Matrix (Fin p) (Fin q) K),
      (∀ A B, D (mhdField K Δ inv (E A + F B)) = A * B) ∧
      (∀ A B, D (mhdField K Δ inv (E A + F B) -
        mhdField K Δ inv (E A) - mhdField K Δ inv (F B)) = A * B) := by
  obtain ⟨L, R, D₀, hmul⟩ := OmegaMoves.matrixMul_restricts_commutator (K := K) I J apart
  let E : Matrix (Fin p) (Fin N) K →ₗ[K] MHDState N K :=
    (LinearMap.inl K (Square N K) (Square N K)).comp (Δ.comp L)
  let F : Matrix (Fin N) (Fin q) K →ₗ[K] MHDState N K :=
    (LinearMap.inr K (Square N K) (Square N K)).comp R
  let D : MHDState N K →ₗ[K] Matrix (Fin p) (Fin q) K :=
    D₀.comp (LinearMap.snd K (Square N K) (Square N K))
  have eval (A : Matrix (Fin p) (Fin N) K) (B : Matrix (Fin N) (Fin q) K) :
      D (mhdField K Δ inv (E A + F B)) = A * B := by
    obtain ⟨c, hc⟩ := inverse (L A)
    change D₀ (inv (Δ (L A) + 0) * (0 + R B) - (0 + R B) * inv (Δ (L A) + 0)) = A * B
    rw [add_zero, zero_add, hc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, add_sub_add_right_eq_sub, hmul]
  refine ⟨E, F, D, eval, fun A B => ?_⟩
  have hA : D (mhdField K Δ inv (E A)) = 0 := by simpa using eval A 0
  have hB : D (mhdField K Δ inv (F B)) = 0 := by simpa using eval 0 B
  rw [map_sub, map_sub, eval, hA, hB, sub_zero, sub_zero]

/-- Upper product-form bound for `mhdField`: three `N × N` commutators (`[Ψ, W]`, `[Θ, J]`,
and `[Ψ, Θ]`) evaluate in `6 * card ι` products whenever `matMul N K` uses `card ι`. -/
theorem mhd_upper {K : Type*} [CommRing K] {N : ℕ} {ι : Type*} [Fintype ι]
    (Δ inv : Square N K →ₗ[K] Square N K)
    (scheme : Whole.Separated K (Whole.matMul N K) ι) :
    Whole.ProductForm K (mhdField K Δ inv) (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (ι ⊕ ι)) := by
  let fstL := LinearMap.fst K (Square N K) (Square N K)
  let sndL := LinearMap.snd K (Square N K) (Square N K)
  let inlL := LinearMap.inl K (Square N K) (Square N K)
  let inrL := LinearMap.inr K (Square N K) (Square N K)
  have h1 := commutator_productForm (inv.comp fstL) fstL inlL scheme
  have h2 := commutator_productForm sndL (Δ.comp sndL) inlL scheme
  have h3 := commutator_productForm (inv.comp fstL) sndL inrL scheme
  obtain ⟨p, q, w, hw⟩ := productForm_add (productForm_add h1 h2) h3
  refine ⟨p, q, w, fun state => ?_⟩
  simpa [mhdField, fstL, sndL, inlL, inrL] using hw state

/-- Normal-form multiplicative complexity bounds for 2D Zeitlin MHD from any
`RestrictsToMatMul K (mhdField K Δ inv) m` witness. -/
theorem mhd_cost_bounds_of_restricts {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (hres : RestrictsToMatMul K (mhdField K Δ inv) m) :
    Whole.separatedRank K m ≤ 2 * Whole.quadraticCount K (mhdField K Δ inv) ∧
      Whole.quadraticCount K (mhdField K Δ inv) ≤ 6 * Whole.separatedRank K N := by
  have hne : ∃ (ι : Type) (_ : Fintype ι), Whole.ProductForm K (mhdField K Δ inv) ι :=
    ⟨_, inferInstance, mhd_upper Δ inv (Whole.separated_naive K N)⟩
  refine ⟨hres.separatedRank_le_quadraticCount hne, ?_⟩
  obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty K N⟩
  let _ : Fintype ι := hι
  change Fintype.card ι = Whole.separatedRank K N at hcard
  have hpf := mhd_upper Δ inv scheme
  have hle : Whole.quadraticCount K (mhdField K Δ inv) ≤
      Fintype.card (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (ι ⊕ ι)) :=
    Nat.sInf_le ⟨_, inferInstance, rfl, hpf⟩
  have hcard6 : Fintype.card (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (ι ⊕ ι)) = 6 * Whole.separatedRank K N := by
    simp only [Fintype.card_sum, hcard]
    omega
  exact hle.trans_eq hcard6

/-- Normal-form multiplicative complexity bounds for 2D Zeitlin MHD:
`Whole.separatedRank K m ≤ 2 * Whole.quadraticCount K (mhdField K Δ inv)` and
`Whole.quadraticCount K (mhdField K Δ inv) ≤ 6 * Whole.separatedRank K N`. -/
theorem mhd_cost_bounds {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J) (inverse : Whole.InverseModScalars K Δ inv) :
    Whole.separatedRank K m ≤ 2 * Whole.quadraticCount K (mhdField K Δ inv) ∧
      Whole.quadraticCount K (mhdField K Δ inv) ≤ 6 * Whole.separatedRank K N :=
  mhd_cost_bounds_of_restricts Δ inv (mhd_restricts_matmul Δ inv I J apart hj H inverse)

/-- Asymptotic exponent `ω` for any real 2D Zeitlin MHD family admitting half-side `SideLift`
and `InverseModScalars` eventually. -/
theorem mhd_exponent (Δ inv : ∀ N, Square N ℝ →ₗ[ℝ] Square N ℝ) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℝ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (lifts : ∀ᶠ N in atTop,
      ∃ (I J : Fin (N / 2) → Fin N),
        (∀ i j, I i ≠ J j) ∧ Function.Injective J ∧
        Nonempty (Whole.SideLift (Δ N) I J) ∧ Whole.InverseModScalars ℝ (Δ N) (inv N)) :
    Tendsto (fun N : ℕ =>
        Real.log ((Whole.quadraticCount ℝ (mhdField ℝ (Δ N) (inv N)) : ℕ) : ℝ) / Real.log N)
      atTop (𝓝 ω) := by
  refine family_exponent_omega (fun N => mhdField ℝ (Δ N) (inv N)) 6 (by decide) ω exponent ?_ ?_
  · filter_upwards [lifts] with N ⟨I, J, apart, hj, ⟨H⟩, hinv⟩
    exact (mhd_cost_bounds (Δ N) (inv N) I J apart hj H hinv).1
  · filter_upwards [lifts] with N ⟨I, J, apart, hj, ⟨H⟩, hinv⟩
    exact (mhd_cost_bounds (Δ N) (inv N) I J apart hj H hinv).2

end MHD

/-! ### Section 3: Quasi-Geostrophic (QG) Zeitlin (`qg_restricts_euler`, `qg_sideLift`) -/

section QG

/-- Screened Helmholtz operator `Δ_μ = Δ - μ • id` relating streamfunction `Ψ` to
quasi-geostrophic potential vorticity. With Zeitlin's sign convention `Δ ≥ 0` (symbol
`a² + b²`, i.e. `Δ = -∇²`), the physical screened operator is `Δ + λ⁻²`, so physical
screening is `μ = -λ⁻²` (the case `Re μ ≤ 0` covered by `centered_qg_hardness`). -/
def helmholtz (K : Type*) [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) :
    Square N K →ₗ[K] Square N K :=
  Δ - μ • LinearMap.id

@[simp] theorem helmholtz_apply {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) (Ψ : Square N K) :
    helmholtz K Δ μ Ψ = Δ Ψ - μ • Ψ := rfl

@[simp] theorem helmholtz_zero {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) :
    helmholtz K Δ 0 = Δ := by
  ext Ψ i j
  simp [helmholtz]

/-- Quasi-geostrophic Zeitlin vector field `Q' = [Ψ, Q]` in potential-vorticity coordinates,
where `Ψ = inv_μ Q` represents `(Δ - λ⁻²)⁻¹ Q` (`μ = λ⁻²`). -/
def qgField (K : Type*) [CommRing K] {N : ℕ}
    (_Δ : Square N K →ₗ[K] Square N K) (_μ : K)
    (inv_μ : Square N K →ₗ[K] Square N K) (Q : Square N K) : Square N K :=
  inv_μ Q * Q - Q * inv_μ Q

/-- `qgField K Δ μ inv_μ` is definitionally `Whole.zeitlinField K (helmholtz K Δ μ) inv_μ`. -/
@[simp] theorem qgField_eq_zeitlinField_helmholtz {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) (inv_μ : Square N K →ₗ[K] Square N K) :
    qgField K Δ μ inv_μ = Whole.zeitlinField K (helmholtz K Δ μ) inv_μ := rfl

/-- At `μ = 0` (`λ⁻² = 0`), QG–Zeitlin is identically Euler–Zeitlin (`Whole.zeitlinField`). -/
@[simp] theorem qgField_zero {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) :
    qgField K Δ 0 inv = Whole.zeitlinField K Δ inv := rfl

/-- At `μ = 0` (`λ⁻² = 0`), `qgField` restricts to `Whole.zeitlinField` via the identity maps. -/
theorem qg_zero_restricts_euler {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) :
    FieldRestriction K (qgField K Δ 0 inv) (Whole.zeitlinField K Δ inv) :=
  FieldRestriction.refl _

/-- Quasi-geostrophic Zeitlin vector field in streamfunction coordinates
`Ψ ↦ [Ψ, (Δ - μ) Ψ]`. -/
def qgStreamField (K : Type*) [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) (Ψ : Square N K) : Square N K :=
  Ψ * helmholtz K Δ μ Ψ - helmholtz K Δ μ Ψ * Ψ

/-- In streamfunction coordinates, `[Ψ, (Δ - μ) Ψ] = [Ψ, Δ Ψ]` holds identically for every
screening parameter `μ : K` because `Ψ` commutes with `μ • Ψ`. -/
theorem qgStreamField_eq_euler {K : Type*} [CommRing K] {N : ℕ}
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) (Ψ : Square N K) :
    qgStreamField K Δ μ Ψ = Ψ * Δ Ψ - Δ Ψ * Ψ := by
  simp only [qgStreamField, helmholtz_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

/-- Right-inverse companion to `Whole.InverseModScalars`: `Δ (inv W)` recovers `W` up to a
scalar multiple of the identity matrix `1`. -/
def RightInverseModScalars (K : Type*) [CommRing K] {N : ℕ}
    (Δ inv : Square N K →ₗ[K] Square N K) : Prop :=
  ∀ W, ∃ c : K, Δ (inv W) = W + c • 1

/-- On streamfunction images (`Q = (Δ - μ) S` vs `W = Δ S`), QG–Zeitlin and Euler–Zeitlin
evaluate to the exact same matrix `[S, Δ S]` under `Whole.InverseModScalars` alone. -/
theorem qgField_helmholtz_eq_zeitlinField {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv inv_μ : Square N K →ₗ[K] Square N K) (μ : K)
    (h_euler : Whole.InverseModScalars K Δ inv)
    (h_qg : Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ)
    (S : Square N K) :
    qgField K Δ μ inv_μ (helmholtz K Δ μ S) = Whole.zeitlinField K Δ inv (Δ S) := by
  change inv_μ (helmholtz K Δ μ S) * helmholtz K Δ μ S -
      helmholtz K Δ μ S * inv_μ (helmholtz K Δ μ S) =
    inv (Δ S) * Δ S - Δ S * inv (Δ S)
  rw [Whole.inverse_laplacian_field (helmholtz K Δ μ) inv_μ h_qg S,
    Whole.inverse_laplacian_field Δ inv h_euler S]
  exact qgStreamField_eq_euler Δ μ S

/-- Pointwise QG-to-Euler identity under range-restricted Helmholtz inversion: if `inv`
right-inverts `Δ` modulo scalars and `inv_μ` left-inverts `Δ - μ • id` modulo scalars on
`range inv`, then `qgField K Δ μ inv_μ ((Δ - μ • id) (inv W)) = Whole.zeitlinField K Δ inv W`. -/
theorem qgField_comp_helmholtz_inv {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv inv_μ : Square N K →ₗ[K] Square N K) (μ : K)
    (h_euler : RightInverseModScalars K Δ inv)
    (h_qg : ∀ W, ∃ c : K, inv_μ (helmholtz K Δ μ (inv W)) = inv W + c • 1)
    (W : Square N K) :
    qgField K Δ μ inv_μ (helmholtz K Δ μ (inv W)) = Whole.zeitlinField K Δ inv W := by
  obtain ⟨c, hc⟩ := h_qg W
  obtain ⟨d, hd⟩ := h_euler W
  let Ψ := inv W
  change inv_μ (helmholtz K Δ μ Ψ) * helmholtz K Δ μ Ψ -
      helmholtz K Δ μ Ψ * inv_μ (helmholtz K Δ μ Ψ) =
    Ψ * W - W * Ψ
  have h1 : inv_μ (helmholtz K Δ μ Ψ) * helmholtz K Δ μ Ψ -
        helmholtz K Δ μ Ψ * inv_μ (helmholtz K Δ μ Ψ) =
      qgStreamField K Δ μ Ψ := by
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, add_sub_add_right_eq_sub]
    rfl
  rw [h1, qgStreamField_eq_euler, hd, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, add_sub_add_right_eq_sub]

/-- **Quasi-geostrophic Zeitlin restricts to Euler–Zeitlin (`qg_restricts_euler`)**:
for any screening parameter `μ = λ⁻² : K`, whenever `RightInverseModScalars K Δ inv` and
`Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ` hold, encoding `W ↦ (Δ - μ • id) (inv W)`
with readout `id` restricts `qgField K Δ μ inv_μ` linearly to `Whole.zeitlinField K Δ inv`. -/
theorem qg_restricts_euler {K : Type*} [CommRing K] {N : ℕ}
    (Δ inv inv_μ : Square N K →ₗ[K] Square N K) (μ : K)
    (h_euler : RightInverseModScalars K Δ inv)
    (h_qg : Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ) :
    FieldRestriction K (qgField K Δ μ inv_μ) (Whole.zeitlinField K Δ inv) := by
  refine ⟨(helmholtz K Δ μ).comp inv, LinearMap.id, fun W => ?_⟩
  exact qgField_comp_helmholtz_inv Δ inv inv_μ μ h_euler (fun V => h_qg (inv V)) W

/-- **Every Euler `SideLift` is automatically a screened QG `SideLift` (`qg_sideLift`)**:
since `H.lift X` vanishes on rows `I`, `(μ • id) (H.lift X)` vanishes on block `I × J`, so
`(Δ - μ • id) (H.lift X)` has the exact same `(I, J)` block `X` for every `μ : K`. -/
def qg_sideLift {K : Type*} [CommRing K] {N m : ℕ}
    {Δ : Square N K →ₗ[K] Square N K} {I J : Fin m → Fin N}
    (H : Whole.SideLift Δ I J) (μ : K) :
    Whole.SideLift (helmholtz K Δ μ) I J where
  lift := H.lift
  rows := H.rows
  cols := H.cols
  block X i j := by
    simp [helmholtz, H.block, H.rows]

/-- Block recovery identity for `qg_sideLift`. -/
theorem qg_sideLift_block {K : Type*} [CommRing K] {N m : ℕ}
    {Δ : Square N K →ₗ[K] Square N K} {I J : Fin m → Fin N}
    (H : Whole.SideLift Δ I J) (μ : K) (X : Square m K) (i j : Fin m) :
    helmholtz K Δ μ ((qg_sideLift H μ).lift X) (I i) (J j) = X i j :=
  (qg_sideLift H μ).block X i j

/-- **Matrix-multiplication restriction for general-`μ` QG–Zeitlin (`qg_restricts_matmul`)**:
given any `Whole.SideLift Δ I J` for the unscreened Laplacian `Δ` and
`Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ` for `Δ - μ • id` (with no Euler solver
`inv` required), `qgField K Δ μ inv_μ` restricts to `m × m` matrix multiplication. -/
theorem qg_restricts_matmul {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv_μ : Square N K →ₗ[K] Square N K) (μ : K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J)
    (inverse_μ : Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ) :
    RestrictsToMatMul K (qgField K Δ μ inv_μ) m :=
  zeitlinField_restrictsToMatMul (helmholtz K Δ μ) inv_μ I J apart hj (qg_sideLift H μ) inverse_μ

/-- **Full `Whole.Hardness` for general-`μ` QG–Zeitlin (`qg_hardness`)**:
combining `qg_sideLift` with `Whole.zeitlin_hardness` yields single-evaluation and polarized
`m × m` recovery plus `separatedRank K m ≤ 2 * quadraticCount K (qgField K Δ μ inv_μ) ≤
4 * separatedRank K N`. -/
theorem qg_hardness {K : Type*} [CommRing K] {N m : ℕ}
    (Δ inv_μ : Square N K →ₗ[K] Square N K) (μ : K)
    (I J : Fin m → Fin N) (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J)
    (H : Whole.SideLift Δ I J)
    (inverse_μ : Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ) :
    Whole.Hardness K (helmholtz K Δ μ) inv_μ m :=
  Whole.zeitlin_hardness K (helmholtz K Δ μ) inv_μ I J apart hj (qg_sideLift H μ) inverse_μ

/-- Asymptotic exponent `ω` for any real QG–Zeitlin family `qgField ℝ (Δ N) (μ N) (inv_μ N)`
admitting half-side `SideLift (Δ N)` and `InverseModScalars ℝ (helmholtz ℝ (Δ N) (μ N))`
eventually. -/
theorem qg_exponent (Δ inv_μ : ∀ N, Square N ℝ →ₗ[ℝ] Square N ℝ) (μ : ℕ → ℝ) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℝ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω))
    (lifts : ∀ᶠ N in atTop,
      ∃ (I J : Fin (N / 2) → Fin N),
        (∀ i j, I i ≠ J j) ∧ Function.Injective J ∧
        Nonempty (Whole.SideLift (Δ N) I J) ∧
        Whole.InverseModScalars ℝ (helmholtz ℝ (Δ N) (μ N)) (inv_μ N)) :
    Tendsto (fun N : ℕ =>
        Real.log ((Whole.quadraticCount ℝ (qgField ℝ (Δ N) (μ N) (inv_μ N)) : ℕ) : ℝ) / Real.log N)
      atTop (𝓝 ω) := by
  refine family_exponent_omega (fun N => qgField ℝ (Δ N) (μ N) (inv_μ N)) 2 (by decide) ω
    exponent ?_ ?_
  · filter_upwards [lifts] with N ⟨I, J, apart, hj, ⟨H⟩, hinv⟩
    exact (qg_hardness (Δ N) (inv_μ N) (μ N) I J apart hj H hinv).2.1
  · filter_upwards [lifts] with N ⟨I, J, apart, hj, ⟨H⟩, hinv⟩
    exact (qg_hardness (Δ N) (inv_μ N) (μ N) I J apart hj H hinv).2.2

/-- Exact necessary and sufficient condition for `helmholtz K Δ μ` to possess a linear inverse
modulo scalars over a field (`N ≥ 1`): `μ` is not a non-scalar eigenvalue of `Δ`
(`ker (Δ - μ • id) ≤ K ∙ 1`). -/
theorem helmholtz_exists_inverseModScalars_iff {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (Δ : Square N K →ₗ[K] Square N K) (μ : K) :
    (∃ inv_μ, Whole.InverseModScalars K (helmholtz K Δ μ) inv_μ) ↔
      LinearMap.ker (helmholtz K Δ μ) ≤ K ∙ (1 : Square N K) := by
  constructor
  · rintro ⟨inv_μ, hinv⟩ S hS
    obtain ⟨c, hc⟩ := hinv S
    rw [LinearMap.mem_ker.mp hS, map_zero] at hc
    rw [Submodule.mem_span_singleton]
    refine ⟨-c, ?_⟩
    rw [neg_smul]
    exact (eq_neg_of_add_eq_zero_left hc.symm).symm
  · exact OmegaMoves.exists_inverseModScalars_of_ker_le 0 (helmholtz K Δ μ)

/-- Over any field `K` with `(N : K) ≠ 0`, any operator `Δ` satisfying `Δ 1 = 0`,
`ker Δ ≤ K ∙ 1`, and `∀ S, trace (Δ S) = 0` admits a linear pseudo-inverse `inv` satisfying
both `Whole.InverseModScalars K Δ inv` and `RightInverseModScalars K Δ inv`. -/
theorem exists_bothInverseModScalars_of_trace_zero {K : Type*} [Field K] {N : ℕ}
    (hN : (N : K) ≠ 0) (Δ : Square N K →ₗ[K] Square N K)
    (h1 : Δ 1 = 0)
    (hker : LinearMap.ker Δ ≤ K ∙ (1 : Square N K))
    (htr : ∀ S, Matrix.trace (Δ S) = 0) :
    ∃ inv : Square N K →ₗ[K] Square N K,
      Whole.InverseModScalars K Δ inv ∧ RightInverseModScalars K Δ inv := by
  let H := LinearMap.ker (Matrix.traceLinearMap (Fin N) K K)
  let proj₀ : Square N K →ₗ[K] Square N K :=
    { toFun := fun M => M - (Matrix.trace M / (N : K)) • (1 : Square N K)
      map_add' := fun M₁ M₂ => by
        simp only [Matrix.trace_add, add_div, add_smul]
        abel
      map_smul' := fun c M => by
        simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
          smul_sub, smul_smul] }
  have htr_one : Matrix.trace (1 : Square N K) = (N : K) := by
    simp [Matrix.trace]
  have hproj_mem (M : Square N K) : proj₀ M ∈ H := by
    change Matrix.trace (M - (Matrix.trace M / (N : K)) • (1 : Square N K)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, htr_one, smul_eq_mul, div_mul_cancel₀ _ hN, sub_self]
  let toH : Square N K →ₗ[K] H := proj₀.codRestrict H hproj_mem
  let ΔH : H →ₗ[K] H := (Δ.domRestrict H).codRestrict H (fun x => htr x.1)
  have hinj : Function.Injective ΔH := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hΔx : Δ x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker hΔx)
    have htrx : Matrix.trace x.1 = 0 := x.2
    rw [← hc, Matrix.trace_smul, htr_one, smul_eq_mul] at htrx
    have hc0 : c = 0 := (mul_eq_zero.mp htrx).resolve_right hN
    apply Subtype.ext
    rw [← hc, hc0, zero_smul]
    rfl
  let e : H ≃ₗ[K] H := LinearEquiv.ofBijective ΔH ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let inv : Square N K →ₗ[K] Square N K := H.subtype.comp (e.symm.toLinearMap.comp toH)
  refine ⟨inv, fun S => ?_, fun W => ?_⟩
  · refine ⟨-(Matrix.trace S / (N : K)), ?_⟩
    have hΔproj : Δ (proj₀ S) = Δ S := by
      change Δ (S - (Matrix.trace S / (N : K)) • 1) = Δ S
      rw [map_sub, map_smul, h1, smul_zero, sub_zero]
    have htoH_eq : toH (Δ S) = e (toH S) := by
      apply Subtype.ext
      change proj₀ (Δ S) = Δ (proj₀ S)
      have htrΔ : Matrix.trace (Δ S) = 0 := htr S
      change Δ S - (Matrix.trace (Δ S) / (N : K)) • 1 = Δ (proj₀ S)
      rw [htrΔ, zero_div, zero_smul, sub_zero, hΔproj]
    change (e.symm (toH (Δ S))).1 = S + -(Matrix.trace S / (N : K)) • 1
    rw [htoH_eq, e.symm_apply_apply]
    change S - (Matrix.trace S / (N : K)) • 1 = S + -(Matrix.trace S / (N : K)) • 1
    rw [sub_eq_add_neg, neg_smul]
  · refine ⟨-(Matrix.trace W / (N : K)), ?_⟩
    have hev : Δ (inv W) = (e (e.symm (toH W))).1 := rfl
    rw [hev, e.apply_symm_apply]
    change W - (Matrix.trace W / (N : K)) • 1 = W + -(Matrix.trace W / (N : K)) • 1
    rw [sub_eq_add_neg, neg_smul]

end QG

/-! ### Section 4: Unconditional Centered-Torus Discharges for MHD and Screened QG -/

section CenteredTorus

variable {N : ℕ} [NeZero N]

/-- Half-side `SideLift` for Zeitlin's centered torus Laplacian at every positive size `N`. -/
theorem centered_torus_sideLift (N : ℕ) [NeZero N] :
    ∃ (I J : Fin (N / 2) ↪ Fin N), (∀ i j, I i ≠ J j) ∧
      Nonempty (Whole.SideLift
        (Whole.centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))) I J) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · rw [show (2 * m) / 2 = m by omega]
    have : NeZero m := ⟨fun hm => (NeZero.ne (2 * m)) (by simp [hm])⟩
    refine ⟨Whole.firstHalf m, Whole.secondHalf m, ?_, Whole.even_centered_half_side m⟩
    intro i j h
    have hh := congrArg Fin.val h
    change i.val = m + j.val at hh
    omega
  · rw [show (2 * m + 1) / 2 = m by omega]
    let I := (Whole.firstHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    let J := (Whole.secondHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    refine ⟨I, J, ?_, Whole.odd_centered_half_side m _
      (Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * m + 1))) I J⟩
    intro i j h
    have hh := congrArg Fin.val h
    change i.val = m + j.val at hh
    omega

/-- Unconditional half-side (`⌊N / 2⌋`) matrix-multiplication restriction for 2D Zeitlin MHD
on Zeitlin's centered torus Laplacian at every positive size `N`. -/
theorem mhd_centered_torus_restricts_matmul (N : ℕ) [NeZero N] :
    let Δ := Whole.centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      RestrictsToMatMul ℂ (mhdField ℂ Δ inv) (N / 2) := by
  dsimp only
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let Δ := Whole.centeredLaplacian N ζ
  obtain ⟨inv, hinv⟩ :=
    CenteredKernel.centeredLaplacian_exists_inverseModScalars
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N))
  obtain ⟨I, J, apart, ⟨H⟩⟩ := centered_torus_sideLift N
  exact ⟨inv, hinv, mhd_restricts_matmul Δ inv I J apart J.injective H hinv⟩

/-- Whenever `μ : ℂ` avoids every nonzero centered Fourier eigenvalue `a² + b²`, the screened
operator `centeredLaplacian N ζ - μ • id` has at most scalar kernel `ℂ ∙ 1`. -/
theorem centered_helmholtz_ker_le_scalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (μ : ℂ)
    (hμ : ∀ k d : Fin N, (k.val ≠ N / 2 ∨ d ≠ 0) → CenteredKernel.centeredSymbol k d ≠ μ) :
    LinearMap.ker (helmholtz ℂ (Whole.centeredLaplacian N ζ) μ) ≤ ℂ ∙ (1 : Square N ℂ) := by
  let k₀ : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)⟩
  let u : Square N ℂ :=
    (CenteredKernel.centeredFourier hz).symm (Matrix.single k₀ (0 : Fin N) (1 : ℂ))
  have hu_ker : u ∈ LinearMap.ker (Whole.centeredLaplacian N ζ) := by
    rw [LinearMap.mem_ker]
    apply (CenteredKernel.centeredFourier hz).injective
    rw [map_zero]
    ext k d
    rw [CenteredKernel.centeredLaplacian_fourier hz u k d]
    dsimp [u]
    rw [LinearEquiv.apply_symm_apply]
    by_cases hkd : k = k₀ ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      simp [CenteredKernel.centeredSymbol, k₀]
    · have h0 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) k d = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with h
        · exact absurd ⟨h.1.symm, h.2.symm⟩ hkd
        · rfl
      rw [h0, mul_zero]
  have hu_span : u ∈ ℂ ∙ (1 : Square N ℂ) :=
    CenteredKernel.centeredLaplacian_ker_le_scalars hz hu_ker
  intro W hW
  have hfour_zero (k d : Fin N) (hne : k ≠ k₀ ∨ d ≠ 0) :
      CenteredKernel.centeredFourier hz W k d = 0 := by
    have hval : k.val ≠ N / 2 ∨ d ≠ 0 :=
      hne.imp_left fun hk hval => hk (Fin.ext hval)
    have hsym : CenteredKernel.centeredSymbol k d - μ ≠ 0 :=
      sub_ne_zero.mpr (hμ k d hval)
    have hev : CenteredKernel.centeredFourier hz
        (helmholtz ℂ (Whole.centeredLaplacian N ζ) μ W) k d = 0 := by
      rw [LinearMap.mem_ker.mp hW, map_zero, Matrix.zero_apply]
    have hcalc : CenteredKernel.centeredFourier hz
        (helmholtz ℂ (Whole.centeredLaplacian N ζ) μ W) k d =
        (CenteredKernel.centeredSymbol k d - μ) * CenteredKernel.centeredFourier hz W k d := by
      simp only [helmholtz_apply, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, CenteredKernel.centeredLaplacian_fourier hz]
      ring
    rw [hcalc] at hev
    exact (mul_eq_zero.mp hev).resolve_left hsym
  have hW_eq : W = (CenteredKernel.centeredFourier hz W k₀ 0) • u := by
    apply (CenteredKernel.centeredFourier hz).injective
    rw [map_smul]
    dsimp [u]
    rw [LinearEquiv.apply_symm_apply]
    ext k d
    by_cases hkd : k = k₀ ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      simp [Matrix.single]
    · have hor : k ≠ k₀ ∨ d ≠ 0 := by tauto
      have h0 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) k d = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with h
        · exact absurd ⟨h.1.symm, h.2.symm⟩ hkd
        · rfl
      rw [hfour_zero k d hor, Matrix.smul_apply, h0, smul_zero]
  rw [hW_eq]
  exact Submodule.smul_mem _ _ hu_span

/-- Every `μ : ℂ` with `μ.re ≤ 0` avoids all nonzero centered-symbol eigenvalues `a² + b² > 0`,
so `centeredLaplacian N ζ - μ • id` admits `InverseModScalars` unconditionally (covering both
`μ = 0` and all physical screening shifts `μ = -λ⁻² ≤ 0` for the positive Laplacian). -/
theorem centered_qg_exists_inverseModScalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (μ : ℂ) (hμ : μ.re ≤ 0) :
    ∃ inv_μ, Whole.InverseModScalars ℂ (helmholtz ℂ (Whole.centeredLaplacian N ζ) μ) inv_μ := by
  rw [helmholtz_exists_inverseModScalars_iff]
  refine centered_helmholtz_ker_le_scalars hz μ fun k d hkd heq => ?_
  let a : ℤ := (k.val : ℤ) - Nat.cast (N / 2)
  let b : ℤ := (ZMod.finEquiv N d).valMinAbs
  have hcast : CenteredKernel.centeredSymbol k d = ((a ^ 2 + b ^ 2 : ℤ) : ℂ) := by
    simp only [a, b, CenteredKernel.centeredSymbol, Int.cast_add, Int.cast_pow,
      Int.cast_sub, Int.cast_natCast]
  have hre : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) ≤ 0 := by
    have h1 : (CenteredKernel.centeredSymbol k d).re = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
      rw [hcast]
      exact Complex.intCast_re _
    linarith [congrArg Complex.re heq]
  have hle0 : a ^ 2 + b ^ 2 ≤ 0 := by exact_mod_cast hre
  have ha0 : a = 0 := by nlinarith [sq_nonneg b]
  have hb0 : b = 0 := by nlinarith [sq_nonneg a]
  have hk_eq : k.val = N / 2 := by
    have hv : (k.val : ℤ) = Nat.cast (N / 2) := sub_eq_zero.mp ha0
    exact_mod_cast hv
  have hd_eq : d = 0 :=
    (ZMod.finEquiv N).injective (by simpa only [map_zero] using (ZMod.valMinAbs_eq_zero _).mp hb0)
  exact hkd.elim (fun hk => hk hk_eq) (fun hd => hd hd_eq)

private theorem centeredLaplacian_one_zero {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    Whole.centeredLaplacian N ζ 1 = 0 := by
  let k₀ : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)⟩
  let u : Square N ℂ :=
    (CenteredKernel.centeredFourier hz).symm (Matrix.single k₀ (0 : Fin N) (1 : ℂ))
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) = 0 := by
      simpa [u] using congrArg (CenteredKernel.centeredFourier hz) h0
    have h11 := congrFun (congrFun h1 k₀) 0
    simp [Matrix.single] at h11
  have hu_ker : Whole.centeredLaplacian N ζ u = 0 := by
    apply (CenteredKernel.centeredFourier hz).injective
    rw [map_zero]
    ext k d
    rw [CenteredKernel.centeredLaplacian_fourier hz u k d]
    dsimp [u]
    rw [LinearEquiv.apply_symm_apply]
    by_cases hkd : k = k₀ ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      simp [CenteredKernel.centeredSymbol, k₀]
    · have h0 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) k d = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with h
        · exact absurd ⟨h.1.symm, h.2.symm⟩ hkd
        · rfl
      rw [h0, mul_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (CenteredKernel.centeredLaplacian_ker_le_scalars hz hu_ker)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hu_ne
    rw [← hc, hc0, zero_smul]
  have hone : (1 : Square N ℂ) = c⁻¹ • u := by
    rw [← hc, inv_smul_smul₀ hc_ne]
  rw [hone, map_smul, hu_ker, smul_zero]

private theorem centeredLaplacian_trace_zero {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (S : Square N ℂ) :
    Matrix.trace (Whole.centeredLaplacian N ζ S) = 0 := by
  have hζ₀ : ζ ≠ 0 := hz.ne_zero (NeZero.ne N)
  have hquot (i l : Fin N) : ζ ^ i.val / ζ ^ l.val = ζ ^ (i - l).val := by
    apply (div_eq_iff (pow_ne_zero _ hζ₀)).mpr
    rw [← pow_add]
    have hmod : ((i - l).val + l.val) % N = i.val := by
      rw [← Fin.val_add, sub_add_cancel]
    have hdiv := Nat.div_add_mod ((i - l).val + l.val) N
    rw [hmod] at hdiv
    rw [← hdiv, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  have hrow_sum (l : Fin N) :
      (∑ i : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ i.val / ζ ^ l.val)) = 0 := by
    have h00 : Whole.centeredLaplacian N ζ 1 0 0 = 0 := by
      rw [centeredLaplacian_one_zero hz, Matrix.zero_apply]
    have hexp : Whole.centeredLaplacian N ζ 1 0 0 =
        ∑ m : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ (0 - m).val) := by
      simp only [Whole.centeredLaplacian, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hb : ((ZMod.finEquiv N (0 - 0)).valMinAbs : ℂ) = 0 := by simp
      have h1m : (1 : Square N ℂ) m (m - (0 - 0)) = 1 := by
        rw [sub_self, sub_zero, Matrix.one_apply_eq]
      rw [hb, hquot 0 m, h1m, mul_one]
    calc
      (∑ i : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ i.val / ζ ^ l.val))
          = ∑ i : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ (i - l).val) :=
            Finset.sum_congr rfl fun i _ => by rw [hquot i l]
      _ = ∑ d : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ d.val) :=
            Fintype.sum_equiv (Equiv.subRight l) _ _ (fun _ => rfl)
      _ = ∑ m : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ (0 - m).val) :=
            Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ (fun d => by simp)
      _ = Whole.centeredLaplacian N ζ 1 0 0 := hexp.symm
      _ = 0 := h00
  change (∑ i : Fin N, Whole.centeredLaplacian N ζ S i i) = 0
  have hdiag (i : Fin N) :
      Whole.centeredLaplacian N ζ S i i =
        ∑ l : Fin N, Whole.centeredKernel N (N / 2) 0 (ζ ^ i.val / ζ ^ l.val) * S l l := by
    simp [Whole.centeredLaplacian]
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_mul, hrow_sum l, zero_mul]

/-- Unconditional QG-to-Euler restriction on the centered torus for every `N ≥ 1`, every
primitive `N`-th root `ζ`, and every `μ : ℂ` with `μ.re ≤ 0`. -/
theorem centered_qg_restricts_euler {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (μ : ℂ) (hμ : μ.re ≤ 0) :
    let Δ := Whole.centeredLaplacian N ζ
    ∃ inv inv_μ : Square N ℂ →ₗ[ℂ] Square N ℂ,
      Whole.InverseModScalars ℂ Δ inv ∧
      RightInverseModScalars ℂ Δ inv ∧
      Whole.InverseModScalars ℂ (helmholtz ℂ Δ μ) inv_μ ∧
      FieldRestriction ℂ (qgField ℂ Δ μ inv_μ) (Whole.zeitlinField ℂ Δ inv) := by
  dsimp only
  let Δ := Whole.centeredLaplacian N ζ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨inv, hleft, hright⟩ := exists_bothInverseModScalars_of_trace_zero hN Δ
    (centeredLaplacian_one_zero hz)
    (CenteredKernel.centeredLaplacian_ker_le_scalars hz)
    (centeredLaplacian_trace_zero hz)
  obtain ⟨inv_μ, hinv_μ⟩ := centered_qg_exists_inverseModScalars hz μ hμ
  exact ⟨inv, inv_μ, hleft, hright, hinv_μ, qg_restricts_euler Δ inv inv_μ μ hright hinv_μ⟩

/-- Unconditional `Whole.Hardness` and `RestrictsToMatMul` at half-side `⌊N / 2⌋` for
screened QG–Zeitlin on Zeitlin's centered torus Laplacian (`N ≥ 1`, `μ.re ≤ 0`). -/
theorem centered_qg_hardness (N : ℕ) [NeZero N] (μ : ℂ) (hμ : μ.re ≤ 0) :
    let Δ := Whole.centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv_μ : Square N ℂ →ₗ[ℂ] Square N ℂ,
      Whole.InverseModScalars ℂ (helmholtz ℂ Δ μ) inv_μ ∧
      RestrictsToMatMul ℂ (qgField ℂ Δ μ inv_μ) (N / 2) ∧
      Whole.Hardness ℂ (helmholtz ℂ Δ μ) inv_μ (N / 2) := by
  dsimp only
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let Δ := Whole.centeredLaplacian N ζ
  obtain ⟨inv_μ, hinv_μ⟩ :=
    centered_qg_exists_inverseModScalars (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) μ hμ
  obtain ⟨I, J, apart, ⟨H⟩⟩ := centered_torus_sideLift N
  exact ⟨inv_μ, hinv_μ,
    qg_restricts_matmul Δ inv_μ μ I J apart J.injective H hinv_μ,
    qg_hardness Δ inv_μ μ I J apart J.injective H hinv_μ⟩

/-- Non-resonant Helmholtz `InverseModScalars` discharge for the double-commutator torus
Laplacian `ZeitlinIntegrators.doubleCommTorusLaplacian N ζ`: whenever `μ : ℂ` avoids every
nonzero eigenvalue `doubleCommSymbol N ζ k d`, `doubleCommTorusLaplacian N ζ - μ • id` admits
a linear inverse modulo scalars. -/
theorem doubleComm_qg_exists_inverseModScalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (μ : ℂ)
    (hμ : ∀ k d : Fin N, (k.val ≠ N / 2 ∨ d ≠ 0) →
      ZeitlinIntegrators.doubleCommSymbol N ζ k d ≠ μ) :
    ∃ inv_μ, Whole.InverseModScalars ℂ
      (helmholtz ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) μ) inv_μ := by
  rw [helmholtz_exists_inverseModScalars_iff]
  let k₀ : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)⟩
  let u : Square N ℂ :=
    (ZeitlinIntegrators.centeredFourier hz).symm (Matrix.single k₀ (0 : Fin N) (1 : ℂ))
  have hu_ker : u ∈ LinearMap.ker (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) := by
    rw [LinearMap.mem_ker]
    apply (ZeitlinIntegrators.centeredFourier hz).injective
    rw [map_zero]
    ext k d
    rw [ZeitlinIntegrators.doubleCommTorus_fourier hz u k d]
    dsimp [u]
    rw [LinearEquiv.apply_symm_apply]
    by_cases hkd : k = k₀ ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      have hsym0 : ZeitlinIntegrators.doubleCommSymbol N ζ k₀ 0 = 0 := by
        simp [ZeitlinIntegrators.doubleCommSymbol, k₀,
          pow_ne_zero _ (hz.ne_zero (NeZero.ne N))]
        norm_num
      rw [hsym0, zero_mul]
    · have h0 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) k d = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with h
        · exact absurd ⟨h.1.symm, h.2.symm⟩ hkd
        · rfl
      rw [h0, mul_zero]
  have hu_span : u ∈ ℂ ∙ (1 : Square N ℂ) :=
    ZeitlinIntegrators.doubleCommTorus_ker_le_scalars hz hu_ker
  intro W hW
  have hfour_zero (k d : Fin N) (hne : k ≠ k₀ ∨ d ≠ 0) :
      ZeitlinIntegrators.centeredFourier hz W k d = 0 := by
    have hval : k.val ≠ N / 2 ∨ d ≠ 0 :=
      hne.imp_left fun hk hval => hk (Fin.ext hval)
    have hsym : ZeitlinIntegrators.doubleCommSymbol N ζ k d - μ ≠ 0 :=
      sub_ne_zero.mpr (hμ k d hval)
    have hev : ZeitlinIntegrators.centeredFourier hz
        (helmholtz ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) μ W) k d = 0 := by
      rw [LinearMap.mem_ker.mp hW, map_zero, Matrix.zero_apply]
    have hcalc : ZeitlinIntegrators.centeredFourier hz
        (helmholtz ℂ (ZeitlinIntegrators.doubleCommTorusLaplacian N ζ) μ W) k d =
        (ZeitlinIntegrators.doubleCommSymbol N ζ k d - μ) *
          ZeitlinIntegrators.centeredFourier hz W k d := by
      simp only [helmholtz_apply, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, ZeitlinIntegrators.doubleCommTorus_fourier hz]
      ring
    rw [hcalc] at hev
    exact (mul_eq_zero.mp hev).resolve_left hsym
  have hW_eq : W = (ZeitlinIntegrators.centeredFourier hz W k₀ 0) • u := by
    apply (ZeitlinIntegrators.centeredFourier hz).injective
    rw [map_smul]
    dsimp [u]
    rw [LinearEquiv.apply_symm_apply]
    ext k d
    by_cases hkd : k = k₀ ∧ d = 0
    · rcases hkd with ⟨rfl, rfl⟩
      simp [Matrix.single]
    · have hor : k ≠ k₀ ∨ d ≠ 0 := by tauto
      have h0 : (Matrix.single k₀ (0 : Fin N) (1 : ℂ) : Square N ℂ) k d = 0 := by
        simp only [Matrix.single, of_apply]
        split_ifs with h
        · exact absurd ⟨h.1.symm, h.2.symm⟩ hkd
        · rfl
      rw [hfour_zero k d hor, Matrix.smul_apply, h0, smul_zero]
  rw [hW_eq]
  exact Submodule.smul_mem _ _ hu_span

/-- Unconditional `Whole.Hardness` at odd size `N = 2 * m + 1` for Zeitlin's centered torus
Laplacian, discharging `InverseModScalars` on `Whole.odd_zeitlin_hardness` via
`CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem odd_centered_torus_hardness {m : ℕ} (ζ : ℂ) (hz : IsPrimitiveRoot ζ (2 * m + 1))
    (I J : Fin m ↪ Fin (2 * m + 1)) (apart : ∀ i j, I i ≠ J j) :
    ∃ inv, Whole.InverseModScalars ℂ (Whole.centeredLaplacian (2 * m + 1) ζ) inv ∧
      Whole.Hardness ℂ (Whole.centeredLaplacian (2 * m + 1) ζ) inv ((2 * m + 1) / 2) := by
  obtain ⟨inv, hinv⟩ := CenteredKernel.centeredLaplacian_exists_inverseModScalars hz
  exact ⟨inv, hinv, Whole.odd_zeitlin_hardness ζ hz I J apart inv hinv⟩

/-- Unconditional `Whole.Hardness` at even size `N = 2 * m` (`m ≥ 1`) for Zeitlin's centered
torus Laplacian, discharging `InverseModScalars` on `Whole.even_zeitlin_hardness` via
`CenteredKernel.centeredLaplacian_exists_inverseModScalars`. -/
theorem even_centered_torus_hardness {m : ℕ} [NeZero m] :
    let Δ := Whole.centeredLaplacian (2 * m) (Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ)))
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      Whole.Hardness ℂ Δ inv ((2 * m) / 2) := by
  dsimp only
  obtain ⟨inv, hinv⟩ := CenteredKernel.centeredLaplacian_exists_inverseModScalars
    (Complex.isPrimitiveRoot_exp (2 * m) (NeZero.ne (2 * m)))
  exact ⟨inv, hinv, Whole.even_zeitlin_hardness inv hinv⟩

/-- Unconditional `Whole.Hardness` at half-side `⌊N / 2⌋` for Zeitlin's centered torus
Laplacian at every positive size `N`, unifying `odd_centered_torus_hardness` and
`even_centered_torus_hardness`. -/
theorem centered_torus_hardness (N : ℕ) [NeZero N] :
    let Δ := Whole.centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      Whole.Hardness ℂ Δ inv (N / 2) := by
  dsimp only
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by simp [hm])⟩
    simpa using even_centered_torus_hardness (m := m)
  · let I := (Whole.firstHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    let J := (Whole.secondHalf m).trans (Fin.castLEEmb (by omega : 2 * m ≤ 2 * m + 1))
    exact odd_centered_torus_hardness _
      (Complex.isPrimitiveRoot_exp (2 * m + 1) (NeZero.ne (2 * m + 1))) I J
      (fun i j h => by
        have hh := congrArg Fin.val h
        change i.val = m + j.val at hh
        omega)

/-- Unconditional `Whole.Hardness` at odd size `N = 2 * m + 1` for the double-commutator torus
Laplacian, discharging `InverseModScalars` via
`ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars`. -/
theorem odd_doubleComm_torus_hardness {m : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 * m + 1)) :
    ∃ inv, Whole.InverseModScalars ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (2 * m + 1) ζ) inv ∧
      Whole.Hardness ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (2 * m + 1) ζ) inv ((2 * m + 1) / 2) :=
  ZeitlinIntegrators.doubleComm_torus_hardness hz

/-- Unconditional `Whole.Hardness` at even size `N = 2 * m` (`m ≥ 1`) for the double-commutator
torus Laplacian, discharging `InverseModScalars` via
`ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars`. -/
theorem even_doubleComm_torus_hardness {m : ℕ} [NeZero m] {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2 * m)) :
    ∃ inv, Whole.InverseModScalars ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (2 * m) ζ) inv ∧
      Whole.Hardness ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (2 * m) ζ) inv ((2 * m) / 2) :=
  ZeitlinIntegrators.doubleComm_torus_hardness hz

/-- Unconditional normal-form multiplicative cost bounds at half-side `⌊N / 2⌋` for 2D Zeitlin
MHD on Zeitlin's centered torus Laplacian at every positive size `N`. -/
theorem mhd_centered_torus_cost_bounds (N : ℕ) [NeZero N] :
    let Δ := Whole.centeredLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      Whole.separatedRank ℂ (N / 2) ≤ 2 * Whole.quadraticCount ℂ (mhdField ℂ Δ inv) ∧
      Whole.quadraticCount ℂ (mhdField ℂ Δ inv) ≤ 6 * Whole.separatedRank ℂ N := by
  dsimp only
  obtain ⟨inv, hinv, hres⟩ := mhd_centered_torus_restricts_matmul N
  exact ⟨inv, hinv, mhd_cost_bounds_of_restricts _ inv hres⟩

/-- Unconditional half-side (`⌊N / 2⌋`) matrix-multiplication restriction for 2D Zeitlin MHD
on the double-commutator torus Laplacian at every positive size `N` and every primitive `N`-th
root `ζ`, discharging `InverseModScalars` via
`ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars`. -/
theorem mhd_doubleComm_torus_restricts_matmul {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      RestrictsToMatMul ℂ (mhdField ℂ Δ inv) (N / 2) := by
  dsimp only
  let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
  obtain ⟨inv, hinv, hres, _, _⟩ := ZeitlinIntegrators.doubleComm_torus_hardness hz
  exact ⟨inv, hinv, (mhd_restricts_euler Δ inv).restrictsToMatMul hres⟩

/-- Unconditional normal-form multiplicative cost bounds at half-side `⌊N / 2⌋` for 2D Zeitlin
MHD on the double-commutator torus Laplacian at every positive size `N` and primitive root `ζ`. -/
theorem mhd_doubleComm_torus_cost_bounds {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    let Δ := ZeitlinIntegrators.doubleCommTorusLaplacian N ζ
    ∃ inv, Whole.InverseModScalars ℂ Δ inv ∧
      Whole.separatedRank ℂ (N / 2) ≤ 2 * Whole.quadraticCount ℂ (mhdField ℂ Δ inv) ∧
      Whole.quadraticCount ℂ (mhdField ℂ Δ inv) ≤ 6 * Whole.separatedRank ℂ N := by
  dsimp only
  obtain ⟨inv, hinv, hres⟩ := mhd_doubleComm_torus_restricts_matmul hz
  exact ⟨inv, hinv, mhd_cost_bounds_of_restricts _ inv hres⟩

/-- Unconditional dependent-family exponent `ω` transfer for Zeitlin's centered torus
Euler–Zeitlin family, discharging `InverseModScalars` at every positive size `N + 1` via
`centered_torus_hardness` and wiring `family_exponent_omega_over`. -/
theorem centered_torus_exponent_omega (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω)) :
    ∃ inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ,
      (∀ N : ℕ,
        Whole.InverseModScalars ℂ
          (Whole.centeredLaplacian (N + 1)
            (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
          (inv N)) ∧
      Tendsto (fun N : ℕ =>
          Real.log ((Whole.quadraticCount ℂ
            (Whole.zeitlinField ℂ
              (Whole.centeredLaplacian (N + 1)
                (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
              (inv N)) : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ω) := by
  let inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ :=
    fun N => (centered_torus_hardness (N + 1)).choose
  have hspec (N : ℕ) := (centered_torus_hardness (N + 1)).choose_spec
  let Q : ∀ N : ℕ, Square N ℂ → Square N ℂ
    | 0 => fun _ => 0
    | N + 1 => Whole.zeitlinField ℂ
        (Whole.centeredLaplacian (N + 1)
          (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
        (inv N)
  have htend : Tendsto
      (fun N : ℕ => Real.log ((Whole.quadraticCount ℂ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ω) := by
    refine family_exponent_omega_over ℂ Q 2 (by decide) ω exponent ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.2
  exact ⟨inv, fun N => (hspec N).1, htend.comp (tendsto_add_atTop_nat 1)⟩

/-- Unconditional dependent-family exponent `ω` transfer for the double-commutator torus
Euler–Zeitlin family, discharging `InverseModScalars` at every positive size `N + 1` via
`ZeitlinIntegrators.doubleComm_torus_hardness` and wiring `family_exponent_omega_over`. -/
theorem doubleComm_torus_exponent_omega
    (ζ : ℕ → ℂ) (hζ : ∀ N : ℕ, IsPrimitiveRoot (ζ N) (N + 1)) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω)) :
    ∃ inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ,
      (∀ N : ℕ,
        Whole.InverseModScalars ℂ
          (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N)) (inv N)) ∧
      Tendsto (fun N : ℕ =>
          Real.log ((Whole.quadraticCount ℂ
            (Whole.zeitlinField ℂ
              (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N))
              (inv N)) : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ω) := by
  let inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ :=
    fun N => (ZeitlinIntegrators.doubleComm_torus_hardness (hζ N)).choose
  have hspec (N : ℕ) := (ZeitlinIntegrators.doubleComm_torus_hardness (hζ N)).choose_spec
  let Q : ∀ N : ℕ, Square N ℂ → Square N ℂ
    | 0 => fun _ => 0
    | N + 1 => Whole.zeitlinField ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N)) (inv N)
  have htend : Tendsto
      (fun N : ℕ => Real.log ((Whole.quadraticCount ℂ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ω) := by
    refine family_exponent_omega_over ℂ Q 2 (by decide) ω exponent ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.2
  exact ⟨inv, fun N => (hspec N).1, htend.comp (tendsto_add_atTop_nat 1)⟩

/-- Unconditional dependent-family exponent `ω` transfer for 2D Zeitlin MHD on Zeitlin's
centered torus Laplacian. -/
theorem mhd_centered_torus_exponent_omega (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω)) :
    ∃ inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ,
      (∀ N : ℕ,
        Whole.InverseModScalars ℂ
          (Whole.centeredLaplacian (N + 1)
            (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
          (inv N)) ∧
      Tendsto (fun N : ℕ =>
          Real.log ((Whole.quadraticCount ℂ
            (mhdField ℂ
              (Whole.centeredLaplacian (N + 1)
                (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
              (inv N)) : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ω) := by
  let inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ :=
    fun N => (mhd_centered_torus_cost_bounds (N + 1)).choose
  have hspec (N : ℕ) := (mhd_centered_torus_cost_bounds (N + 1)).choose_spec
  let Q : ∀ N : ℕ, MHDState N ℂ → MHDState N ℂ
    | 0 => fun _ => 0
    | N + 1 => mhdField ℂ
        (Whole.centeredLaplacian (N + 1)
          (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
        (inv N)
  have htend : Tendsto
      (fun N : ℕ => Real.log ((Whole.quadraticCount ℂ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ω) := by
    refine family_exponent_omega_over ℂ Q 6 (by decide) ω exponent ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2
  exact ⟨inv, fun N => (hspec N).1, htend.comp (tendsto_add_atTop_nat 1)⟩

/-- Unconditional dependent-family exponent `ω` transfer for 2D Zeitlin MHD on the
double-commutator torus Laplacian. -/
theorem mhd_doubleComm_torus_exponent_omega
    (ζ : ℕ → ℂ) (hζ : ∀ N : ℕ, IsPrimitiveRoot (ζ N) (N + 1)) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω)) :
    ∃ inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ,
      (∀ N : ℕ,
        Whole.InverseModScalars ℂ
          (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N)) (inv N)) ∧
      Tendsto (fun N : ℕ =>
          Real.log ((Whole.quadraticCount ℂ
            (mhdField ℂ
              (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N))
              (inv N)) : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ω) := by
  let inv : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ :=
    fun N => (mhd_doubleComm_torus_cost_bounds (hζ N)).choose
  have hspec (N : ℕ) := (mhd_doubleComm_torus_cost_bounds (hζ N)).choose_spec
  let Q : ∀ N : ℕ, MHDState N ℂ → MHDState N ℂ
    | 0 => fun _ => 0
    | N + 1 => mhdField ℂ
        (ZeitlinIntegrators.doubleCommTorusLaplacian (N + 1) (ζ N)) (inv N)
  have htend : Tendsto
      (fun N : ℕ => Real.log ((Whole.quadraticCount ℂ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ω) := by
    refine family_exponent_omega_over ℂ Q 6 (by decide) ω exponent ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2
  exact ⟨inv, fun N => (hspec N).1, htend.comp (tendsto_add_atTop_nat 1)⟩

/-- Unconditional dependent-family exponent `ω` transfer for screened QG–Zeitlin on Zeitlin's
centered torus Laplacian for any screening sequence `μ : ℕ → ℂ` with `(μ N).re ≤ 0`. -/
theorem centered_qg_exponent_omega (μ : ℕ → ℂ) (hμ : ∀ N, (μ N).re ≤ 0) (ω : ℝ)
    (exponent : Tendsto
      (fun n : ℕ => Real.log ((Whole.separatedRank ℂ n : ℕ) : ℝ) / Real.log n) atTop (𝓝 ω)) :
    ∃ inv_μ : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ,
      (∀ N : ℕ,
        Whole.InverseModScalars ℂ
          (helmholtz ℂ
            (Whole.centeredLaplacian (N + 1)
              (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
            (μ N))
          (inv_μ N)) ∧
      Tendsto (fun N : ℕ =>
          Real.log ((Whole.quadraticCount ℂ
            (qgField ℂ
              (Whole.centeredLaplacian (N + 1)
                (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
              (μ N) (inv_μ N)) : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ω) := by
  let inv_μ : ∀ N : ℕ, Square (N + 1) ℂ →ₗ[ℂ] Square (N + 1) ℂ :=
    fun N => (centered_qg_hardness (N + 1) (μ N) (hμ N)).choose
  have hspec (N : ℕ) := (centered_qg_hardness (N + 1) (μ N) (hμ N)).choose_spec
  let Q : ∀ N : ℕ, Square N ℂ → Square N ℂ
    | 0 => fun _ => 0
    | N + 1 => qgField ℂ
        (Whole.centeredLaplacian (N + 1)
          (Complex.exp (2 * Real.pi * Complex.I / ((N + 1 : ℕ) : ℂ))))
        (μ N) (inv_μ N)
  have htend : Tendsto
      (fun N : ℕ => Real.log ((Whole.quadraticCount ℂ (Q N) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ω) := by
    refine family_exponent_omega_over ℂ Q 2 (by decide) ω exponent ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      cases N with
      | zero => omega
      | succ k => exact (hspec k).2.2.2.2
  exact ⟨inv_μ, fun N => (hspec N).1, htend.comp (tendsto_add_atTop_nat 1)⟩

end CenteredTorus

end Unification.BracketReductions

#print axioms Unification.BracketReductions.FieldRestriction.refl
#print axioms Unification.BracketReductions.FieldRestriction.trans
#print axioms Unification.BracketReductions.FieldRestriction.restrictsToMatMul
#print axioms Unification.BracketReductions.FieldRestriction.productForm
#print axioms Unification.BracketReductions.productForm_add
#print axioms Unification.BracketReductions.commutator_productForm
#print axioms Unification.BracketReductions.RestrictsToMatMul.separatedRank_le_two_mul_card
#print axioms Unification.BracketReductions.RestrictsToMatMul.separatedRank_le_quadraticCount
#print axioms Unification.BracketReductions.zeitlinField_restrictsToMatMul
#print axioms Unification.BracketReductions.family_exponent_omega_over
#print axioms Unification.BracketReductions.family_exponent_omega
#print axioms Unification.BracketReductions.zeitlin_family_exponent_omega
#print axioms Unification.BracketReductions.mhdField_trace_zero
#print axioms Unification.BracketReductions.mhdField_skewHermitian
#print axioms Unification.BracketReductions.mhd_zero_magnetic_slice
#print axioms Unification.BracketReductions.mhd_restricts_euler
#print axioms Unification.BracketReductions.mhd_restricts_matmul
#print axioms Unification.BracketReductions.mhd_induction_restricts_matmul
#print axioms Unification.BracketReductions.mhd_upper
#print axioms Unification.BracketReductions.mhd_cost_bounds_of_restricts
#print axioms Unification.BracketReductions.mhd_cost_bounds
#print axioms Unification.BracketReductions.mhd_exponent
#print axioms Unification.BracketReductions.helmholtz_apply
#print axioms Unification.BracketReductions.helmholtz_zero
#print axioms Unification.BracketReductions.qgField_eq_zeitlinField_helmholtz
#print axioms Unification.BracketReductions.qgField_zero
#print axioms Unification.BracketReductions.qg_zero_restricts_euler
#print axioms Unification.BracketReductions.qgStreamField_eq_euler
#print axioms Unification.BracketReductions.qgField_helmholtz_eq_zeitlinField
#print axioms Unification.BracketReductions.qgField_comp_helmholtz_inv
#print axioms Unification.BracketReductions.qg_restricts_euler
#print axioms Unification.BracketReductions.qg_sideLift_block
#print axioms Unification.BracketReductions.qg_restricts_matmul
#print axioms Unification.BracketReductions.qg_hardness
#print axioms Unification.BracketReductions.qg_exponent
#print axioms Unification.BracketReductions.helmholtz_exists_inverseModScalars_iff
#print axioms Unification.BracketReductions.exists_bothInverseModScalars_of_trace_zero
#print axioms Unification.BracketReductions.centered_torus_sideLift
#print axioms Unification.BracketReductions.mhd_centered_torus_restricts_matmul
#print axioms Unification.BracketReductions.centered_helmholtz_ker_le_scalars
#print axioms Unification.BracketReductions.centered_qg_exists_inverseModScalars
#print axioms Unification.BracketReductions.centeredLaplacian_one_zero
#print axioms Unification.BracketReductions.centeredLaplacian_trace_zero
#print axioms Unification.BracketReductions.centered_qg_restricts_euler
#print axioms Unification.BracketReductions.centered_qg_hardness
#print axioms Unification.BracketReductions.doubleComm_qg_exists_inverseModScalars
#print axioms Unification.BracketReductions.odd_centered_torus_hardness
#print axioms Unification.BracketReductions.even_centered_torus_hardness
#print axioms Unification.BracketReductions.centered_torus_hardness
#print axioms Unification.BracketReductions.odd_doubleComm_torus_hardness
#print axioms Unification.BracketReductions.even_doubleComm_torus_hardness
#print axioms Unification.BracketReductions.mhd_centered_torus_cost_bounds
#print axioms Unification.BracketReductions.mhd_doubleComm_torus_restricts_matmul
#print axioms Unification.BracketReductions.mhd_doubleComm_torus_cost_bounds
#print axioms Unification.BracketReductions.centered_torus_exponent_omega
#print axioms Unification.BracketReductions.doubleComm_torus_exponent_omega
#print axioms Unification.BracketReductions.mhd_centered_torus_exponent_omega
#print axioms Unification.BracketReductions.mhd_doubleComm_torus_exponent_omega
#print axioms Unification.BracketReductions.centered_qg_exponent_omega
