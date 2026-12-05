module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Coprime.Lemmas

/-! The algebraic steps for replacing independent columns by order differences. -/

public section

namespace PulseBridge

open scoped BigOperators InnerProductSpace

/-- A commutator difference is a difference of the two orders on a common translate. -/
theorem commutator_column {K G V : Type*} [Semiring K] [Group G] [AddCommGroup V]
    [Module K V] (ρ : Representation K G V) (g h : G) (y : V) :
    (1 - ρ (g * h * (h * g)⁻¹)) y = (ρ (h * g) - ρ (g * h)) (ρ (h * g)⁻¹ y) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, ρ.self_inv_apply]
  rw [map_mul ρ (g * h) (h * g)⁻¹, Module.End.mul_apply]

/-- Norm preservation and a trivial common fixed space imply injectivity of
`2 - ρ a - ρ b`. The argument works in any complex inner-product space. -/
theorem two_gen_kernel_trivial {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (a b : G)
    (ha : ∀ x : V, ‖ρ a x‖ = ‖x‖) (hb : ∀ x : V, ‖ρ b x‖ = ‖x‖)
    (hfixed : ∀ x : V, ρ a x = x → ρ b x = x → x = 0) :
    Function.Injective ⇑(2 - ρ a - ρ b : Module.End ℂ V) := by
  have energy (x : V) :
      2 * (⟪x, (2 - ρ a - ρ b) x⟫_ℂ).re = ‖x - ρ a x‖ ^ 2 + ‖x - ρ b x‖ ^ 2 := by
    simp only [LinearMap.sub_apply, Module.End.ofNat_apply, two_nsmul, inner_sub_right,
      inner_add_right, Complex.sub_re, Complex.add_re]
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), ha, hb,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [RCLike.re_eq_complex_re]
    ring
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  have h := energy x
  rw [hx, inner_zero_right, Complex.zero_re, mul_zero] at h
  obtain ⟨hxa, hxb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  exact hfixed x
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxa))).symm
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxb))).symm

/-- From an independent family of pairwise sums one can choose one summand
at each index and retain linear independence. -/
theorem exists_choice_linearIndependent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {v u w : Fin n → V} (hv : LinearIndependent K v)
    (hsplit : ∀ i, v i = u i + w i) :
    ∃ c : Fin n → Bool, LinearIndependent K (fun i => if c i then u i else w i) := by
  classical
  obtain ⟨coords, hcoords⟩ :=
    (Finsupp.linearCombination K v).exists_leftInverse_of_injective
      (linearIndependent_iff_ker.mp hv)
  let basis : Module.Basis (Fin n) K (Fin n →₀ K) := Finsupp.basisSingleOne
  let det := basis.det.compLinearMap coords
  have hcoord (i : Fin n) : coords (v i) = basis i := by
    change coords (v i) = Finsupp.single i 1
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using LinearMap.congr_fun hcoords (Finsupp.single i 1)
  have hdet : det v ≠ 0 := by
    rw [show det v = basis.det basis from
      congrArg basis.det (funext hcoord), basis.det_self]
    exact one_ne_zero
  rw [show v = u + w from funext hsplit, det.map_add_univ] at hdet
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hchoice : (fun i => if decide (i ∈ s) then u i else w i) = s.piecewise u w := by
    funext i
    simp [Finset.piecewise]
  refine ⟨fun i => decide (i ∈ s), hchoice.symm ▸ ?_⟩
  by_contra hdep
  exact hs (det.map_linearDependent _ hdep)

/-- With a trivial common fixed space, one of the two difference operators
can be chosen separately at each column while retaining independence. -/
theorem order_columns_full_rank {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (a b : G)
    (ha : ∀ x : V, ‖ρ a x‖ = ‖x‖) (hb : ∀ x : V, ‖ρ b x‖ = ‖x‖)
    (hfixed : ∀ x : V, ρ a x = x → ρ b x = x → x = 0)
    {n : ℕ} {y : Fin n → V} (hy : LinearIndependent ℂ y) :
    ∃ c : Fin n → Bool,
      LinearIndependent ℂ (fun i => if c i then (1 - ρ a) (y i) else (1 - ρ b) (y i)) := by
  have hF : LinearIndependent ℂ (fun i => (2 - ρ a - ρ b) (y i)) :=
    hy.map_injOn _ (two_gen_kernel_trivial ρ a b ha hb hfixed).injOn
  refine exists_choice_linearIndependent hF fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.ofNat_apply, two_nsmul]
  abel

/-- If two finite subgroup averages of coprime orders vanish on `y`, then `y`
belongs to the integer span of its orbit differences. -/
theorem bezout_span {K G V : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup V]
    [Module K V] (ρ : Representation K G V) (y : V)
    (U₁ U₂ : Subgroup G) [Fintype U₁] [Fintype U₂]
    (hcoprime : Nat.Coprime (Fintype.card U₁) (Fintype.card U₂))
    (h₁ : (Fintype.card U₁ : K)⁻¹ • (∑ u : U₁, ρ (u : G) y) = 0)
    (h₂ : (Fintype.card U₂ : K)⁻¹ • (∑ u : U₂, ρ (u : G) y) = 0) :
    y ∈ Submodule.span ℤ (Set.range fun u : G => (1 - ρ u) y) := by
  let S := Submodule.span ℤ (Set.range fun u : G => (1 - ρ u) y)
  have card_smul_mem (U : Subgroup G) [Fintype U]
      (havg : (Fintype.card U : K)⁻¹ • (∑ u : U, ρ (u : G) y) = 0) :
      (Fintype.card U : ℤ) • y ∈ S := by
    have hcard : (Fintype.card U : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum := (smul_eq_zero.mp havg).resolve_left (inv_ne_zero hcard)
    have hdiff : (∑ u : U, (1 - ρ (u : G)) y) ∈ S :=
      Submodule.sum_mem S fun u _ => Submodule.subset_span (Set.mem_range_self (u : G))
    simpa only [LinearMap.sub_apply, Module.End.one_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hsum, sub_zero, natCast_zsmul] using hdiff
  obtain ⟨r, s, hrs⟩ := hcoprime.isCoprime
  have hmem := S.add_mem (S.smul_mem r (card_smul_mem U₁ h₁))
    (S.smul_mem s (card_smul_mem U₂ h₂))
  rwa [← mul_smul, ← mul_smul, ← add_smul, hrs, one_smul] at hmem

end PulseBridge
