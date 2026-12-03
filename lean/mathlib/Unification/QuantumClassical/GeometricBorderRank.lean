import Unification.QuantumClassical.SpectralTensor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Choose

/-!
# Geometric border rank bounds asymptotic rank

Adapted from OpenAI's `lean/OAI/LinearAlgebra/SpectralBooks/` modules
`BorderRank`, `PowerClosure`, `RankGrowth`, `RankProfileHistogram`,
`RankProfiles`, `RankSpan`, `SpanDescent` and `BorderComparison` at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`. This port is licensed under
Apache-2.0 (see the adjacent LICENSE).

A finite family of joint histograms spans the powers of all tensors in the
rank locus. Polynomial equations extend this bound to its Zariski closure.
The polynomial factor in the resulting rank bound tends to one after taking roots.
-/

namespace Unification.QuantumClassical.Spectral

open Filter
open scoped BigOperators Topology

noncomputable section

section BorderRank

variable {F X Y Z : Type*} [Field F]

/-- The scalar extension of a tensor, entry by entry. -/
def toAlgebraicClosure (T : Tensor F X Y Z) : Tensor (AlgebraicClosure F) X Y Z :=
  fun x y z => algebraMap F (AlgebraicClosure F) (T x y z)

/-- Evaluate a polynomial in the tensor entries. -/
def tensorEval (T : Tensor F X Y Z) : MvPolynomial (X × Y × Z) F →+* F :=
  MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2)

/-- Membership in the Zariski closure of the rank-at-most-`r` locus after scalar extension. -/
def GeometricBorderRankAtMost (T : Tensor F X Y Z) (r : ℕ) : Prop :=
  ∀ p : MvPolynomial (X × Y × Z) (AlgebraicClosure F),
    (∀ S : Tensor (AlgebraicClosure F) X Y Z, S.RankAtMost r → tensorEval S p = 0) →
      tensorEval (toAlgebraicClosure T) p = 0

theorem geometricBorderRankAtMost_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : T.RankAtMost r) : GeometricBorderRankAtMost T r := by
  exact fun p hp => hp _ (h.map (algebraMap F (AlgebraicClosure F)))

variable [Fintype X] [Fintype Y]

private theorem exists_geometricBorderRankAtMost (T : Tensor F X Y Z) :
    ∃ r, GeometricBorderRankAtMost T r :=
  ⟨_, geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T)⟩

/-- The least rank whose locus has the scalar-extended tensor in its Zariski closure. -/
def geometricBorderRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_geometricBorderRankAtMost T)

theorem geometricBorderRankAtMost_geometricBorderRank (T : Tensor F X Y Z) :
    GeometricBorderRankAtMost T (geometricBorderRank T) := by
  classical
  exact Nat.find_spec (exists_geometricBorderRankAtMost T)

theorem geometricBorderRank_le_of_atMost {T : Tensor F X Y Z} {r : ℕ}
    (h : GeometricBorderRankAtMost T r) : geometricBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_geometricBorderRankAtMost T) h

end BorderRank

section Profiles

open scoped Classical

/-- Counts the positions bearing each pair of a summand index and a basis index. -/
noncomputable def rankProfileHistogram {n r : ℕ} {X : Type*}
    (s : Fin n → Fin r) (x : Fin n → X) (p : Fin r × X) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun k => (s k, x k) = p).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le Finset.univ (fun k => (s k, x k) = p)

/-- The monomial with exponent vector given by the joint histogram. -/
def rankProfileWeight {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (a : Fin r × X → Fin (n + 1)) : F :=
  ∏ p, L p.1 p.2 ^ (a p : ℕ)

/-- Grouping the factors in a tensor-power term by their pair of indices gives its weight. -/
theorem rankProfileWeight_histogram {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (s : Fin n → Fin r) (x : Fin n → X) :
    rankProfileWeight L (rankProfileHistogram s x) = ∏ k, L (s k) (x k) := by
  classical
  simpa only [rankProfileWeight, rankProfileHistogram, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ (fun k => (s k, x k)) (fun p => L p.1 p.2)

variable {F X Y Z : Type*} [Field F] {r n : ℕ}

/-- Joint multiplicities of a rank summand and a letter in a word of length `n`. -/
abbrev RankProfile (r n : ℕ) (X : Type*) := Fin r × X → Fin (n + 1)

/-- One local histogram at each site of a three-tensor. -/
abbrev TripleRankProfile (r n : ℕ) (X Y Z : Type*) :=
  RankProfile r n X × RankProfile r n Y × RankProfile r n Z

/-- An indicator vector for words of a prescribed joint histogram with `s`. -/
def rankProfileIndicator (s : Fin n → Fin r) (a : RankProfile r n X) (x : Fin n → X) : F := by
  classical
  exact if rankProfileHistogram s x = a then 1 else 0

/-- The tensor counting all rank-summand words with the given three site histograms. -/
def rankProfileTensor (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    Tensor F (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∑ s : Fin n → Fin r, Tensor.rankOne
    (rankProfileIndicator s a) (rankProfileIndicator s b) (rankProfileIndicator s c) x y z

theorem rankProfileTensor_rankAtMost (a : RankProfile r n X) (b : RankProfile r n Y)
    (c : RankProfile r n Z) : Tensor.RankAtMost (rankProfileTensor (F := F) a b c) (r ^ n) := by
  unfold rankProfileTensor
  simpa only [rankProfileTensor, Fintype.card_pi_const, Fintype.card_fin] using Tensor.rankAtMost_sum_rankOne
    (fun s => rankProfileIndicator (F := F) s a) (fun s => rankProfileIndicator s b)
    (fun s => rankProfileIndicator s c)

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- The expansion of a rank formula as a linear combination of the profile tensors. -/
theorem power_eq_sum_rankProfileTensors (n : ℕ) (L : Fin r → X → F) (M : Fin r → Y → F)
    (N : Fin r → Z → F) :
    Tensor.power (fun x y z => ∑ i, Tensor.rankOne (L i) (M i) (N i) x y z) n =
      ∑ p : TripleRankProfile r n X Y Z,
        (rankProfileWeight L p.1 * rankProfileWeight M p.2.1 * rankProfileWeight N p.2.2) •
          rankProfileTensor p.1 p.2.1 p.2.2 := by
  classical
  funext x y z
  simp only [Tensor.power, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rankProfileTensor, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (p : TripleRankProfile r n X Y Z) (s : Fin n → Fin r) => _)]
  apply Finset.sum_congr rfl
  intro s _
  let p : TripleRankProfile r n X Y Z :=
    (rankProfileHistogram s x, rankProfileHistogram s y, rankProfileHistogram s z)
  rw [Finset.sum_eq_single p]
  · simp [p, rankProfileWeight_histogram, Tensor.rankOne, rankProfileIndicator,
      Finset.prod_mul_distrib]
  · rintro ⟨a, b, c⟩ _ hne
    by_cases ha : rankProfileHistogram s x = a <;> by_cases hb : rankProfileHistogram s y = b
    · have hc : rankProfileHistogram s z ≠ c := fun hc => hne (by simp [p, ha, hb, hc])
      simp [Tensor.rankOne, rankProfileIndicator, hc]
    all_goals simp [Tensor.rankOne, rankProfileIndicator, *]
  · simp

/-- Powers of all tensors of rank at most `r` lie in the same profile span. -/
theorem power_mem_span_rankProfileTensors {U : Tensor F X Y Z} {r : ℕ}
    (hU : Tensor.RankAtMost U r) (n : ℕ) : Tensor.power U n ∈ Submodule.span F
      (Set.range (fun p : TripleRankProfile r n X Y Z =>
        rankProfileTensor (F := F) p.1 p.2.1 p.2.2)) := by
  classical
  rcases hU with ⟨L, M, N, rfl⟩
  rw [power_eq_sum_rankProfileTensors]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

end Profiles

/-- A linear combination of a finite family of tensors of rank at most
`s` has rank at most `s` times the size of the family. -/
theorem rankAtMost_of_mem_span {F X Y Z I : Type*} [CommSemiring F] [Fintype I]
    (W : I → Tensor F X Y Z) {s : ℕ} (hW : ∀ i, (W i).RankAtMost s)
    {T : Tensor F X Y Z} (hT : T ∈ Submodule.span F (Set.range W)) :
    T.RankAtMost (Fintype.card I * s) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hT
  choose a b c h using fun i => (hW i).scale (d i)
  let A (p : I × Fin s) := a p.1 p.2
  let B (p : I × Fin s) := b p.1 p.2
  let C (p : I × Fin s) := c p.1 p.2
  have heq : ∑ i, d i • W i = fun x y z =>
      ∑ p, Tensor.rankOne (A p) (B p) (C p) x y z := by
    funext x y z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun (congrFun (h i) x) y) z)
  rw [heq]
  simpa using Tensor.rankAtMost_sum_rankOne A B C

section Closure

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

private theorem power_dual_is_polynomial (n : ℕ)
    (f : Module.Dual K (Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))) :
    ∃ p : MvPolynomial (X × Y × Z) K, ∀ S : Tensor K X Y Z,
      tensorEval S p = f (Tensor.power S n) := by
  classical
  let e (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
      Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
    fun x' y' z' => if x = x' ∧ y = y' ∧ z = z' then 1 else 0
  refine ⟨∑ x, ∑ y, ∑ z, MvPolynomial.C (f (e x y z)) *
    ∏ i : Fin n, MvPolynomial.X (x i, y i, z i), ?_⟩
  intro S
  have he : Tensor.power S n =
      ∑ x, ∑ y, ∑ z, (Tensor.power S n x y z) • e x y z := by
    funext x' y' z'
    simp [e, Finset.sum_apply, Pi.smul_apply, ite_and]
  rw [he]
  simp [tensorEval, Tensor.power, mul_comm]

/-- A linear span containing all powers of tensors of rank at most `r`
contains the powers of tensors in the Zariski closure of that rank locus. -/
theorem power_mem_span_of_closure {ι : Type*} {r n : ℕ} {T : Tensor K X Y Z}
    (hT : ∀ p : MvPolynomial (X × Y × Z) K,
      (∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0) → tensorEval T p = 0)
    (W : ι → Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hW : ∀ S : Tensor K X Y Z, S.RankAtMost r →
      Tensor.power S n ∈ Submodule.span K (Set.range W)) :
    Tensor.power T n ∈ Submodule.span K (Set.range W) := by
  by_contra hn
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, hp⟩ := power_dual_is_polynomial n f
  apply hf
  rw [← hp]
  apply hT
  intro S hS
  rw [hp, ← Submodule.mem_bot K, ← hker]
  exact ⟨_, hW S hS, rfl⟩

end Closure

section Descent

variable {F X Y Z I : Type*} [Field F] [Fintype I]

/-- A linear dependence expressing a ground tensor in the span of ground
tensors descends from the algebraic closure. -/
theorem mem_span_of_toAlgebraicClosure_mem_span (T : Tensor F X Y Z)
    (W : I → Tensor F X Y Z)
    (h : toAlgebraicClosure T ∈
      Submodule.span (AlgebraicClosure F) (Set.range (fun i => toAlgebraicClosure (W i)))) :
    T ∈ Submodule.span F (Set.range W) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (AlgebraicClosure F)).injective)
  have retract (t : F) : l (algebraMap F (AlgebraicClosure F) t) = t :=
    LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun i => l (a i), ?_⟩
  funext x y z
  have ha' := congrArg (fun S : Tensor (AlgebraicClosure F) X Y Z => S x y z) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toAlgebraicClosure] at ha' ⊢
  obtain he := congrArg l ha'
  rw [map_sum, retract] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a i), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end Descent

section Growth

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- A polynomial overhead in a uniform tensor-power algorithm disappears
on taking the asymptotic rank. -/
theorem asymptoticRank_le_of_polynomial_power_bound (T : Tensor F X Y Z) (r D : ℕ)
    (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ (n + 1)^D * r^n) :
    asymptoticRank T ≤ r := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) / n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add D 1 (-1) zero_ne_one).comp hbase
  have hlim := hpoly.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply ge_of_tendsto hlim
  have hbounded : BddBelow (Set.range fun n : ℕ =>
      (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcast : (tensorRank (Tensor.power T n) : ℝ) ≤ ((n : ℝ) + 1)^D * (r : ℝ)^n := by
    exact_mod_cast h n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  calc
    asymptoticRank T ≤
        (tensorRank (Tensor.power T (m + 1)) : ℝ) ^ ((m + 1 : ℝ)⁻¹) :=
      ciInf_le hbounded m
    _ ≤ (((m + 1 : ℝ) + 1)^D * (r : ℝ)^(m + 1)) ^ (m + 1 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by simpa [Nat.cast_succ] using hcast) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_succ m,
        Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m),
        ← Real.rpow_natCast_mul (by positivity), div_eq_mul_inv]

end Growth

section Comparison

variable {F X Y Z : Type*} [Field F]

private theorem scalarExtension_rankProfileTensor {n r : ℕ}
    (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    toAlgebraicClosure (rankProfileTensor (F := F) a b c) =
      rankProfileTensor (F := AlgebraicClosure F) a b c := by
  classical
  funext x y z
  simp [toAlgebraicClosure, rankProfileTensor, Tensor.rankOne, rankProfileIndicator,
    apply_ite (algebraMap F (AlgebraicClosure F))]

private theorem scalarExtension_power (T : Tensor F X Y Z) (n : ℕ) :
    toAlgebraicClosure (Tensor.power T n) = Tensor.power (toAlgebraicClosure T) n := by
  funext x y z
  simp [toAlgebraicClosure, Tensor.power]

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Uniform rank bound for powers of a tensor in the geometric rank-`r` closure. -/
theorem tensorRank_power_le_of_geometricBorderRankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (hT : GeometricBorderRankAtMost T r) (n : ℕ) :
    tensorRank (Tensor.power T n) ≤
      (n + 1) ^ (r * Fintype.card X + r * Fintype.card Y + r * Fintype.card Z) * r ^ n := by
  classical
  let W := fun p : TripleRankProfile r n X Y Z => rankProfileTensor (F := F) p.1 p.2.1 p.2.2
  have hW : Tensor.power T n ∈ Submodule.span F (Set.range W) := by
    apply mem_span_of_toAlgebraicClosure_mem_span
    simp only [W, scalarExtension_power, scalarExtension_rankProfileTensor]
    exact power_mem_span_of_closure hT _ (fun _ hS => power_mem_span_rankProfileTensors hS n)
  have hbound := tensorRank_le_of_rankAtMost (rankAtMost_of_mem_span W
    (fun p => rankProfileTensor_rankAtMost p.1 p.2.1 p.2.2) hW)
  simpa only [TripleRankProfile, RankProfile, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add, Nat.mul_assoc] using hbound

/-- The middle inequality of the paper's rank comparison, including finite ground fields. -/
theorem asymptoticRank_le_geometricBorderRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ geometricBorderRank T :=
  asymptoticRank_le_of_polynomial_power_bound T (geometricBorderRank T) _
    (tensorRank_power_le_of_geometricBorderRankAtMost (geometricBorderRankAtMost_geometricBorderRank T))

end Comparison

end

end Unification.QuantumClassical.Spectral
