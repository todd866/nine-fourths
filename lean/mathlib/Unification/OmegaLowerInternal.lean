import Unification.OmegaUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# Reducing the real rank floor to prime fields

Every strict upper bound on the real exponent holds over all sufficiently
large prime fields. The real rank floor follows conditionally from a prime-field lower bound.

`PrimeFieldLower` asks for arbitrarily large primes with exponent at least
τ for each τ below 9/4. The last section proves the numerical obstruction
to a smaller exponent, conditional on three estimates for one size predicate.
-/

namespace Unification.OmegaLowerInternal

open Vendor.PaperLib.PiTensorProduct
open OmegaUpper RootNineFourths Whole

open PrimeSpectrum in
/-- A finitely generated subring of the reals maps to a finite extension of
each sufficiently large prime field. The exceptional primes can depend on the ring. -/
private theorem residueFields (A : Subalgebra ℤ ℝ) [Algebra.FiniteType ℤ A] :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
      ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (_ : Module.Finite (ZMod p) K),
        Nonempty (A →+* K) := by
  have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  -- The subring is torsion-free over ℤ, hence flat. Its spectrum has open image.
  have ho := (isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := ℤ) (S := A)).isOpen_range
  let q : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hsub⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_range_self q) ho
  have ha0 : a ≠ 0 := fun h => (mem_basicOpen a _).mp ha (h ▸ Ideal.zero_mem _)
  refine ⟨a.natAbs, fun p hp hlarge => ?_⟩
  let x : PrimeSpectrum ℤ := ⟨RingHom.ker (Int.castRingHom (ZMod p)), RingHom.ker_isPrime _⟩
  have hx : x ∈ basicOpen a := by
    rw [mem_basicOpen]
    intro h
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    rw [Int.natAbs_natCast] at hd
    exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hd)
  obtain ⟨y, hy⟩ := hsub hx
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
  let := Ideal.Quotient.field m
  have hmem : (p : ℤ) ∈ (comap (algebraMap ℤ A) y).asIdeal := by
    rw [hy]
    change ((p : ℤ) : ZMod p) = 0
    simp
  have hzero : (p : A ⧸ m) = 0 := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (show algebraMap ℤ A (p : ℤ) ∈
      y.asIdeal from hmem))
    simpa using he
  let : CharP (A ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hzero
  let := ZMod.algebra (A ⧸ m) p
  have : Algebra.FiniteType (ZMod p) (A ⧸ m) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  exact ⟨A ⧸ m, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing (ZMod p) _, ⟨Ideal.Quotient.mk m⟩⟩

/-- At any fixed side, the rank over some finite extension of each sufficiently
large prime field is at most the real rank. The extension may depend on the side and prime. -/
theorem specializeRank (n : ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
      ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (_ : Module.Finite (ZMod p) K),
        separatedRank K n ≤ separatedRank ℝ n := by
  let r := separatedRank ℝ n
  obtain ⟨u, v, w, h⟩ := (triRank_le_iff ℝ).mp
    (show triRank ℝ (matMulTensor ℝ n n n) ≤ r from
      (triRank_matMulTensor_eq_separatedRank ℝ n).le)
  let entries (f : Fin r → Fin n × Fin n → ℝ) := Set.range (Function.uncurry f)
  let s := entries u ∪ entries v ∪ entries w
  have hs : s.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let A := Algebra.adjoin ℤ s
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite hs
  let U (i : Fin r) (x : Fin n × Fin n) : A :=
    ⟨u i x, Algebra.subset_adjoin (show u i x ∈ s from .inl (.inl ⟨(i, x), rfl⟩))⟩
  let V (i : Fin r) (x : Fin n × Fin n) : A :=
    ⟨v i x, Algebra.subset_adjoin (show v i x ∈ s from .inl (.inr ⟨(i, x), rfl⟩))⟩
  let W (i : Fin r) (x : Fin n × Fin n) : A :=
    ⟨w i x, Algebra.subset_adjoin (show w i x ∈ s from .inr ⟨(i, x), rfl⟩)⟩
  obtain ⟨N, hN⟩ := residueFields A
  refine ⟨N, fun p hp hlarge => ?_⟩
  obtain ⟨K, _, _, _, ⟨f⟩⟩ := hN p hlarge
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← triRank_matMulTensor_eq_separatedRank K]
  refine (triRank_le_iff K).mpr ⟨fun i x => f (U i x), fun i y => f (V i y),
    fun i z => f (W i z), fun x y z => ?_⟩
  have eq : matMulTensor A n n n (x, y, z) = ∑ i, U i x * V i y * W i z := by
    apply (show Function.Injective A.val from Subtype.val_injective)
    simp only [matMulTensor, apply_ite A.val, map_one, map_zero, map_sum, map_mul]
    exact h x y z
  simpa only [matMulTensor, apply_ite f, map_one, map_zero, map_sum, map_mul] using congrArg f eq

/-- Restricting scalars from a degree `d` extension costs at most `d²`
products per channel, independently of the matrix side. -/
theorem separatedRank_restrictScalars (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] (n : ℕ) :
    separatedRank F n ≤ separatedRank K n * Module.finrank F K ^ 2 := by
  let r := separatedRank K n
  let d := Module.finrank F K
  let b := Module.finBasis F K
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  obtain ⟨u, v, w, h⟩ := (triRank_le_iff K).mp
    (show triRank K (matMulTensor K n n n) ≤ r from
      (triRank_matMulTensor_eq_separatedRank K n).le)
  let e : Fin (r * d ^ 2) ≃ Fin r × Fin d × Fin d :=
    (Fintype.equivFinOfCardEq (by simp [sq])).symm
  rw [← triRank_matMulTensor_eq_separatedRank F]
  refine (triRank_le_iff F).mpr ⟨fun t x => b.repr (u (e t).1 x) (e t).2.1,
    fun t y => b.repr (v (e t).1 y) (e t).2.2,
    fun t z => π (b (e t).2.1 * b (e t).2.2 * w (e t).1 z), fun x y z => ?_⟩
  let term (t : Fin r × Fin d × Fin d) :=
    b.repr (u t.1 x) t.2.1 * b.repr (v t.1 y) t.2.2 * π (b t.2.1 * b t.2.2 * w t.1 z)
  change _ = ∑ t, term (e t)
  rw [e.sum_comp term, Fintype.sum_prod_type]
  have hproj : matMulTensor F n n n (x, y, z) = π (matMulTensor K n n n (x, y, z)) := by
    simp only [matMulTensor, apply_ite π, hπ, map_zero]
  rw [hproj, h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    rw [← b.sum_repr (u i x), ← b.sum_repr (v i y)]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, term, mul_assoc, mul_left_comm]
  rfl

/-- The base field's exponent is at most that of any finite extension. -/
theorem separatedOmega_le_of_finite_extension (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] : separatedOmega F ≤ separatedOmega K := by
  rw [← matMulExp_eq_separatedOmega F, ← matMulExp_eq_separatedOmega K,
    ← admissibleRankExponent_iff_matMulExp_le]
  intro ε hε
  obtain ⟨C, hC, hbound⟩ :=
    (admissibleRankExponent_iff_matMulExp_le K _).mpr le_rfl ε hε
  have hd : 0 < Module.finrank F K := Module.finrank_pos
  refine ⟨C * (Module.finrank F K : ℝ) ^ 2, by positivity, fun n hn => ?_⟩
  calc
    (separatedRank F n : ℝ) ≤ (separatedRank K n : ℝ) * (Module.finrank F K : ℝ) ^ 2 := by
      exact_mod_cast separatedRank_restrictScalars F K n
    _ ≤ C * (n : ℝ) ^ (matMulExp K + ε) * (Module.finrank F K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound n hn) (sq_nonneg _)
    _ = _ := by ring

/-- Every strict upper bound on the real exponent holds over all sufficiently
large prime fields. The threshold can depend on the strict upper bound. -/
theorem primeField_saving {τ : ℝ} (h : separatedOmega ℝ < τ) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p → separatedOmega (ZMod p) < τ := by
  rw [← matMulExp_eq_separatedOmega] at h
  obtain ⟨⟨n, hn⟩, hlog⟩ : ∃ q : {q : ℕ // 2 ≤ q},
      Real.logb (q.val : ℝ) (triRank ℝ (matMulTensor ℝ q.val q.val q.val) : ℝ) < τ := by
    by_contra! hall
    exact h.not_ge (le_ciInf hall)
  rw [triRank_matMulTensor_eq_separatedRank] at hlog
  obtain ⟨N, hN⟩ := specializeRank n
  refine ⟨N, fun p hp hlarge => ?_⟩
  obtain ⟨K, _, _, _, hr⟩ := hN p hlarge
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < (separatedRank ℝ n : ℝ) :=
    lt_of_lt_of_le (by linarith : 0 < (n : ℝ)) (Nat.cast_le.mpr (separated_side_le_rank ℝ n))
  apply lt_of_le_of_lt (separatedOmega_le_of_finite_extension (ZMod p) K)
  exact lt_of_le_of_lt ((Real.le_logb_iff_rpow_le hn' hpos).mpr
    ((rpow_separatedOmega_le_separatedRank K (by omega : 1 ≤ n)).trans
      (Nat.cast_le.mpr hr))) hlog

/-- The remaining hypothesis only asks for arbitrarily large primes at each
strictly smaller exponent. Neither a uniform rate nor attainment is required. -/
def PrimeFieldLower : Prop :=
  ∀ τ : ℝ, τ < (9 : ℝ) / 4 → ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ τ ≤ separatedOmega (ZMod p)

/-- The exponent lower bound over every finite field suffices for the
prime-field hypothesis. -/
theorem primeFieldLower_of_finite_fields
    (lower : ∀ (K : Type) [Field K] [Fintype K], (9 : ℝ) / 4 ≤ separatedOmega K) :
    PrimeFieldLower := by
  intro τ hτ N
  obtain ⟨p, hn, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, hn, hτ.le.trans (lower (ZMod p))⟩

/-- Conditional equality using the prime-field lower hypothesis and the real upper bound. -/
theorem separatedOmega_eq_nine_fourths (lower : PrimeFieldLower) :
    separatedOmega ℝ = (9 : ℝ) / 4 := by
  refine le_antisymm (separatedOmega_le_nine_fourths ℝ) ?_
  by_contra! saving
  obtain ⟨τ, hτ, ht⟩ := exists_between saving
  obtain ⟨N, hN⟩ := primeField_saving hτ
  obtain ⟨p, hp, hn, hle⟩ := lower τ ht N
  have : Fact p.Prime := ⟨hp⟩
  exact (hN p hn).not_ge hle

/-- Conditional unit-constant floor, including side one. -/
theorem separatedRank_ge_nine_fourths (lower : PrimeFieldLower) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (separatedRank ℝ n : ℝ) := by
  rw [← separatedOmega_eq_nine_fourths lower]
  exact rpow_separatedOmega_le_separatedRank ℝ hn

/-- Conditional witness for the spine's rank premise with constant one and threshold two. -/
def externalOmegaNineFourths (lower : PrimeFieldLower) : ExternalOmegaNineFourths :=
  ExternalOmegaNineFourths.of_unit fun _ hn => separatedRank_ge_nine_fourths lower (by omega)

namespace Lists

open Filter

/-- Bit count of a list of `2^w` words of length `2w`. -/
def bits (w : ℕ) := 2 * w * 2 ^ w

/-- One copy has a realization of size at most a constant times the bit
count times the squared width, for all sufficiently large widths. -/
def Seed (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ w : ℕ in atTop, ∃ m, P w 1 m ∧ (m : ℝ) ≤ C * bits w * (w : ℝ) ^ 2

/-- The lower estimate must hold for joint realizations up to the bit count. -/
def Hard (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t m, 1 ≤ t → t ≤ bits w → P w t m →
    (t : ℝ) * bits w * (w : ℝ) ^ σ < 3 * m

/-- A single compression step, with a bound on both replication and input size. -/
def Compress (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ w : ℕ in atTop, ∀ t m, 1 ≤ t → P w t m → (m : ℝ) ≤ (bits w : ℝ) ^ (21 / 20 : ℝ) →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (bits w : ℝ) ^ δ ∧ P w (t * d) m' ∧
        let h : ℝ := Nat.clog 2 (bits w)
        (m' : ℝ) ≤ d * (m * h ^ (-γ) + t * (bits w : ℝ) * h ^ η)

private theorem width_bounds :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ w ≤ Nat.clog 2 (bits w) ∧
      Nat.clog 2 (bits w) ≤ w ^ 2 ∧ (w : ℝ) ^ (3 : ℝ) ≤ (bits w : ℝ) ^ (1 / 40 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 120 one_lt_two).eventuallyLE]
    with w hw h
  have hpow : w ^ 120 ≤ 2 ^ w := by
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ 120),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ w)] at h
    exact_mod_cast h
  have hn : 2 ^ w ≤ bits w := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨hw, ?_, ?_, ?_⟩
  · simpa using Nat.clog_mono_right 2 hn
  · have hs : 2 * w ≤ w ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hw
    have h2 : 2 * w ≤ 2 ^ w :=
      hs.trans
        ((Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 120)).trans hpow)
    apply Nat.clog_le_of_le_pow
    calc
      bits w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h2
      _ ≤ 2 ^ (w ^ 2) := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right (by decide) hs
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      ← Real.rpow_mul (by positivity), show (3 : ℝ) * 40 = (120 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hpow.trans hn

/-- Iterating compression drives the overhead per bit below every positive
power of the width. The copy count can simultaneously be kept below any
positive power of the list length in bits. -/
theorem small_batches {P : ℕ → ℕ → ℕ → Prop} (seed : Seed P) (compress : Compress P)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ w : ℕ in atTop, ∃ t m, 1 ≤ t ∧ P w t m ∧ (t : ℝ) ≤ (bits w : ℝ) ^ δ ∧
      (m : ℝ) ≤ t * (bits w : ℝ) * (w : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := seed
  let a := min ε 1
  have ha : 0 < a := lt_min hε one_pos
  obtain ⟨γ, hγ, step⟩ := compress (a / 4) (by positivity)
  let b := min γ a / 2
  have hb : 0 < b := half_pos (lt_min hγ ha)
  have hbγ : 2 * b ≤ γ := by unfold b; linarith [min_le_left γ a]
  have hba : 2 * b ≤ a := by unfold b; linarith [min_le_right γ a]
  let cost (j : ℕ) := max a (3 - (j : ℝ) * b)
  have grow : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have batches (j : ℕ) : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ w : ℕ in atTop,
      ∃ t m, 1 ≤ t ∧ P w t m ∧ (t : ℝ) ≤ (bits w : ℝ) ^ ρ ∧
        (m : ℝ) ≤ t * (bits w : ℝ) * (w : ℝ) ^ cost j := by
    induction j with
    | zero =>
      intro ρ hρ
      filter_upwards [width_bounds, hC, grow.eventually_ge_atTop C] with w hw hseed hwC
      obtain ⟨m, hm, hm'⟩ := hseed
      have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
      have hn : 1 ≤ (bits w : ℝ) := by
        have := hw.1
        exact_mod_cast (show 0 < bits w by unfold bits; positivity)
      refine ⟨1, m, le_rfl, hm, by simpa using Real.one_le_rpow hn hρ.le, hm'.trans ?_⟩
      calc
        _ ≤ (w : ℝ) * bits w * (w : ℝ) ^ 2 := by gcongr
        _ = (1 : ℕ) * (bits w : ℝ) * (w : ℝ) ^ (3 : ℝ) := by norm_num; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw'
          (by simp [cost])) (by positivity)
    | succ j ih =>
      intro ρ hρ
      -- Give each side of the induction at most half the copy exponent.
      let s := min (ρ / 2) (1 / 40)
      have hs : 0 < s := lt_min (half_pos hρ) (by norm_num)
      filter_upwards [width_bounds, ih s hs, step s hs,
        ((tendsto_rpow_atTop hb).comp grow).eventually_ge_atTop 2] with w hw hprev hstep hbig
      obtain ⟨hw, hlo, hhi, hcube⟩ := hw
      obtain ⟨t, m, ht, hp, ht', hm⟩ := hprev
      have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
      have hw0 : 0 < (w : ℝ) := one_pos.trans_le hw1
      have hn : 1 ≤ (bits w : ℝ) := by exact_mod_cast (show 0 < bits w by unfold bits; positivity)
      have hj : cost j ≤ 3 := max_le ((min_le_right ε 1).trans (by norm_num))
        (sub_le_self _ (by positivity))
      have hsize : (m : ℝ) ≤ (bits w : ℝ) ^ (21 / 20 : ℝ) := by
        have hcopies := ht'.trans (Real.rpow_le_rpow_of_exponent_le hn (min_le_right _ _))
        have hover := (Real.rpow_le_rpow_of_exponent_le hw1 hj).trans hcube
        apply hm.trans
        calc
          _ ≤ (bits w : ℝ) ^ (1 / 40 : ℝ) * bits w * (bits w : ℝ) ^ (1 / 40 : ℝ) := by gcongr
          _ = _ := by
            have hn0 := one_pos.trans_le hn
            rw [← Real.rpow_add_one hn0.ne', ← Real.rpow_add hn0]
            norm_num
      obtain ⟨d, m', hd, hd', hout, hcap⟩ := hstep t m ht hp hsize
      refine ⟨t * d, m', Nat.mul_pos ht hd, hout, ?_, hcap.trans ?_⟩
      · rw [Nat.cast_mul]
        have hbudget : s + s ≤ ρ := by unfold s; linarith [min_le_left (ρ / 2) (1 / 40 : ℝ)]
        exact (mul_le_mul ht' hd' (by positivity) (by positivity)).trans
          ((Real.rpow_add (one_pos.trans_le hn) s s).ge.trans
            (Real.rpow_le_rpow_of_exponent_le hn hbudget))
      let h : ℝ := Nat.clog 2 (bits w)
      have hl : (w : ℝ) ≤ h := by unfold h; exact_mod_cast hlo
      have hu : h ≤ (w : ℝ) ^ 2 := by unfold h; exact_mod_cast hhi
      have hcost : cost j - γ ≤ cost (j + 1) - b := by
        unfold cost
        push_cast
        rw [← max_sub_sub_right]
        exact max_le (by linarith [le_max_left a (3 - (j + 1 : ℝ) * b)])
          (by linarith [le_max_right a (3 - (j + 1 : ℝ) * b)])
      let L := (t : ℝ) * bits w * (w : ℝ) ^ (cost (j + 1) - b)
      have first : (m : ℝ) * h ^ (-γ) ≤ L := by
        apply (mul_le_mul hm (Real.rpow_le_rpow_of_nonpos hw0 hl (neg_nonpos.mpr hγ.le))
          (by positivity) (by positivity)).trans
        rw [mul_assoc, ← Real.rpow_add hw0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 hcost) (by positivity)
      have second : (t : ℝ) * bits w * h ^ (a / 4) ≤ L := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (Real.rpow_le_rpow (hw0.le.trans hl) hu (by positivity : 0 ≤ a / 4)).trans
        rw [← Real.rpow_natCast_mul hw0.le]
        apply Real.rpow_le_rpow_of_exponent_le hw1
        have ha' : a ≤ cost (j + 1) := le_max_left _ _
        norm_num
        linarith
      rw [Nat.cast_mul, mul_comm (t : ℝ) (d : ℝ), mul_assoc (d : ℝ), mul_assoc (d : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ L * 2 := by rw [mul_two]; exact add_le_add first second
        _ ≤ L * (w : ℝ) ^ b := mul_le_mul_of_nonneg_left hbig (by unfold L; positivity)
        _ = _ := by unfold L; rw [mul_assoc, ← Real.rpow_add hw0, sub_add_cancel]
  obtain ⟨j, hj⟩ := exists_nat_gt (3 / b)
  filter_upwards [batches j δ hδ, width_bounds] with w h hw
  obtain ⟨t, m, ht, hp, ht', hm⟩ := h
  have hcost : cost j ≤ ε := max_le (min_le_left _ _) (by linarith [(div_lt_iff₀ hb).mp hj])
  exact ⟨t, m, ht, hp, ht', hm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ w by omega)) hcost)
    (by positivity))⟩

/-- The initial size estimate, joint lower estimate and compression law cannot
all hold for the same size predicate. -/
theorem incompatible {P : ℕ → ℕ → ℕ → Prop} (seed : Seed P) (hard : Hard P)
    (compress : Compress P) : False := by
  obtain ⟨σ, hσ, floor⟩ := hard
  have upper := small_batches seed compress (half_pos hσ) one_pos
  have large : ∀ᶠ w : ℕ in atTop, 3 ≤ (w : ℝ) ^ (σ / 2) :=
    ((tendsto_rpow_atTop (half_pos hσ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  obtain ⟨w, hw, hl, t, m, ht, hp, hcopies, hsize⟩ := (floor.and (large.and upper)).exists
  rw [Real.rpow_one] at hcopies
  apply (hw t m ht (Nat.cast_le.mp hcopies) hp).not_ge
  calc
    (t : ℝ) * bits w * (w : ℝ) ^ σ =
        (w : ℝ) ^ (σ / 2) * (t * (bits w : ℝ) * (w : ℝ) ^ (σ / 2)) := by
      rw [mul_left_comm, ← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (half_pos hσ).le
        (half_pos hσ).le, add_halves]
    _ ≥ 3 * m := mul_le_mul hl hsize (by positivity) (by positivity)

end Lists

/-- Reduction to the three network estimates on an unbounded set of primes.
The predicate is shared across the three estimates at each prime. In particular,
the compression implication from a strict rank saving is still a hypothesis. -/
theorem primeFieldLower_of_list_estimates (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (estimates : ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ Lists.Seed (P p) ∧ Lists.Hard (P p) ∧
      (separatedOmega (ZMod p) < (9 : ℝ) / 4 → Lists.Compress (P p))) :
    PrimeFieldLower := by
  intro τ hτ N
  obtain ⟨p, hp, hn, seed, hard, compress⟩ := estimates N
  refine ⟨p, hp, hn, ?_⟩
  by_contra! h
  exact Lists.incompatible seed hard (compress (h.trans hτ))

end Unification.OmegaLowerInternal
