-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceJets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Series reconstruction for moving insertions

Use a common denominator. At a point with pole bound `d`, remove
`(X-z)^d` from the denominator. Coefficient `i` of the resulting regular
quotient is series coefficient `i-d`. The reconstruction weights do not
depend on the numerator, so they act simultaneously on every tensor entry.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

/-- Polynomial denominator for the specified bounds at distinct marks. -/
def poles (s : Finset K) (d : K → ℕ) : K[X] := ∏ z ∈ s, (X - C z) ^ d z

theorem degree_poles (s : Finset K) (d : K → ℕ) :
    (poles s d).natDegree = ∑ z ∈ s, d z := by
  unfold poles
  rw [natDegree_prod_of_monic _ _ (fun z _ => (monic_X_sub_C z).pow _)]
  simp

theorem poles_eval {s : Finset K} {z : K} (d : K → ℕ) (h : z ∉ s) :
    (poles s d).eval z ≠ 0 := by
  rw [poles, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => h (he ▸ ht)))

theorem poles_split [DecidableEq K] {s : Finset K} {z : K} (d : K → ℕ) (h : z ∈ s) :
    poles s d = (X - C z) ^ d z * poles (s.erase z) d :=
  (Finset.mul_prod_erase _ _ h).symm

/-- Coefficient of degree `i` in the regular quotient `p(z + X) / q(z + X)`. -/
def jet (z : K) (q : K[X]) (i : ℕ) : K[X] →ₗ[K] K where
  toFun p := PowerSeries.coeff i ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹)
  map_add' p p' := by simp only [map_add, Polynomial.coe_add, add_mul]
  map_smul' c p := by simp only [map_smul, Polynomial.coe_smul, smul_mul_assoc, RingHom.id_apply]

theorem jet_zero (z : K) (q p : K[X]) : jet z q 0 p = p.eval z / q.eval z := by
  unfold jet
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, taylor_coeff_zero, div_eq_mul_inv]

/-- Formal expansion of the quotient `p/q` at `z`. -/
def localSeries (z : K) (p q : K[X]) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (taylor z p) / HahnSeries.ofPowerSeries ℤ K (taylor z q)

private theorem shifted_localSeries (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) :
    localSeries z p ((X - C z) ^ d * q) = HahnSeries.single (-(d : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹) := by
  let f := HahnSeries.ofPowerSeries ℤ K
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b⁻¹ = (f b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel b hb, map_one])
  have den : (taylor z ((X - C z) ^ d * q) : PowerSeries K) = PowerSeries.X ^ d * b := by
    simp [b]
  change localSeries z p _ = _ * f (a * b⁻¹)
  unfold localSeries
  rw [den, map_mul, HahnSeries.ofPowerSeries_X_pow, div_eq_mul_inv, mul_inv_rev,
    HahnSeries.inv_single, inv_one, map_mul, inv]
  change f a * ((f b)⁻¹ * _) = _
  ac_rfl

theorem coeff_below (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (j : ℤ) (hj : j < -(d : ℤ)) :
    (localSeries z p ((X - C z) ^ d * q)).coeff j = 0 := by
  rw [shifted_localSeries _ _ _ _ hq, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, ite_eq_left (by omega)]

theorem coeff_localSeries (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (i : ℕ) :
    (localSeries z p ((X - C z) ^ d * q)).coeff ((i : ℤ) - d) = jet z q i p := by
  rw [shifted_localSeries _ _ _ _ hq, sub_eq_add_neg, HahnSeries.coeff_single_mul_add, one_mul,
    HahnSeries.ofPowerSeries_apply_coeff]
  rfl

/-- Multiplying by the invertible regular denominator preserves vanishing
of the first `n` coefficients. -/
theorem dvd_of_jet {z : K} {p q : K[X]} (hq : q.eval z ≠ 0) {n : ℕ}
    (hv : ∀ i < n, jet z q i p = 0) : (X - C z) ^ n ∣ p := by
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have h : PowerSeries.X ^ n ∣ a * b⁻¹ := PowerSeries.X_pow_dvd_iff.mpr hv
  have ha : PowerSeries.X ^ n ∣ a := by
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel b hb, mul_one] using dvd_mul_of_dvd_left h b
  have hp : X ^ n ∣ taylor z p := by
    simpa only [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff, a, coeff_coe] using ha
  obtain ⟨w, hw⟩ := hp
  refine ⟨taylor (-z) w, ?_⟩
  simpa [taylor_taylor, sub_eq_add_neg] using congrArg (taylor (-z)) hw

theorem zero_of_jets (s : Finset K) (n : K → ℕ) (q : K → K[X]) (hq : ∀ z ∈ s, (q z).eval z ≠ 0)
    {p : K[X]} (hp : p.natDegree < ∑ z ∈ s, n z)
    (hv : ∀ z ∈ s, ∀ i < n z, jet z (q z) i p = 0) : p = 0 := by
  by_contra h
  have hd : poles s n ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ he => (pairwise_coprime_X_sub_C Function.injective_id he).pow
    · exact fun z hz => dvd_of_jet (hq z hz) (hv z hz)
  exact (hp.not_ge (by simpa only [degree_poles] using natDegree_le_of_dvd hd h))

private theorem reconstruct {ι : Type*} [Fintype ι] (f : ι → K[X] →ₗ[K] K) (D : ℕ)
    (h : ∀ p : K[X], p.natDegree ≤ D → (∀ i, f i p = 0) → p = 0) (l : K[X] →ₗ[K] K) :
    ∃ c : ι → K, ∀ p : K[X], p.natDegree ≤ D → l p = ∑ i, c i * f i p := by
  classical
  let V := degreeLE K (D : WithBot ℕ)
  let e := LinearMap.pi (fun i => (f i).comp V.subtype)
  have hi : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact h x (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp x.property)) (congrFun hx)
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective hi
  let a := (l.comp V.subtype).comp g
  refine ⟨fun i => a (Pi.single i 1), fun p hp => ?_⟩
  let x : V := ⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have hx : g (e x) = x := DFunLike.congr_fun hg x
  calc
    l p = a (e x) := by change l p = l (g (e x)); rw [hx]
    _ = ∑ i, a (Pi.single i (e x i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have eqn : Pi.single i (e x i) = f i p • (Pi.single i (1 : K) : ι → K) := by
        ext j
        simp [Pi.single_apply, e, x, mul_ite]
      rw [eqn, map_smul, smul_eq_mul, mul_comm]

/-- More regular evaluations than the numerator degree suffice to recover
every linear coefficient, including every jet of the series. -/
theorem reconstruct_regular (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (l : K[X] →ₗ[K] K) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  have h (p : K[X]) (hp : p.natDegree ≤ D) (hv : ∀ z : s, jet z.val q 0 p = 0) : p = 0 := by
    apply zero_of_jets s (fun _ => 1) (fun _ => q) hq (by simpa using hp.trans_lt hD)
    intro z hz i hi
    have : i = 0 := by omega
    subst i
    exact hv ⟨z, hz⟩
  simpa only [jet_zero] using reconstruct (fun z : s => jet z.val q 0) D h l

/-- Regular evaluations recover even a specified coefficient at a pole. -/
theorem recover_coefficient (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (y : K) (i : ℤ) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      (localSeries y p q).coeff i = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  let l : K[X] →ₗ[K] K :=
    { toFun := fun p => (localSeries y p q).coeff i
      map_add' := by intros; simp [localSeries, add_div]
      map_smul' := by
        intro c p
        simp only [localSeries, taylor_mul, taylor_C, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
          Polynomial.coe_C, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc,
          HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul, RingHom.id_apply] }
  exact reconstruct_regular s q hq D hD l

/-- The initial jets jointly determine any bounded-degree numerator
when their total length exceeds the degree bound. -/
theorem reconstruct_jets (s : Finset K) (n : K → ℕ) (q : K → K[X])
    (hq : ∀ z ∈ s, (q z).eval z ≠ 0) (D : ℕ) (hD : D < ∑ z ∈ s, n z) (l : K[X] →ₗ[K] K) :
    ∃ c : (Σ z : s, Fin (n z.val)) → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ i, c i * jet i.1.val (q i.1.val) i.2.val p := by
  apply reconstruct
  intro p hp hv
  exact zero_of_jets s n q hq (hp.trans_lt hD) (fun z hz i hi => hv ⟨⟨z, hz⟩, ⟨i, hi⟩⟩)

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

/-! # Reading series coefficients in the doubled collision coordinate -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

theorem expand_taylor (P : ℕ) (hP : P ≠ 0) (z : K) (p : K[X]) :
    PowerSeries.expand P hP (taylor z p : PowerSeries K) =
      (p.comp (X ^ P + C z) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [PowerSeries.expand_C]

theorem jet_of_dvd (z : K) (p q w : K[X]) (hq : q.eval z ≠ 0) (N i : ℕ) (hi : 2 * i < N)
    (he : X ^ N ∣ p.comp (X ^ 2 + C z) - q.comp (X ^ 2 + C z) * w) :
    jet z q i p = w.coeff (2 * i) := by
  let f := PowerSeries.expand (R := K) 2 (by decide)
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b * f b⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel b hb, map_one]
  have dvd : PowerSeries.X ^ N ∣ f a - f b * (w : PowerSeries K) := by
    obtain ⟨v, hv⟩ := he
    refine ⟨v, ?_⟩
    simpa only [a, b, f, expand_taylor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X] using congrArg (fun t : K[X] => (t : PowerSeries K)) hv
  have dvd' : PowerSeries.X ^ N ∣ f (a * b⁻¹) - (w : PowerSeries K) := by
    have e := dvd_mul_of_dvd_left dvd (f b⁻¹)
    rwa [sub_mul, mul_right_comm (f b), inv, one_mul, ← map_mul] at e
  have h := PowerSeries.X_pow_dvd_iff.mp dvd' (2 * i) hi
  change PowerSeries.coeff i (a * b⁻¹) = _
  simpa only [map_sub, sub_eq_zero, f, PowerSeries.coeff_expand_mul, coeff_coe] using h

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

def regular (z : K) (a b : K[X]) : PowerSeries K :=
  (taylor z a : PowerSeries K) * (taylor z b : PowerSeries K)⁻¹

theorem regular_mul (z : K) (a b : K[X]) (h : b.eval z ≠ 0) :
    regular z a b * (taylor z b : PowerSeries K) = taylor z a := by
  rw [regular, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simpa [taylor_coeff_zero] using h

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

/-- Two sites at `c` and `c + u²`, scaled by `u` to their doubled
energies to remove the pole. Spectators stay at fixed positions. -/
def collision (c : F) (u : R) (N : ℕ) (a x : List (Mode r)) (ys : List (Site F r)) : R :=
  pairSum (Cluster.pair u N) ((offsets F a x).map (.moving c) ++ ys.map .fused)

/-- Exact through degree `N-1`, with no invertibility assumption on two. -/
theorem fusion_expansion (c : F) (u : R) (N : ℕ) (hu : u ^ N = 0)
    (a x : List (Mode r)) (ys : List (Site F r)) :
    collision c u N a x ys =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) *
        algebraMap F R (pairSum fieldKernel (b.val.val.map (c, ·) ++ ys)) := by
  have h := Cluster.block u N c hu (offsets F a x) [] (ys.map .fused)
    (by simp) (by simp only [List.forall_mem_map, Cluster.belongs, not_false_eq_true, implies_true])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [collision, h]
  apply Finset.sum_congr rfl
  intro b _
  have e := pairSum_map (Cluster.pair u N) Cluster.Leg.fused (b.val.val.map (c, ·) ++ ys)
  simpa only [List.map_append, List.map_map, Function.comp_def, Cluster.pair, pairSum_hom]
    using congrArg (fun t => u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) * t) e

end Unification.OmegaNetworks.Compression.Sphere
end

/-!
# Moving one insertion on a sphere

The affine trajectories consist of the identity and the constant maps
to the stationary marks. Clearing the finite collisions gives a numerator
whose degree does not exceed the denominator degree.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F : Type} {R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def trajectories (s : Finset F) : Option s → Fin 2 → F
  | none => ![1, 0]
  | some z => ![0, z.val]

def direction (z : F) := some (-z)

private theorem injective_direction : Function.Injective (direction (F := F)) :=
  fun _ _ h => neg_injective (Option.some.inj h)

theorem directions_eq (s : Finset F) :
    directions (trajectories s) = insert none (s.image direction) := by
  ext d
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨_, hl, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hl
    cases i <;> cases j <;> simp [trajectories, through, direction, div_neg]
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [he, directions]
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    simpa [pole, through, trajectories, direction] using
      pole_mem (trajectories s) none (some ⟨z, hz⟩)

private theorem none_not_mem (s : Finset F) : none ∉ s.image direction := by
  simp [direction]

theorem denominator_eq (s : Finset F) (x : R) :
    denominator (directions (trajectories s)) x 1 =
      ∏ z ∈ s, (x - algebraMap F R z) := by
  rw [directions_eq, denominator, Finset.prod_insert (none_not_mem s),
    Finset.prod_image injective_direction.injOn]
  simp [linearFactor, direction, sub_eq_add_neg]

theorem erase_direction (s : Finset F) (x : F) :
    (directions (trajectories s)).erase (some (-x)) = directions (trajectories (s.erase x)) := by
  rw [directions_eq, directions_eq]
  ext y
  simp [direction]
  grind

def numerator (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  correlatorPoly (trajectories s) X 1 xs

def denominatorPoly (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  poles s (fun _ => weight xs / 2)

theorem degree_numerator (s : Finset F) (xs : List (Option s × Mode r)) :
    (numerator s xs).natDegree ≤ (denominatorPoly s xs).natDegree := by
  have h := (correlator_form (trajectories s) xs).1
  rw [directions_eq, Finset.card_insert_of_notMem (none_not_mem s),
    Finset.card_image_of_injective _ injective_direction] at h
  simpa [numerator, denominatorPoly, degree_poles] using h

theorem aeval_poles (s : Finset F) (e : ℕ) (x : R) :
    aeval x (poles s (fun _ => e)) = denominator (directions (trajectories s)) x 1 ^ e := by
  simp only [poles, map_prod, map_pow, map_sub, aeval_X, aeval_C, denominator_eq, Finset.prod_pow]

/-- Place the moving insertion at an arbitrary extension-field point. -/
def atPoint {E : Type*} [Field E] [Algebra F E] {s : Finset F}
    (x : E) (j : Option s × Mode r) : Site E r :=
  (j.1.elim x (fun z => algebraMap F E z.val), j.2)

/-- This specialization is valid even at a transcendental point over a
finite field. -/
theorem eval_sphere_over {E : Type*} [Field E] [Algebra F E] (s : Finset F)
    (xs : List (Option s × Mode r)) (x : E) (hx : ∀ z ∈ s, x ≠ algebraMap F E z) :
    aeval x (numerator s xs) / aeval x (denominatorPoly s xs) =
      pairSum fieldKernel (xs.map (atPoint x)) := by
  have hd : denominator (directions (trajectories s)) x 1 ≠ 0 := by
    rw [denominator_eq]
    exact Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (hx z hz)
  have hp (z : Option s) : position (trajectories s z) x 1 =
      z.elim x (fun t => algebraMap F E t.val) := by
    cases z <;> simp [position, trajectories]
  rw [pairSum_map, numerator, denominatorPoly, aeval_poles, correlator_map, aeval_X, map_one,
    correlator_specialize _ _ _ hd, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
  simp only [hp, atPoint]

theorem eval_sphere (s : Finset F) (xs : List (Option s × Mode r)) (x : F) (hx : x ∉ s) :
    (numerator s xs).eval x / (denominatorPoly s xs).eval x =
      pairSum fieldKernel (xs.map (atPoint x)) := by
  have hr : ∀ z ∈ s, x ≠ algebraMap F F z := by
    intro z hz h
    exact hx (h ▸ hz)
  simpa only [coe_aeval_eq_eval] using eval_sphere_over s xs x hr

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

/-!
# series coefficients of a moving insertion

At a collision with a stationary mark only the two incident blocks are
fused. All other marks are spectators. Remove their weight and the
regular denominator from the truncated polynomial identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {r : ℕ} {s : Finset F}

/-- Stationary modes, moving modes, then spectators. -/
def triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    List (Option s × Mode r) :=
  a.map (some c, ·) ++ x.map (none, ·) ++ ys.map (fun y => (some y.1, y.2))

def spectators (ys : List (s × Mode r)) : List (Site F r) := ys.map (fun y => (y.1.val, y.2))

private def leg (c : s) : Option s × Mode r → Cluster.Leg F r
  | (none, i) => .moving c.val (1, i)
  | (some d, i) => if d = c then .moving c.val (0, i) else .fused (d.val, i)

private def scale (u : R) (c : s) : Option s × Mode r → R
  | (none, _) => 1
  | (some d, i) => if d = c then 1 else Cluster.weight u i

private theorem moving_fixed (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving c x) (.moving d (0, y)) =
      Cluster.weight u y * Cluster.pair u N (.moving c x) (.fused (d, y)) := by
  simp only [Cluster.pair, h, ↓reduceIte, mul_assoc, mul_left_comm]

private theorem fixed_moving (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving d (0, y)) (.moving c x) =
      Cluster.weight u y * Cluster.pair u N (.fused (d, y)) (.moving c x) := by
  rw [Cluster.pair_skew u N (.moving c x), moving_fixed _ _ _ _ _ _ h,
    Cluster.pair_skew u N (.moving c x), mul_neg]

private theorem both_fixed (u : R) (N : ℕ) (hu : u ^ N = 0) (c d : F) (x y : Mode r) :
    Cluster.pair u N (.moving c (0, x)) (.moving d (0, y)) =
      Cluster.weight u x * Cluster.weight u y * Cluster.pair u N (.fused (c, x)) (.fused (d, y)) := by
  by_cases h : c = d
  · simp [Cluster.pair, h, fieldKernel, Sphere.coeff]
  · have hs (z : R) : shifted u z 0 N = z := by simpa using shifted_mul u z 0 N hu
    simp only [Cluster.pair, h, ↓reduceIte, Cluster.sep, sub_self, map_zero, hs, fieldKernel]
    unfold Sphere.coeff
    split <;> simp only [map_pow, map_mul, map_natCast, map_zero, map_one, map_neg]

private theorem normalized_kernel (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (x y : Option s × Mode r) :
    clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
        scale u c x * scale u c y * Cluster.pair u N (leg c x) (leg c y) := by
  have eq (x y : Option s × Mode r) :
      clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
        (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
      Cluster.pair u N
        (.moving (projection (trajectories s x.1) (some (-c.val)))
          (collisionOffset (trajectories s x.1) (some (-c.val)), x.2))
        (.moving (projection (trajectories s y.1) (some (-c.val)))
          (collisionOffset (trajectories s y.1) (some (-c.val)), y.2)) :=
    by rw [Cluster.pair_moving]; rfl
  rw [eq]
  rcases x with ⟨_|d, x⟩ <;> rcases y with ⟨_|e, y⟩ <;>
    simp [collisionOffset, projection, trajectories, leg, scale]
  · split_ifs with he
    · simp [he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
  · split_ifs with hd
    · simp [hd]
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
  · by_cases hd : d = c <;> by_cases he : e = c <;> simp [hd, he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
    · exact both_fixed u N hu _ _ _ _

private theorem normalized_pairSum (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    pairSum (clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val)))) (triple c a x ys) =
      u ^ weight ys * collision c.val u N a x (spectators ys) := by
  have fixed :
      (ys.map (fun y => scale u c (some y.1, y.2))).prod = u ^ weight ys ∧
      ys.map (fun y => leg c (some y.1, y.2)) = (spectators ys).map .fused := by
    induction ys with
    | nil => simp [weight, energy, spectators]
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at hy
      obtain ⟨e, t⟩ := ih hy.2
      simp only [List.map_cons, List.prod_cons, weight_cons, pow_add, e, t]
      simp [leg, scale, hy.1, spectators, Cluster.weight, pow_add]
  rw [pairSum_eq_on _ _ _ (fun z _ t _ => normalized_kernel u N hu c z t), pairSum_scale_rows,
    ← pairSum_map]
  simp only [triple, List.map_append, List.map_map, List.prod_append, Function.comp_def, fixed.1, fixed.2]
  simp [leg, scale, collision, offsets, List.map_map, Function.comp_def]

private theorem local_numerator (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    let xs := triple c a x ys
    let z := u ^ 2 + algebraMap F R c.val
    aeval z (numerator s xs) =
      aeval z (poles (s.erase c.val) (fun _ => weight xs / 2)) *
        (u ^ weight ys * collision c.val u N a x (spectators ys)) := by
  intro xs z
  have hd : some (-c.val) ∈ directions (trajectories s) := by
    rw [directions_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ c.property)
  have h := local_correlator (trajectories s) _ hd u N hu (triple c a x ys)
  simp only [localX, localY, map_neg, sub_neg_eq_add, erase_direction,
    normalized_pairSum u N hu c a x ys hy] at h
  rw [numerator, correlator_map, aeval_X, map_one, aeval_poles]
  exact h

def outcome (c : F) (a x : List (Mode r)) (ys : List (Site F r)) (b : Wedge r) : F :=
  fusion F a x b.val * pairSum fieldKernel (b.val.map (c, ·) ++ ys)

private def series (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) (N : ℕ) : F[X] :=
  ∑ b : LevelLE r N, X ^ (weight ys + energy b.val.val) * C (outcome c.val a x (spectators ys) b.val)

private theorem local_dvd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (N : ℕ) :
    let xs := triple c a x ys
    let z := X ^ 2 + C c.val
    X ^ N ∣ (numerator s xs).comp z -
      (poles (s.erase c.val) (fun _ => weight xs / 2)).comp z * series c a x ys N := by
  intro xs z
  let u := jetVar F N
  have hu : u ^ N = 0 := jetVar_pow F N
  have em : AdjoinRoot.mkₐ (X ^ N : F[X]) = aeval u := by ext; simp [u, jetVar]
  apply AdjoinRoot.mk_eq_mk.mp
  change AdjoinRoot.mkₐ (X ^ N) _ = AdjoinRoot.mkₐ (X ^ N) _
  rw [em, map_mul, aeval_comp, aeval_comp]
  simp only [z, map_add, map_pow, aeval_X, aeval_C]
  rw [local_numerator u N hu c a x ys hy, fusion_expansion _ _ _ hu]
  congr 1
  simp only [series, map_sum, map_mul, map_pow, aeval_X, aeval_C, outcome, Finset.mul_sum, pow_add,
    mul_assoc]

/-- Series coefficient at order `i - H`, with common pole bound `H`.
The degree `2*i` includes the fixed weight of the spectators. -/
private theorem coeff_fusion_truncated (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i N : ℕ) (hi : 2 * i < N) :
    let xs := triple c a x ys
    (localSeries c.val (numerator s xs) (denominatorPoly s xs)).coeff
        ((i : ℤ) - (weight xs / 2 : ℕ)) =
      ∑ b : LevelLE r N, if weight ys + energy b.val.val = 2 * i
        then outcome c.val a x (spectators ys) b.val else 0 := by
  intro xs
  let d : F → ℕ := fun _ => weight xs / 2
  have hq : (poles (s.erase c.val) d).eval c.val ≠ 0 :=
    poles_eval d (Finset.notMem_erase _ _)
  rw [denominatorPoly, poles_split d c.property, coeff_localSeries _ _ _ _ hq,
    jet_of_dvd _ _ _ _ hq N i hi (local_dvd c a x ys hy N)]
  simp [series, eq_comm]

omit [Field F] in
theorem weight_triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    weight (triple c a x ys) = energy a + energy x + weight ys := by
  simp [triple, weight, energy, List.map_map, Function.comp_def, add_assoc]

private theorem outcome_odd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (h : weight (triple c a x ys) % 2 = 1) (b : Wedge r) :
    outcome c.val a x (spectators ys) b = 0 := by
  have e := energy_mod_two ((triple c a x ys).map Prod.snd)
  change weight (triple c a x ys) % 2 = _ at e
  rw [h] at e
  simp only [triple, List.length_append, List.length_map] at e
  unfold outcome
  by_cases hb : (a.length + x.length + b.val.length) % 2 = 1
  · have : fusion F a x b.val = 0 := by
      apply pairSum_odd
      simpa only [marks, List.length_append, List.length_map, List.length_reverse] using hb
    rw [this, zero_mul]
  · have : pairSum fieldKernel (b.val.map (c.val, ·) ++ spectators ys) = 0 := by
      apply pairSum_odd
      simp only [spectators, List.length_append, List.length_map]
      omega
    rw [this, mul_zero]

private theorem sum_level (e N : ℕ) (he : e ≤ N) (f : Wedge r → F) :
    (∑ b : LevelLE r N, if energy b.val.val = e then f b.val else 0) =
      ∑ b : Level r e, f b.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b _ d _ h
    exact Subtype.ext (congrArg (fun b : Level r e => b.val) h)
  · intro b _
    exact ⟨⟨b.val, b.property.le.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩

/-- At order `j` the two colliding states fuse through precisely
doubled energy `energy a + energy x + 2*j`, independently of the spectators. -/
theorem coeff_fusion (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (j : ℤ) :
    let xs := triple c a x ys
    let e := (energy a : ℤ) + energy x + 2 * j
    (localSeries c.val (numerator s xs) (denominatorPoly s xs)).coeff j =
      if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val := by
  intro xs e
  have hw : weight xs = energy a + energy x + weight ys := weight_triple c a x ys
  let d := weight xs / 2
  by_cases low : j < -(d : ℤ)
  · have he : e < 0 := by dsimp [e, d] at *; omega
    rw [ite_eq_left he, denominatorPoly, poles_split _ c.property]
    exact coeff_below _ _ _ _ (poles_eval _ (Finset.notMem_erase _ _)) _ low
  let i := (j + d).toNat
  let N := 2 * i + 1
  have hj : j = (i : ℤ) - (weight xs / 2 : ℕ) := by unfold i d at *; omega
  rw [hj, coeff_fusion_truncated c a x ys hy i N (by omega)]
  by_cases odd : weight xs % 2 = 1
  · simp only [outcome_odd c a x ys odd, ite_self, Finset.sum_const_zero]
  have hE : e + weight ys = 2 * i := by unfold e; omega
  by_cases neg : e < 0
  · rw [ite_eq_left neg]
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (by omega))
  rw [ite_eq_right neg, ← sum_level _ N (by omega)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [show weight ys + energy b.val.val = 2 * i ↔ energy b.val.val = e.toNat by omega]

/-- Reconstruct the fusion coefficient from regular evaluations. The
weights depend only on the marks, pole bound, and coefficient index. -/
theorem recover_fusion (c : s) (T : Finset F) (hT : Disjoint T s) (H : ℕ)
    (hH : s.card * H < T.card) (j : ℤ) :
    ∃ f : T → F, ∀ (a x : List (Mode r)) (ys : List (s × Mode r)),
      (∀ y ∈ ys, y.1 ≠ c) → weight (triple c a x ys) / 2 = H →
      let e := (energy a : ℤ) + energy x + 2 * j
      (if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val) =
        ∑ z : T, f z * pairSum fieldKernel ((triple c a x ys).map (atPoint z.val)) := by
  let q := poles s (fun _ => H)
  have hq (z : F) (hz : z ∈ T) : q.eval z ≠ 0 :=
    poles_eval _ (Finset.disjoint_left.mp hT hz)
  obtain ⟨f, hf⟩ := recover_coefficient T q hq q.natDegree (by simpa [q, degree_poles] using hH)
    c.val j
  refine ⟨f, fun a x ys hy he => ?_⟩
  let xs := triple c a x ys
  have e : denominatorPoly s xs = q := by unfold denominatorPoly; rw [he]
  rw [← e] at hf
  dsimp only
  rw [← coeff_fusion c a x ys hy j, hf _ (degree_numerator s xs)]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (f z * ·) (eval_sphere s xs z.val (Finset.disjoint_left.mp hT z.property))

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

/-!
# Fusion of simultaneous collisions

Groups are in cluster order. Their offsets determine the independent
fusion coefficients, leaving a pairing sum at the cluster centers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable {F R : Type*} {n r : ℕ}

namespace Cluster

private def active (c : Fin n → F) (xs : Fin n → List (Site F r)) : List (Leg F r) :=
  (List.ofFn (fun i => (xs i).map (Leg.moving (c i)))).flatten

private def ready {N : ℕ} (c : Fin n → F) (b : Fin n → LevelLE r N) : List (Site F r) :=
  (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten

private theorem active_succ (c : Fin (n + 1) → F) (xs : Fin (n + 1) → List (Site F r)) :
    active c xs = (xs 0).map (Leg.moving (c 0)) ++ active (Fin.tail c) (Fin.tail xs) := by
  rw [active, List.ofFn_succ, List.flatten_cons]
  rfl

private theorem ready_succ {N : ℕ} (c : Fin (n + 1) → F) (b : Fin (n + 1) → LevelLE r N) :
    ready c b = (b 0).val.val.map (c 0, ·) ++ ready (Fin.tail c) (Fin.tail b) := by
  rw [ready, List.ofFn_succ, List.flatten_cons]
  rfl

variable [Field F] [CommRing R] [Algebra F R]

private theorem all_fused (u : R) (N : ℕ) (ys : List (Site F r)) :
    pairSum (pair u N) (ys.map Leg.fused) = algebraMap F R (pairSum fieldKernel ys) := by
  rw [pairSum_map, pairSum_hom]
  rfl

private theorem all_blocks (u : R) (N : ℕ) (hu : u ^ N = 0)
    (c : Fin n → F) (hc : Function.Injective c) (xs : Fin n → List (Site F r))
    (pre : List (Site F r)) :
    pairSum (pair u N) (pre.map Leg.fused ++ active c xs) =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          pairSum fieldKernel (pre ++ ready c b)) := by
  classical
  induction n generalizing pre with
  | zero => simp [active, ready, all_fused]
  | succ n ih =>
    have htail : Function.Injective (Fin.tail c) := hc.comp (Fin.succ_injective _)
    have ha : ∀ y ∈ active (Fin.tail c) (Fin.tail xs), ¬ belongs (c 0) y := by
      simp only [active, List.mem_flatten, List.mem_ofFn]
      rintro y ⟨_, ⟨i, rfl⟩, hy⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact fun e => Fin.succ_ne_zero i (hc e).symm
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => LevelLE r N)
    rw [active_succ, ← List.append_assoc, block u N (c 0) hu _ _ _ (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true]) ha,
      ← e.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    have he : pre.map Leg.fused ++ z.val.val.map (fun i => Leg.fused (c 0, i)) =
        (pre ++ z.val.val.map (c 0, ·)).map Leg.fused := by
      simp [Function.comp_def]
    rw [he, ih _ htail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [show e (z, b) = Fin.cons z b from rfl, Fin.sum_univ_succ, Fin.prod_univ_succ, ready_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, List.append_assoc, pow_add, map_mul]
    dsimp only [Fin.tail]
    ring

end Cluster

open Cluster

/-- The normalized generator pairing sums agree over every nilpotent
extension. Taking the parameter modulo its Nth power recovers any desired
finite precision of the expansion. -/
theorem multifusion [Field F] [CommRing R] [Algebra F R] (c : Fin n → F) (xs : Fin n → List (Site F r))
    (hc : Function.Injective c) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    pairSum (clusterKernel u N (Prod.fst : F × F → F) Prod.snd)
        (List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten =
      ∑ b : Fin n → LevelLE r N, u ^ (∑ i, energy (b i).val.val) *
        algebraMap F R ((∏ i, blockCoeff (xs i) (b i).val) *
          pairSum fieldKernel (List.ofFn (fun i => (b i).val.val.map (c i, ·))).flatten) := by
  let lab (p : (F × F) × Mode r) := Leg.moving p.1.1 (p.1.2, p.2)
  have he : active c xs =
      ((List.ofFn (fun i => (xs i).map (fun z => ((c i, z.1), z.2)))).flatten).map lab := by
    simp [active, List.map_flatten, List.map_ofFn, Function.comp_def, lab]
  have h := all_blocks u N hu c hc xs []
  simp only [List.map_nil, List.nil_append, he, pairSum_map, lab, pair_moving, ready] at h
  exact h

end Unification.OmegaNetworks.Compression.Sphere
end

/-!
# Sphere forms on fixed-energy legs

Permuting the marked sites contributes a sign independent of the
chosen basis words because each word's parity equals its energy parity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev States (r : ℕ) (e : A → ℕ) := ∀ i, Level r (e i)

def marksAt {e : A → ℕ} (x : States r e) (i : A) : List (A × Mode r) :=
  (x i).val.val.map (i, ·)

theorem weight_list {e : A → ℕ} (x : States r e) (l : List A) :
    weight (l.flatMap (marksAt x)) = (l.map e).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : weight (marksAt x i) = e i := by
      simpa [weight, marksAt, Function.comp_def] using (x i).2
    simpa [weight, energy] using congrArg₂ (· + ·) h ih

private theorem sign_weight {e : A → ℕ} (x : States r e) (i j : A) :
    (-1 : R) ^ ((marksAt x i).length * (marksAt x j).length) = (-1) ^ (e i * e j) := by
  have he (a : A) : (marksAt x a).length % 2 = e a % 2 := by
    rw [marksAt, List.length_map, ← energy_mod_two, (x a).2]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (e i * e j), Nat.mul_mod,
    he, he, ← Nat.mul_mod]

theorem pairSum_perm_sites (e : A → ℕ) {l l' : List A} (h : l.Perm l') :
    ∃ c : ℕ, ∀ (k : A × Mode r → A × Mode r → R), (∀ i j, k j i = -k i j) →
      ∀ (x : States r e) (p : List (A × Mode r)),
        pairSum k (p ++ l.flatMap (marksAt x)) =
          (-1) ^ c * pairSum k (p ++ l'.flatMap (marksAt x)) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cons i _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun k hk x p => by simpa [List.append_assoc] using hc k hk x (p ++ marksAt x i)⟩
  | swap i j l =>
    refine ⟨e j * e i, fun k hk x p => ?_⟩
    simpa only [List.flatMap_cons, List.append_assoc, sign_weight]
      using pairSum_swap_blocks hk p (marksAt x j) (marksAt x i) (l.flatMap (marksAt x))
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c + d, fun k hk x p => by rw [hc k hk, hd k hk, pow_add, mul_assoc]⟩

variable [Fintype A]

def inputs {e : A → ℕ} (x : States r e) : List (A × Mode r) :=
  univ.toList.flatMap (marksAt x)

theorem weight_inputs {e : A → ℕ} (x : States r e) : weight (inputs x) = ∑ i, e i := by
  rw [inputs, weight_list, ← List.sum_toFinset e (nodup_toList _)]
  simp

private def fiberList (f : A → Fin n) (j : Fin n) :=
  ({i | f i = j} : Finset _).toList

private theorem group_perm (f : A → Fin n) :
    univ.toList.Perm ((List.finRange n).flatMap (fiberList f)) := by
  have hd : ((List.finRange n).flatMap (fiberList f)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => nodup_toList _, (List.nodup_finRange n).imp ?_⟩
    intro i j h
    apply List.disjoint_left.mpr
    simp only [fiberList, mem_toList, mem_filter, mem_univ, true_and]
    exact fun _ hi hj => h (hi.symm.trans hj)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) hd).mpr
  simp [fiberList]

def blockInputs {e : A → ℕ} (f : A → Fin n) (o : A → F) (x : States r e) (j : Fin n) :
    List (Site F r) :=
  (fiberList f j).flatMap fun i => (x i).val.val.map (o i, ·)

omit [Field F] in
theorem blockInputs_eq {e : A → ℕ} (f : A → Fin n) (o : A → F) (x y : States r e)
    (j : Fin n) (h : ∀ i, f i = j → x i = y i) :
    blockInputs f o x j = blockInputs f o y j := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (by simpa [fiberList] using hi)]

theorem grouped_fusion {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, pairSum (clusterKernel u N (c ∘ f) o) (inputs x) =
      algebraMap F R s * ∑ b : Fin n → LevelLE r N, u ^ (∑ j, energy (b j).val.val) *
        algebraMap F R ((∏ j, blockCoeff (blockInputs f o x j) (b j).val) *
          pairSum fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten) := by
  let k := clusterKernel (r := r) u N (c ∘ f) o
  have skew (i j : A × Mode r) : k j i = - k i j := by
    have h := Cluster.pair_skew u N (.moving (c (f i.1)) (o i.1, i.2))
      (.moving (c (f j.1)) (o j.1, j.2))
    rw [Cluster.pair_moving, Cluster.pair_moving] at h
    exact h
  obtain ⟨s, hs⟩ := pairSum_perm_sites (R := R) (r := r) e (group_perm f)
  refine ⟨(-1) ^ s, fun x => ?_⟩
  have h := hs k skew x []
  rw [map_pow, map_neg, map_one]
  simp only [List.nil_append, List.flatMap_assoc] at h
  rw [inputs, h, ← multifusion c (blockInputs f o x) hc u N hu]
  let move (i : A × Mode r) := ((c (f i.1), o i.1), i.2)
  have he : (List.ofFn (fun j =>
      (blockInputs f o x j).map (fun z => ((c j, z.1), z.2)))).flatten =
      ((List.finRange n).flatMap (fun j => (fiberList f j).flatMap (marksAt x))).map move := by
    rw [List.ofFn_eq_map, List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    simp only [blockInputs, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hij : f i = j := by simpa [fiberList] using hi
    simp [marksAt, move, Function.comp_def, hij]
  rw [he, pairSum_map]
  rfl

end Unification.OmegaNetworks.Compression.Sphere
end

/-!
# Passing an insertion through a seam

After fusing on the near side, sum the old seam state against the far
sphere. The transposed fusion map can be recovered there by regular
evaluations. The interpolation weights are independent of all states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Motion

open scoped Classical
variable {F : Type} [Field F] {r : ℕ} {s : Finset F}

def stationary (c : s) (a : Wedge r) (ys : List (s × Mode r)) : F :=
  pairSum fieldKernel (a.val.map (c.val, ·) ++ spectators ys)

def moving (c : s) (a x : Wedge r) (ys : List (s × Mode r)) (z : F) : F :=
  pairSum fieldKernel ((triple c a.val x.val ys).map (atPoint z))

private theorem fusion_odd (a x b : Wedge r) (h : (energy a.val + energy x.val + energy b.val) % 2 = 1) :
    fusion F a.val x.val b.val = 0 := by
  apply pairSum_odd
  simp only [marks, List.length_append, List.length_map, List.length_reverse]
  have := energy_mod_two a.val
  have := energy_mod_two x.val
  have := energy_mod_two b.val
  omega

theorem recover_level (c : s) (T : Finset F) (hT : Disjoint T s) (e m e' w : ℕ)
    (bound : s.card * ((e + m + w) / 2) < T.card) :
    ∃ f : T → F, ∀ (a : Level r e) (x : Wedge r) (ys : List (s × Mode r)),
      energy x.val = m → (∀ y ∈ ys, y.1 ≠ c) → weight ys = w →
      (∑ b : Level r e', fusion F a.val.val x.val b.val.val * stationary c b.val ys) =
        ∑ z : T, f z * moving c a.val x ys z := by
  by_cases h : (e + m + e') % 2 = 1
  · refine ⟨0, fun a x ys hx _ _ => ?_⟩
    have hb (b : Level r e') : fusion F a.val.val x.val b.val.val = 0 :=
      fusion_odd _ _ _ (by rw [a.property, hx, b.property]; exact h)
    simp [hb]
  let j : ℤ := ((e' : ℤ) - e - m) / 2
  let H := (e + m + w) / 2
  obtain ⟨f, hf⟩ := recover_fusion (r := r) c T hT H bound j
  refine ⟨f, fun a x ys hx hy hw => ?_⟩
  have eqn := hf a.val.val x.val ys hy (by rw [weight_triple, a.property, hx, hw])
  have he : (energy a.val.val : ℤ) + energy x.val + 2 * j = e' := by
    rw [a.property, hx]
    unfold j
    omega
  dsimp only at eqn
  rw [he, ite_eq_right (by omega), Int.toNat_natCast] at eqn
  exact eqn

end Unification.OmegaNetworks.Compression.Sphere.Motion
end

/-!
# Fusion terms of definite energy

The candidate count depends polynomially on the truncation order.
Each candidate separates across a chosen block through a single
intermediate energy space.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

open Finset
open scoped Classical

variable {A F R : Type*} [Fintype A] [Field F] [CommRing R] [Algebra F R] {r n : ℕ}

abbrev Pattern (n N : ℕ) := Fin n → Fin (N + 1)

private def regroup (r n N : ℕ) :
    (Σ t : Pattern n N, States r (fun i => (t i).val)) ≃ (Fin n → LevelLE r N) := by
  let f (z : Σ t : Pattern n N, States r (fun i => (t i).val)) (j : Fin n) : LevelLE r N :=
    ⟨(z.2 j).val, (z.2 j).2.le.trans (Nat.le_of_lt_succ (z.1 j).isLt)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨s, y⟩ h
    have he (j) : (x j).val = (y j).val := congrArg Subtype.val (congrFun h j)
    have hts : t = s := by
      funext j
      apply Fin.ext
      exact (x j).2.symm.trans ((congrArg (fun w : Wedge r => energy w.val) (he j)).trans (y j).2)
    subst s
    have : x = y := funext fun j => Subtype.ext (he j)
    rw [this]
  · intro y
    let t (j : Fin n) : Fin (N + 1) := ⟨energy (y j).val.val, Nat.lt_succ_of_le (y j).2⟩
    exact ⟨⟨t, fun j => ⟨(y j).val, rfl⟩⟩, rfl⟩

def outerForm (c : Fin n → F) {g : Fin n → ℕ} (b : States r g) : F :=
  pairSum fieldKernel (List.ofFn (fun j => (b j).val.val.map (c j, ·))).flatten

def fusedTerm {e : A → ℕ} (c : Fin n → F) (f : A → Fin n) (o : A → F) (g : Fin n → ℕ)
    (x : States r e) : F :=
  ∑ b : States r g, (∏ j, blockCoeff (blockInputs f o x j) (b j).val) * outerForm c b

theorem fusion_terms {e : A → ℕ} (c : Fin n → F) (hc : Function.Injective c)
    (f : A → Fin n) (o : A → F) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    ∃ s : F, ∀ x : States r e, pairSum (clusterKernel u N (c ∘ f) o) (inputs x) =
      ∑ t : Pattern n N, u ^ (∑ j, (t j).val) *
        algebraMap F R (s * fusedTerm c f o (fun j => (t j).val) x) := by
  obtain ⟨s, hs⟩ := grouped_fusion (r := r) (e := e) c hc f o u N hu
  refine ⟨s, fun x => ?_⟩
  rw [hs, ← (regroup r n N).sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [fusedTerm, mul_sum, map_sum, map_mul]
  refine sum_congr rfl fun b _ => ?_
  have hh (j : Fin n) : ((regroup r n N ⟨t, b⟩) j).val = (b j).val := rfl
  simp only [hh, outerForm, show ∀ j, energy (b j).val.val = (t j).val from fun j => (b j).2]
  ring

theorem fused_separates {e : A → ℕ} (c : Fin n → F)
    (f : A → Fin n) (o : A → F) (g : Fin n → ℕ) (j : Fin n) :
    ∃ L R : Level r (g j) → States r e → F,
      (∀ x, fusedTerm c f o g x = ∑ t, L t x * R t x) ∧
      (∀ t x y, (∀ i, f i = j → x i = y i) → L t x = L t y) ∧
      (∀ t x y, (∀ i, f i ≠ j → x i = y i) → R t x = R t y) := by
  let fac (i : Fin n) (w : Level r (g i)) (x : States r e) := blockCoeff (blockInputs f o x i) w.val
  let rest (b : States r g) (x : States r e) :=
    (∏ i ∈ univ.erase j, fac i (b i) x) * outerForm c b
  refine ⟨fac j, fun t x => ∑ b with b j = t, rest b x, ?_, ?_, ?_⟩
  · intro x
    rw [fusedTerm, ← sum_fiberwise univ (fun b : States r g => b j)]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← (mem_filter.mp hb).2, ← mul_prod_erase _ _ (mem_univ j), mul_assoc]
  · intro t x y h
    unfold fac
    rw [blockInputs_eq f o x y j h]
  · intro t x y h
    refine sum_congr rfl fun b _ => ?_
    unfold rest
    congr 1
    refine prod_congr rfl fun i hi => ?_
    unfold fac
    rw [blockInputs_eq f o x y i (fun a ha => h a (ha ▸ (mem_erase.mp hi).1))]

end Unification.OmegaNetworks.Compression.Sphere

/-! Fusion candidates at the actual collision blocks of an affine arrangement. -/

noncomputable section

namespace Unification.OmegaNetworks.Compression.Routing.Motion

open Polynomial Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] (a : A → Fin 2 → F) (d : Option F)

def centers : Finset F := univ.image fun i => projection (a i) d

abbrev Index := Fin (centers a d).card

def label : Index a d ≃ ↥(centers a d) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def point (j : Index a d) : F := (label a d j).1

def group (i : A) := (label a d).symm
  ⟨projection (a i) d, mem_image_of_mem (fun j => projection (a j) d) (mem_univ i)⟩

theorem group_spec (i : A) : point a d (group a d i) = projection (a i) d := by
  simp [point, group]

theorem point_inj : Function.Injective (point a d) :=
  Subtype.val_injective.comp (label a d).injective

theorem point_mem (j : Index a d) : point a d j ∈ centers a d := (label a d j).2

theorem at_block (j : Index a d) (i : A) :
    group a d i = j ↔ i ∈ pointsOn a (d, point a d j) := by
  rw [← (point_inj a d).eq_iff, group_spec]
  simp [pointsOn]

theorem block_index (k : Option F × F) (h : k ∈ blocks a) : ∃ j, point a k.1 j = k.2 := by
  obtain ⟨i, hi⟩ := (mem_blocks.mp h).2
  exact ⟨group a k.1 i, (group_spec _ _ _).trans (mem_filter.mp hi).2⟩

theorem sum_blocks {R : Type*} [AddCommMonoid R] (b : Option F × F → R) :
    ∑ k ∈ blocks a, b k = ∑ d ∈ directions a, ∑ j, b (d, point a d j) := by
  rw [← sum_fiberwise_of_maps_to (fun k h => (mem_blocks.mp h).1) b]
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_bij (fun j _ => (d, point a d j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (point_mem a d j)
    exact mem_filter.mpr ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
  · exact fun _ _ _ _ h => point_inj a d (congrArg Prod.snd h)
  · intro k h
    obtain ⟨hk, rfl⟩ := mem_filter.mp h
    obtain ⟨j, hj⟩ := block_index a k hk
    exact ⟨j, mem_univ _, Prod.ext rfl hj⟩

abbrev Choice (M : ℕ) := Pattern (centers a d).card M

variable {M : ℕ}

def budget (t : Choice a d M) := ∑ j, (t j).val

def term (t : Choice a d M) {e : A → ℕ} : States 1 e → F :=
  fusedTerm (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t i).val)

def form (e : A → ℕ) (s : F) (x : States 1 e) : F :=
  pairSum (fun i j => fieldKernel (position (a i.1) s 1, i.2) (position (a j.1) s 1, j.2)) (inputs x)

def degree (e : A → ℕ) := ((directions a).card - 1) * ((∑ i, e i) / 2)

theorem jets (hd : d ∈ directions a) (e : A → ℕ) (hM : 2 * degree a e < M)
    {i : ℕ} (hi : i ≤ degree a e) :
    (fun b : States 1 e => jetAt (degree a e) d i (correlatorPoly a (X : F[X]) 1 (inputs b))) ∈
      Submodule.span F {v | ∃ t : Choice a d M, budget a d t ≤ 2 * i ∧ term a d t = v} := by
  obtain ⟨c, hc⟩ := fusion_terms (r := 1) (e := e) (point a d) (point_inj a d)
    (group a d) (fun j => collisionOffset (a j) d) (jetVar F M) M (jetVar_pow F M)
  rw [show point a d ∘ group a d = fun j => projection (a j) d from funext (group_spec a d)] at hc
  have h := jets_of_fusion a (inputs (r := 1) (e := e)) d hd ((∑ i, e i) / 2)
    (degree a e) M (fun b => by rw [weight_inputs]) rfl hM
    (fun t : Choice a d M => c • term a d t) (budget a d) hc _ hi
  apply (Submodule.span_le.mpr ?_) h
  rintro _ ⟨t, ht, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

theorem select (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ t : ∀ d, Choice a d M, (∀ d ∈ directions a, term a d (t d) ∉ W) ∧
      ∑ d ∈ directions a, budget a d (t d) ≤ 2 * degree a e := by
  let P (x : States 1 e) := correlatorPoly a (X : F[X]) 1 (inputs x)
  refine select_fusions (directions a) P (degree a e)
    (fun d (t : Choice a d M) => term a d t (e := e)) (fun d t => budget a d t)
    ?_ (fun d hd _ hi => jets a d hd e hM hi) W s ?_
  · intro b
    simpa [P, degree, weight_inputs] using (correlator_form a (inputs b)).1
  · have eqn : (fun b => (P b).eval s) =
        (denominator (directions a) s 1 ^ ((∑ i, e i) / 2)) • form a e s := by
      funext b
      have e := correlator_map (aeval s) a (X : F[X]) 1 (inputs b)
      simp only [aeval_X, map_one, correlator_specialize a s 1 hs, weight_inputs] at e
      simpa [P, form] using e
    rw [eqn, W.smul_mem_iff (pow_ne_zero _ hs)]
    exact he

def menu (e : A → ℕ) (M : ℕ) : Finset (States 1 e → F) :=
  (directions a).biUnion fun d => univ.image (fun t : Choice a d M => term a d t)

theorem menu_size (e : A → ℕ) (M : ℕ) :
    (menu a e M).card ≤ (directions a).card * (M + 1) ^ Fintype.card A := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => card_image_le.trans ?_
  simp only [card_univ, Choice, Pattern, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) card_image_le

/-- Every block has its own cut decomposition of an expensive term, paid
for from a common budget of doubled energy. -/
theorem select_cuts (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ b : Option F × F → ℕ, (∑ k ∈ blocks a, b k) ≤ 2 * degree a e ∧
      ∀ k ∈ blocks a, ∃ T ∈ menu a e M, T ∉ W ∧
        ∃ L R : Level 1 (b k) → States 1 e → F,
          (∀ x, T x = ∑ j, L j x * R j x) ∧
          (∀ j x y, (∀ i ∈ pointsOn a k, x i = y i) → L j x = L j y) ∧
          (∀ j x y, (∀ i ∉ pointsOn a k, x i = y i) → R j x = R j y) := by
  obtain ⟨t, ht, hcost⟩ := select a e hM W s hs he
  let b (k : Option F × F) := if h : k.2 ∈ centers a k.1 then
    (t k.1 ((label a k.1).symm ⟨k.2, h⟩)).val else 0
  have hb (d : Option F) (j : Index a d) : b (d, point a d j) = (t d j).val := by
    simp [b, point]
  refine ⟨b, ?_, ?_⟩
  · simpa [sum_blocks, hb, budget] using hcost
  · rintro ⟨d, v⟩ hk
    have hd := (mem_blocks.mp hk).1
    obtain ⟨j, hj⟩ := block_index a _ hk
    change Index a d at j
    change point a d j = v at hj
    subst v
    refine ⟨term a d (t d), mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_univ _)⟩, ht d hd, ?_⟩
    rw [hb]
    simp_rw [← at_block a d j]
    exact fused_separates (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t d i).val) j

end Unification.OmegaNetworks.Compression.Routing.Motion
end
