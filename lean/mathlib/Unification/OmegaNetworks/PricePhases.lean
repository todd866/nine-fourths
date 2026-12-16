-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceClasses
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open Unification.OmegaNetworks.Circuit

/-!
# Polynomial coefficient extraction by actual restrictions

Every coefficient of a bounded polynomial tensor is a linear combination of
evaluations at common interpolation nodes. If those evaluations are local
restrictions of one source tensor, the coefficient is a restriction of the
full direct sum of that many source copies. Applying this to tensor powers
gives the linear interpolation overhead required by restriction-monotone
characters. No continuity of a character is assumed.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.Separation

section RestrictionAlgebra

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Independent maps on each full source copy may have the same target. The
result is the sum of their restricted tensors, with no cross-copy terms. -/
theorem restrict_directSum_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Tensor Coeff X Y Z)
    (a : ι → U → X → Coeff) (b : ι → V → Y → Coeff) (c : ι → W → Z → Coeff) :
    Tensor.restrict (fun u x => a x.1 u x.2)
      (fun v y => b y.1 v y.2) (fun w z => c z.1 w z.2)
      (Tensor.directSum T) =
      fun u v w => ∑ i, Tensor.restrict (a i) (b i) (c i) (T i) u v w := by
  classical
  funext u v w
  simp [Tensor.restrict, Tensor.directSum, Fintype.sum_prod_type,
    ite_and, mul_ite]

/-- Scaling one local map scales the whole restricted coefficient tensor. -/
theorem restrict_scale_first (T : Tensor Coeff X Y Z)
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff) (s : Coeff) :
    Tensor.restrict (fun u x => s * a u x) b c T =
      fun u v w => s * Tensor.restrict a b c T u v w := by
  funext u v w
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Tensor products of the local maps give a local restriction of every power.
Every input coordinate in every position is summed independently. -/
theorem restrict_power (T : Tensor Coeff X Y Z)
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff) (j : ℕ) :
    Tensor.restrict
      (fun u x => ∏ i, a (u i) (x i))
      (fun v y => ∏ i, b (v i) (y i))
      (fun w z => ∏ i, c (w i) (z i)) (Tensor.power T j) =
      Tensor.power (Tensor.restrict a b c T) j := by
  funext u v w
  simp only [Tensor.restrict, Tensor.power, Fintype.prod_sum,
    Finset.prod_mul_distrib]

theorem power_mem_restrictionOrbit {T : Tensor Coeff X Y Z}
    {S : Tensor Coeff U V W} (h : S ∈ LocalTensor.orbit T) (j : ℕ) :
    Tensor.power S j ∈ LocalTensor.orbit (Tensor.power T j) := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨(fun u x => ∏ i, a (u i) (x i)),
    (fun v y => ∏ i, b (v i) (y i)),
    (fun w z => ∏ i, c (w i) (z i)), (restrict_power T a b c j).symm⟩

end RestrictionAlgebra

section Interpolation

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Interpolation at any common family of distinct nonzero nodes turns actual
restriction witnesses for the evaluations into one restriction witness for the
coefficient. The full number of source copies is charged explicitly. -/
theorem polynomial_coeff_mem_restrictionOrbit {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (T : Tensor Coeff X Y Z) (P : Tensor (Polynomial Coeff) U V W)
    (nodes : ι → Coeff) (hinj : Function.Injective nodes)
    (hnonzero : ∀ i, nodes i ≠ 0)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (hdegree : ∀ u v w, (P u v w).degree < Fintype.card ι) (d : ℕ) :
    (fun u v w => (P u v w).coeff d) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : ι => T)) := by
  classical
  have hex : ∀ i : ι, ∃ (a : U → X → Coeff) (b : V → Y → Coeff)
      (c : W → Z → Coeff),
      (fun u v w => (P u v w).eval (nodes i)) = Tensor.restrict a b c T := by
    intro i
    exact heval (nodes i) (hnonzero i)
  choose a b c hrestriction using hex
  let weight : ι → Coeff := fun i => (Lagrange.basis Finset.univ nodes i).coeff d
  refine ⟨(fun u x => weight x.1 * a x.1 u x.2),
    (fun v y => b y.1 v y.2), (fun w z => c z.1 w z.2), ?_⟩
  rw [restrict_directSum_sum (fun _ : ι => T) (fun i u x => weight i * a i u x) b c]
  funext u v w
  rw [Tensor.coeff_eq_sum_eval nodes hinj _ d (hdegree u v w)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [restrict_scale_first]
  have h := congrFun (congrFun (congrFun (hrestriction i) u) v) w
  dsimp [weight]
  rw [h]
  ring

theorem polynomial_power_constant (P : Tensor (Polynomial Coeff) U V W) (j : ℕ) :
    (fun u v w => (Tensor.power P j u v w).coeff 0) =
      Tensor.power (fun u v w => (P u v w).coeff 0) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.coeff_zero_prod]

theorem polynomial_power_eval (P : Tensor (Polynomial Coeff) U V W) (j : ℕ) (t : Coeff) :
    (fun u v w => (Tensor.power P j u v w).eval t) =
      Tensor.power (fun u v w => (P u v w).eval t) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.eval_prod]

theorem polynomial_power_degree (P : Tensor (Polynomial Coeff) U V W) (K j : ℕ)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (u : Fin j → U) (v : Fin j → V) (w : Fin j → W) :
    (Tensor.power P j u v w).degree ≤ K * j := by
  apply Polynomial.degree_le_of_natDegree_le
  calc
    (Tensor.power P j u v w).natDegree ≤
        ∑ i, (P (u i) (v i) (w i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin j, K := by
      apply Finset.sum_le_sum
      intro i hi
      exact Polynomial.natDegree_le_of_degree_le (hdegree (u i) (v i) (w i))
    _ = K * j := by simp [Nat.mul_comm]

/-- The finite interpolation bound before applying any character. For every
power `j`, exactly `K*j+1` copies of the power of the original source suffice.
The infinite field supplies distinct nonzero nodes. -/
theorem polynomial_power_mem_restrictionOrbit
    (T : Tensor Coeff X Y Z) (D : Tensor Coeff U V W)
    (P : Tensor (Polynomial Coeff) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (j : ℕ) :
    Tensor.power D j ∈ LocalTensor.orbit
      (Tensor.directSum (fun _ : Fin (K * j + 1) => Tensor.power T j)) := by
  classical
  obtain ⟨nodes, hinj, hnonzero⟩ := exists_nonzero_nodes (F := Coeff) (K * j + 1)
  have hevalpower : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (Tensor.power P j u v w).eval t) ∈
        LocalTensor.orbit (Tensor.power T j) := by
    intro t ht
    rw [polynomial_power_eval]
    exact power_mem_restrictionOrbit (heval t ht) j
  have hdegreepower : ∀ u v w, (Tensor.power P j u v w).degree <
      Fintype.card (Fin (K * j + 1)) := by
    intro u v w
    simp only [Fintype.card_fin]
    exact lt_of_le_of_lt (polynomial_power_degree P K j hdegree u v w)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (K * j)))
  have h := polynomial_coeff_mem_restrictionOrbit (Tensor.power T j) (Tensor.power P j)
    nodes hinj hnonzero hevalpower hdegreepower 0
  have hD : (fun u v w => (P u v w).coeff 0) = D := by
    funext u v w
    exact hconstant u v w
  rw [polynomial_power_constant, hD] at h
  exact h

end Interpolation

end Unification.OmegaNetworks.Circuit.Upper.Separation

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Characters and polynomial degenerations

Restriction monotonicity suffices for a polynomial degeneration.  For each
fixed family, interpolation of its tensor powers costs only linearly many
copies.  The elementary estimate below removes that overhead without any
assumed continuity of the character.
-/

noncomputable section

open scoped NNReal
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

/-- A fixed linear overhead cannot mask a strictly larger exponential rate.
The proof applies the linear lower bound for a power twice. -/
theorem le_of_pow_le_linear_mul_pow (a b K : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hK : 0 ≤ K)
    (h : ∀ n : ℕ, b ^ n ≤ (K * (n : ℝ) + 1) * a ^ n) : b ≤ a := by
  by_contra hba
  have hab : a < b := lt_of_not_ge hba
  have ha' : 0 < a := by
    by_contra hapos
    have haz : a = 0 := le_antisymm (le_of_not_gt hapos) ha
    have hh := h 1
    simp only [pow_one, Nat.cast_one, mul_one, haz, mul_zero] at hh
    linarith
  let r := b / a
  have hr : 1 < r := (lt_div_iff₀ ha').mpr (by simpa using hab)
  have hrpow : ∀ n : ℕ, r ^ n ≤ K * (n : ℝ) + 1 := by
    intro n
    dsimp [r]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos ha' n)).mpr (h n)
  have hdelta : 0 < (r - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((2 * K + 1) / (r - 1) ^ 2))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hngap : 2 * K + 1 < (n : ℝ) * (r - 1) ^ 2 :=
    (div_lt_iff₀ hdelta).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ r) n
  have hsmall : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg hn0.le (sub_pos.mpr hr).le
  have hsq : ((n : ℝ) * (r - 1)) ^ 2 ≤ (r ^ n) ^ 2 := by
    have hrn : 0 ≤ r ^ n := pow_nonneg (by linarith) n
    nlinarith
  have hupper := hrpow (n * 2)
  rw [pow_mul] at hupper
  push_cast at hupper
  have hstrict := mul_lt_mul_of_pos_left hngap hn0
  nlinarith

namespace TensorClass

/-- Every normalized restriction-monotone character is monotone on the
constant coefficient of an actual bounded polynomial restriction family.
The degree is fixed before the tensor-power argument is applied. -/
theorem Character.polynomial_constant_le (f : Character)
    {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (D : Tensor Coeff U V W)
    (P : Tensor (Polynomial Coeff) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : Coeff, t ≠ 0 →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T) :
    f (ofTensor D) ≤ f (ofTensor T) := by
  have hpower : ∀ j : ℕ,
      (f (ofTensor D)) ^ j ≤ (K * j + 1 : ℝ≥0) * (f (ofTensor T)) ^ j := by
    intro j
    have hr := Separation.polynomial_power_mem_restrictionOrbit
      T D P K hconstant hdegree heval j
    have hmono := f.monotone' (ofTensor_le hr)
    simpa only [Character.map_directSum_const, Character.map_power_tensor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmono
  have hreal := le_of_pow_le_linear_mul_pow
    (f (ofTensor T) : ℝ) (f (ofTensor D) : ℝ) (K : ℝ)
    (f (ofTensor T)).coe_nonneg (f (ofTensor D)).coe_nonneg (Nat.cast_nonneg K)
    (fun j => by exact_mod_cast hpower j)
  exact_mod_cast hreal

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Character values of full direct sums

Every summand has independent coordinates on all three legs.  This file does
not apply additivity to a tensor whose first leg is shared.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

private def headTailProduct (n : ℕ) (X : Type*) :
    (Fin (n + 1) × X) ≃ X ⊕ (Fin n × X) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun
    | .inl x => (0, x)
    | .inr p => (p.1.succ, p.2)
  left_inv p := by
    rcases p with ⟨i, x⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with x | ⟨i, x⟩ <;> rfl

theorem ofTensor_directSum_fin {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor Coeff X Y Z) :
    ofTensor (Tensor.directSum A) = ∑ i, ofTensor (A i) := by
  classical
  induction n with
  | zero =>
    have hzero : Tensor.directSum A = 0 := by
      funext x
      exact Fin.elim0 x.1
    rw [hzero, ofTensor_zero]
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => A i.succ), ofTensor_add]
    have heq : Tensor.pullback (headTailProduct n X) (headTailProduct n Y)
        (headTailProduct n Z)
        (CoefficientTensor.blockSum (A 0) (Tensor.directSum (fun i => A i.succ))) =
        Tensor.directSum A := by
      funext x y z
      rcases x with ⟨i, x⟩
      rcases y with ⟨j, y⟩
      rcases z with ⟨k, z⟩
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j <;>
        refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [Tensor.pullback, headTailProduct, CoefficientTensor.blockSum,
          Tensor.directSum, eq_comm]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem Character.map_directSum_fin (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor Coeff X Y Z) :
    f (ofTensor (Tensor.directSum A)) = ∑ i, f (ofTensor (A i)) := by
  rw [ofTensor_directSum_fin]
  exact map_sum f.toHom _ _

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

namespace Unification.OmegaNetworks.States.Separation

/-- The nonnegative exponent used after the Phase projection. -/
def squareExponent {M : ℕ} (g h : Fin M) : ℕ :=
  Int.toNat (((g.val : ℤ) - h.val) ^ 2)

theorem squareExponent_eq_zero_iff {M : ℕ} (g h : Fin M) :
    squareExponent g h = 0 ↔ g = h := by
  constructor
  · intro he
    have hnonneg : 0 ≤ ((g.val : ℤ) - h.val) ^ 2 := sq_nonneg _
    have hz : ((g.val : ℤ) - h.val) ^ 2 = 0 := by
      unfold squareExponent at he
      omega
    have hdiff : (g.val : ℤ) - h.val = 0 := sq_eq_zero_iff.mp hz
    apply Fin.ext
    omega
  · rintro rfl
    simp [squareExponent]

theorem squareExponent_le {M : ℕ} (g h : Fin M) :
    squareExponent g h ≤ (M - 1) ^ 2 := by
  have hg := g.isLt
  have hh := h.isLt
  have hlow : -((M - 1 : ℕ) : ℤ) ≤ (g.val : ℤ) - h.val := by omega
  have hhigh : (g.val : ℤ) - h.val ≤ ((M - 1 : ℕ) : ℤ) := by omega
  have hprod :
      0 ≤ (((M - 1 : ℕ) : ℤ) - ((g.val : ℤ) - h.val)) *
        (((M - 1 : ℕ) : ℤ) + ((g.val : ℤ) - h.val)) :=
    mul_nonneg (by omega) (by omega)
  have hsq : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1 : ℕ) : ℤ)) ^ 2 := by
    nlinarith
  have hcast : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1) ^ 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using hsq
  unfold squareExponent
  omega

end Unification.OmegaNetworks.States.Separation

/-!
# Characteristic-independent Phase separation

Only phases of absolute value below `3 * M` occur. Either `5 * M` or
`5 * M - 1` is invertible in the coefficient field. Use a primitive root
of that order and pad the average with zero to keep exactly `5 * M` copies.
-/

namespace Unification.OmegaNetworks.Circuit.Phase

theorem exists_weights {M : ℕ} (hM : 0 < M) :
    ∃ (ζ : Coeff) (w : Fin (5 * M) → Coeff), ζ ≠ 0 ∧
      ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
        (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0 := by
  obtain ⟨L, hlow, hhigh, hL⟩ :
      ∃ L : ℕ, 3 * M ≤ L ∧ L ≤ 5 * M ∧ (L : Coeff) ≠ 0 := by
    by_cases h : ((5 * M : ℕ) : Coeff) = 0
    · refine ⟨5 * M - 1, by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), h, Nat.cast_one, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    · exact ⟨5 * M, by omega, le_rfl, h⟩
  have : NeZero (L : Coeff) := ⟨hL⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Coeff L
  let w (r : ℕ) : Coeff := if r < L then (L : Coeff)⁻¹ else 0
  refine ⟨ζ, fun r => w r, hζ.ne_zero (by omega), ?_⟩
  intro e he he'
  have hs : (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) =
      (L : Coeff)⁻¹ * ∑ r ∈ Finset.range L, (ζ ^ e) ^ r := by
    simp_rw [zpow_mul', zpow_natCast]
    rw [← Finset.sum_range (fun r => w r * (ζ ^ e) ^ r), Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono hhigh) (by
      intro r _ hr
      simp [w, Finset.mem_range.not.mp hr])]
    apply Finset.sum_congr rfl
    intro r hr
    simp [w, Finset.mem_range.mp hr]
  rw [hs]
  by_cases he0 : e = 0
  · simp [he0, hL]
  · have hne : ζ ^ e ≠ 1 := by
      intro h
      exact he0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hζ.zpow_eq_one_iff_dvd e).mp h)
        (by omega))
    have hperiod : (ζ ^ e) ^ L = 1 := by
      rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]
      exact dvd_mul_left _ _
    rw [geom_sum_eq hne, hperiod]
    simp [he0]

end Unification.OmegaNetworks.Circuit.Phase

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States.Separation

/-!
# Charged finite separation by local Phase maps

The source is exactly `5 * M` full copies of the shared-first-leg tensor.
The target is the full direct sum of the sector tensors, each multiplied by
a length-`M` pairing on the second and third legs.  Local variables may have
negative weights. After Phase projection every surviving total weight is
a nonnegative square, so the resulting coefficient array is polynomial.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.Separation

variable {X Y Z : Type*}

/-- The branch labels occur only on the last two legs of the input. -/
def shared {M : ℕ} (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff X (Fin M × Y) (Fin M × Z) :=
  fun x y z => if y.1 = z.1 then A y.1 x y.2 z.2 else 0

/-- The auxiliary pairing has one coordinate on the first leg. -/
def dotPairingX (U : Type*) [DecidableEq U] : Tensor Coeff Unit U U :=
  fun _ u v => if u = v then 1 else 0

/-- Every branch in this output has its own first-leg space. -/
def separated {M : ℕ} (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  Tensor.directSum (fun h => Tensor.product (A h) (dotPairingX (Fin M)))

/-- The integer projected by the finite Phase average. Labels are numbered
from zero here. Translating all four labels by one leaves this phase unchanged. -/
def phase {M : ℕ} (h g u v : Fin M) : ℤ :=
  (u : ℤ) - (v : ℤ) + 2 * ((g : ℤ) - (h : ℤ))

/-- Copy a specified source coordinate with a scalar depending only on the
target coordinate and the source's direct-sum copy number. -/
def copyLocal {L : ℕ} {S T : Type*} [DecidableEq S]
    (f : T → S) (a : T → Fin L → Coeff) : T → (Fin L × S) → Coeff :=
  fun t s => if s.2 = f t then a t s.1 else 0

section CopyCalculation

variable {L : ℕ} {X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Summing the full source copies, rather than target coordinate labels, is
what produces the Phase average. All three source copy indices must agree. -/
theorem restrict_copies (T : Tensor Coeff X Y Z)
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (a : X' → Fin L → Coeff) (b : Y' → Fin L → Coeff) (c : Z' → Fin L → Coeff) :
    Tensor.restrict (copyLocal fx a) (copyLocal fy b) (copyLocal fz c)
      (Tensor.directSum (fun _ : Fin L => T)) =
      fun x y z => (∑ r, a x r * b y r * c z r) * T (fx x) (fy y) (fz z) := by
  funext x y z
  simp [Tensor.restrict, Tensor.directSum, copyLocal, Fintype.sum_prod_type,
    ite_and, ite_mul, mul_ite, ← Finset.sum_mul]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- Scaling each target coordinate is itself a local linear operation. -/
theorem restrict_scaled (T : Tensor Coeff X Y Z)
    (a : X' → X → Coeff) (b : Y' → Y → Coeff) (c : Z' → Z → Coeff)
    (u : X' → Coeff) (v : Y' → Coeff) (w : Z' → Coeff) :
    Tensor.restrict (fun x i => u x * a x i)
      (fun y j => v y * b y j) (fun z k => w z * c z k) T =
      fun x y z => u x * v y * w z * Tensor.restrict a b c T x y z := by
  funext x y z
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end CopyCalculation

section Projection

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def phaseX (ζ : Coeff) :
    (Fin M × (X × Unit)) → (Fin (5 * M) × X) → Coeff :=
  copyLocal (fun x => x.2.1)
    (fun x r => ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))))

def phaseY (ζ : Coeff) :
    (Fin M × (Y × Fin M)) → (Fin (5 * M) × (Fin M × Y)) → Coeff :=
  copyLocal (fun y => (y.1, y.2.1))
    (fun y r => ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))))

def phaseZ (ζ : Coeff) (w : Fin (5 * M) → Coeff) :
    (Fin M × (Z × Fin M)) → (Fin (5 * M) × (Fin M × Z)) → Coeff :=
  copyLocal (fun z => (z.1, z.2.1))
    (fun z r => w r *
      ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))

def projected (A : Fin M → Tensor Coeff X Y Z) :
    Tensor Coeff (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then A y.1 x.2.1 y.2.1 z.2.1 else 0

/-- The actual independent local maps give exactly the projected tensor. -/
theorem phase_restrict (A : Fin M → Tensor Coeff X Y Z)
    (ζ : Coeff) (w : Fin (5 * M) → Coeff) (hζ : ζ ≠ 0)
    (haverage : ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
      (∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0) :
    Tensor.restrict (phaseX ζ) (phaseY ζ) (phaseZ ζ w)
      (Tensor.directSum (fun _ : Fin (5 * M) => shared A)) = projected A := by
  classical
  rw [phaseX, phaseY, phaseZ, restrict_copies]
  funext x y z
  by_cases hyz : y.1 = z.1
  · have hphase : (∑ r : Fin (5 * M),
        ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
          ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))) *
          (w r *
            ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))) =
        if phase y.1 x.1 y.2.2 z.2.2 = 0 then 1 else 0 := by
      calc
        _ = ∑ r : Fin (5 * M), w r * ζ ^ ((r : ℤ) * phase y.1 x.1 y.2.2 z.2.2) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [← hyz]
          calc
            _ = w r *
                ((ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
                  ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ)))) *
                  ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (y.1 : ℤ)))) := by ring
            _ = _ := by
              rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]
              congr 2
              dsimp [phase]
              ring
        _ = _ := by
          apply haverage <;> unfold phase <;> omega
    rw [hphase]
    simp [shared, projected, hyz, ite_mul]
  · simp [shared, projected, hyz]

end Projection

section Polynomial

variable {M : ℕ}

/-- The degree of a projected monomial, already known to be nonnegative. -/
def squareDegree (h g : Fin M) : ℕ :=
  squareExponent g h

/-- This is a polynomial array even though the individual local weights used
to realize its nonzero evaluations can be negative. -/
def separationPolynomial (A : Fin M → Tensor Coeff X Y Z) :
    Tensor (Polynomial Coeff) (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then Polynomial.monomial (squareDegree y.1 x.1) (A y.1 x.2.1 y.2.1 z.2.1)
    else 0

theorem squareDegree_eq_zero_iff (h g : Fin M) : squareDegree h g = 0 ↔ g = h := by
  exact squareExponent_eq_zero_iff g h

/-- The zero coefficient is the full direct sum with an auxiliary dot product. -/
theorem separationPolynomial_constant (A : Fin M → Tensor Coeff X Y Z) :
    (fun x y z => (separationPolynomial A x y z).coeff 0) = separated A := by
  funext x y z
  by_cases hxy : x.1 = y.1
  · by_cases hyz : y.1 = z.1
    · by_cases huv : y.2.2 = z.2.2
      · simp [separationPolynomial, separated, Tensor.directSum, Tensor.product,
          dotPairingX, phase, squareDegree, squareExponent, hxy, hyz, huv]
      · have hp : phase y.1 x.1 y.2.2 z.2.2 ≠ 0 := by
          intro hp
          have heq : (y.2.2 : ℤ) = (z.2.2 : ℤ) := by
            simpa [phase, hxy, sub_eq_zero] using hp
          exact huv (Fin.ext (by exact_mod_cast heq))
        have hsupport : ¬(y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0) :=
          fun h => hp h.2
        simp only [separationPolynomial, ite_eq_right hsupport]
        simp [separated, Tensor.directSum, Tensor.product, dotPairingX, hxy, hyz, huv]
    · have hxz : x.1 ≠ z.1 := by simpa [hxy] using hyz
      simp [separationPolynomial, separated, Tensor.directSum, hyz, hxz]
  · have hdegree : squareDegree y.1 x.1 ≠ 0 := by
      exact fun h => hxy ((squareDegree_eq_zero_iff y.1 x.1).mp h)
    by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    · simp only [separationPolynomial, ite_eq_left hs]
      simp [separated, Tensor.directSum, hxy,
        Polynomial.coeff_monomial, hdegree]
    · simp [separationPolynomial, hs, separated, Tensor.directSum, hxy]

theorem separationPolynomial_degree (A : Fin M → Tensor Coeff X Y Z)
    (x : Fin M × (X × Unit)) (y : Fin M × (Y × Fin M))
    (z : Fin M × (Z × Fin M)) :
    (separationPolynomial A x y z).degree ≤ ((M - 1) ^ 2 : ℕ) := by
  apply Polynomial.degree_le_of_natDegree_le
  unfold separationPolynomial
  split_ifs
  · exact le_trans (Polynomial.natDegree_monomial_le _)
      (squareExponent_le x.1 y.1)
  · simp

def weightX (x : Fin M × (X × Unit)) : ℤ := (x.1 : ℤ) ^ 2

def weightY (y : Fin M × (Y × Fin M)) : ℤ :=
  (y.1 : ℤ) * (y.2.2 : ℤ) - (y.1 : ℤ) ^ 2

def weightZ (z : Fin M × (Z × Fin M)) : ℤ :=
  -(z.1 : ℤ) * (z.2.2 : ℤ)

/-- On the complete projected support, the local weights add to the actual
polynomial degree, including all zero and mismatched coefficients. -/
theorem separationPolynomial_eval (A : Fin M → Tensor Coeff X Y Z)
    (t : Coeff) (ht : t ≠ 0) :
    (fun x y z => (separationPolynomial A x y z).eval t) =
      fun x y z => t ^ weightX x * t ^ weightY y * t ^ weightZ z * projected A x y z := by
  funext x y z
  by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
  · have hsum : weightX x + weightY y + weightZ z =
        ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 := by
      dsimp [weightX, weightY, weightZ]
      rw [← hs.1]
      have hp := hs.2
      dsimp [phase] at hp
      nlinarith
    have hcast : (squareDegree y.1 x.1 : ℤ) = ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 :=
      Int.toNat_of_nonneg (sq_nonneg _)
    simp only [separationPolynomial, projected, ite_eq_left hs, Polynomial.eval_monomial]
    rw [← zpow_add₀ ht, ← zpow_add₀ ht, hsum, ← hcast, zpow_natCast]
    ring
  · simp [separationPolynomial, projected, hs]

end Polynomial

section Realization

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Every nonzero specialization comes from exactly the charged number of
source copies by three actual local linear maps. -/
theorem separationPolynomial_specializes (hM : 0 < M)
    (A : Fin M → Tensor Coeff X Y Z) (t : Coeff) (ht : t ≠ 0) :
    (fun x y z => (separationPolynomial A x y z).eval t) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : Fin (5 * M) => shared A)) := by
  classical
  obtain ⟨ζ, w, hζ, haverage⟩ := Phase.exists_weights hM
  refine ⟨(fun x i => t ^ weightX x * phaseX ζ x i),
    (fun y j => t ^ weightY y * phaseY ζ y j),
    (fun z k => t ^ weightZ z * phaseZ ζ w z k), ?_⟩
  rw [restrict_scaled, phase_restrict A ζ w hζ haverage]
  exact separationPolynomial_eval A t ht

/-- The complete finite construction, without a rank or character premise.
The nonzero-evaluation witnesses are restrictions of the full source direct
sum. The constant tensor is itself a full direct sum of products. -/
theorem finite_charged_separation (hM : 0 < M)
    (A : Fin M → Tensor Coeff X Y Z) :
    ∃ P : Tensor (Polynomial Coeff) (Fin M × (X × Unit))
        (Fin M × (Y × Fin M)) (Fin M × (Z × Fin M)),
      (∀ x y z, (P x y z).coeff 0 = separated A x y z) ∧
      (∀ x y z, (P x y z).degree ≤ ((M - 1) ^ 2 : ℕ)) ∧
      (∀ t : Coeff, t ≠ 0 → (fun x y z => (P x y z).eval t) ∈
        LocalTensor.orbit (Tensor.directSum (fun _ : Fin (5 * M) => shared A))) := by
  refine ⟨separationPolynomial A, ?_, separationPolynomial_degree A,
    separationPolynomial_specializes hM A⟩
  intro x y z
  exact congrFun (congrFun (congrFun (separationPolynomial_constant A) x) y) z

end Realization

end Unification.OmegaNetworks.Circuit.Upper.Separation

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# The charged separation inequality for actual characters

The output is evaluated using full direct-sum additivity.  Exactly `5*M`
source copies are paid for, and the auxiliary dot product is retained.  In
the equal-value case the number of output blocks cancels the factor `M` in
that source cost, but never the auxiliary dot-product factor.
-/

noncomputable section

open scoped BigOperators NNReal
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

theorem Character.charged_separation (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor Coeff X Y Z) :
    (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      (5 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := by
  obtain ⟨P, hconstant, hdegree, heval⟩ := Separation.finite_charged_separation hM A
  have h := f.polynomial_constant_le
    (Tensor.directSum (fun _ : Fin (5 * M) => Separation.shared A))
    (Separation.separated A) P ((M - 1) ^ 2) hconstant hdegree heval
  rw [Character.map_directSum_const] at h
  have houtput : f (ofTensor (Separation.separated A)) =
      (∑ h, f (ofTensor (A h))) *
        f (ofTensor (Separation.dotPairingX (Fin M))) := by
    unfold Separation.separated
    rw [Character.map_directSum_fin]
    simp only [← ofTensor_mul, Character.map_mul, Finset.sum_mul]
  rw [houtput] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- The block count pays the growing part of the separation cost.  The
remaining factor five is fixed, and is removed only in a later power limit. -/
theorem Character.charged_separation_equal (f : Character)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Tensor Coeff X Y Z)
    (c : ℝ≥0) (hvalue : ∀ h, f (ofTensor (A h)) = c) :
    c * f (ofTensor (Separation.dotPairingX (Fin M))) ≤
      5 * f (ofTensor (Separation.shared A)) := by
  have h := f.charged_separation hM A
  simp only [hvalue, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hM' : (0 : ℝ≥0) < M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ hM').mp
  calc
    (M : ℝ≥0) * (c * f (ofTensor (Separation.dotPairingX (Fin M)))) =
        ((M : ℝ≥0) * c) * f (ofTensor (Separation.dotPairingX (Fin M))) :=
      (mul_assoc _ _ _).symm
    _ ≤ (5 * M : ℝ≥0) * f (ofTensor (Separation.shared A)) := h
    _ = (M : ℝ≥0) * (5 * f (ofTensor (Separation.shared A))) := by ring

end Unification.OmegaNetworks.Circuit.Upper.TensorClass
