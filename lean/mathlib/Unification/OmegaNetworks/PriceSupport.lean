-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRectangles
import Unification.OmegaNetworks.PriceExtension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Unification.OmegaNetworks.States

def rowDifference (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1) - x n

theorem row_secant_bounds
    (x : ℕ → ℝ) (hdec : Antitone (rowDifference x)) (n k : ℕ) :
    x (n + k) ≤ x n + (k : ℝ) * rowDifference x n ∧
      x n + (k : ℝ) * rowDifference x (n + k) ≤ x (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdn := hdec (show n ≤ n + k by omega)
      have hdk := hdec (show n + k ≤ n + (k + 1) by omega)
      have hscaled := mul_le_mul_of_nonneg_left hdk (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have hdelta : x (n + (k + 1)) = x (n + k) + rowDifference x (n + k) := by
        dsimp [rowDifference]
        simp only [Nat.add_assoc]
        ring
      constructor
      · push_cast
        linarith [ih.1]
      · push_cast
        linarith [ih.2]

end Unification.OmegaNetworks.States

section
/-!
# Paired secant inequalities for polynomial multiplication

One application of tripling controls both rows at a common comparison
index. Concavity transports the bound back to *different* indices in
the two rows. The reciprocal inequality then controls a weighted sum
of logarithmic increments.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Unification.OmegaNetworks.States

/-- The indices are degrees, one less than the polynomial lengths. -/
structure Row (f g : ℕ → ℝ) (m : ℕ) : Prop where
  pos : ∀ n, 0 < f n
  dec : Antitone (rowDifference f)
  trip : ∀ n, 2 * f n + g n ≤ f (3 * n + m + 2)

variable {f g : ℕ → ℝ} {m n : ℕ}

private theorem Row.slope (h : Row f g m) (n : ℕ) :
    (f n + g n) / (2 * (n : ℝ) + m + 2) ≤ rowDifference f n := by
  have h₁ := (row_secant_bounds f h.dec n (2 * n + m + 2)).1
  rw [show n + (2 * n + m + 2) = 3 * n + m + 2 by omega] at h₁
  push_cast at h₁
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [h.trip n]

private theorem Row.increase (h : Row f g m) {L : ℝ} (hL : L ≤ rowDifference f n)
    {j k : ℕ} (hk : j + k ≤ n) : f j + k * L ≤ f (j + k) := by
  refine le_trans ?_ (row_secant_bounds f h.dec j k).2
  gcongr
  exact hL.trans (h.dec hk)

private theorem log_increase {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  linarith

/-- Lower bound on a pair of increments per unit increase of the index. -/
theorem paired_secants (hf : Row f g m) (hg : Row g f m) (j k b c : ℕ)
    (hb : 0 < b) (hc : 0 < c) :
    4 / (m + (j + b) + (k + c) + 2 : ℕ) ≤
      (Real.log (f (j + b)) - Real.log (f j)) / b +
      (Real.log (g (k + c)) - Real.log (g k)) / c := by
  let N := (j + b) + (k + c)
  let L := (f N + g N) / (2 * (N : ℝ) + m + 2)
  have hL : 0 < L := div_pos (add_pos (hf.pos _) (hg.pos _)) (by positivity)
  have hLf : L ≤ rowDifference f N := hf.slope N
  have hLg : L ≤ rowDifference g N := by
    rw [show L = (g N + f N) / (2 * (N : ℝ) + m + 2) by unfold L; rw [add_comm (g N)]]
    exact hg.slope N
  let X := f (j + b)
  let Y := g (k + c)
  have hX : 0 < X := hf.pos _
  have hY : 0 < Y := hg.pos _
  have hsum : X + Y ≤ (m + (j + b) + (k + c) + 2 : ℕ) * L := by
    have h₁ := hf.increase hLf (j := j + b) (k := k + c) le_rfl
    have h₂ := hg.increase hLg (j := k + c) (k := j + b) (by unfold N; omega)
    rw [add_comm (k + c)] at h₂
    have he : L * (2 * (N : ℝ) + m + 2) = f N + g N := div_mul_cancel₀ _ (by positivity)
    unfold N at he
    unfold X Y
    push_cast at *
    linarith
  have part {f g : ℕ → ℝ} (h : Row f g m) (hf' : L ≤ rowDifference f N)
      {j b : ℕ} (hb : 0 < b) (hN : j + b ≤ N) :
      L / f (j + b) ≤ (Real.log (f (j + b)) - Real.log (f j)) / b := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (by linarith [h.increase hf' hN]) (h.pos _).le).trans
      (log_increase (h.pos j) (h.pos (j + b)))
  calc
    _ ≤ 4 * L / (X + Y) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    _ ≤ L / X + L / Y := by
      field_simp
      nlinarith [sq_nonneg (X - Y)]
    _ ≤ _ := add_le_add (part hf hLf hb (by unfold N; omega))
      (part hg hLg hc (by unfold N; omega))

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# The polar formula for the rectangular benchmark

The three arm lengths `x,y,z` give wire lengths `x+y,x+z,y+z`.
The dual inequality follows by weighted a weighted square estimate. At an active
shape all three arms of a maximizing tripod can be strictly positive.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

def load (a b c x y z : ℝ) : ℝ := x * (a + b) + y * (a + c) + z * (b + c)

def dStar (x y z : ℝ) : ℝ := x + y + z - x * y * z / (x * y + y * z + z * x)

def area (a b c : ℝ) : ℝ := max (a + b) (max (a + c) (b + c))

variable {a b c x y z s t u : ℝ}

private theorem weighted_sq (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : s + t + u = 1) :
    x * y * z / (x * y + y * z + z * x) ≤ x * s ^ 2 + y * t ^ 2 + z * u ^ 2 := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ x * y + y * z + z * x) with h | h
  · rw [← h, div_zero]
    positivity
  apply (div_le_iff₀ h).2
  have h' : 0 ≤ z * (x * s - y * t) ^ 2 + y * (x * s - z * u) ^ 2 + x * (y * t - z * u) ^ 2 := by positivity
  calc
    _ = x * y * z * (s + t + u) ^ 2 := by rw [hs]; ring
    _ ≤ _ := by linarith only [h']

theorem dStar_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < dStar x y z := by
  have := weighted_sq hx.le hy.le hz.le (show (1 : ℝ) + 0 + 0 = 1 by norm_num)
  unfold dStar
  linarith

private theorem dStar_cycle (x y z : ℝ) : dStar z x y = dStar x y z := by
  unfold dStar
  ring

private theorem load_cycle (a b c x y z : ℝ) : load b c a z x y = load a b c x y z := by
  unfold load
  ring

private theorem area_cycle (a b c : ℝ) : area b c a = area a b c := by
  unfold area
  simp only [add_comm, max_comm, max_left_comm]

/-- The polar upper bound, with attainment at positive arms above the
largest pair sum. At or below that sum a single nonzero arm suffices. -/
structure Polar (a b c v : ℝ) : Prop where
  area_le : area a b c ≤ v
  bound : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → load a b c x y z ≤ v * dStar x y z
  achieves : area a b c < v → ∃ x y z : ℝ,
    0 < x ∧ 0 < y ∧ 0 < z ∧ load a b c x y z = v * dStar x y z

private theorem Polar.rotate {v : ℝ} (h : Polar b c a v) : Polar a b c v := by
  refine ⟨(area_cycle a b c).symm.trans_le h.area_le, ?_, ?_⟩
  · intro x y z hx hy hz
    simpa only [load_cycle a b c, dStar_cycle x y z] using h.bound z x y hz hx hy
  · intro hlt
    obtain ⟨z, x, y, hz, hx, hy, he⟩ := h.achieves ((area_cycle a b c).trans_lt hlt)
    exact ⟨x, y, z, hx, hy, hz, by rwa [load_cycle a b c, dStar_cycle x y z] at he⟩

/-- Three weights adding to one certify an upper bound on the objective. -/
private theorem certificate {v : ℝ} (hv : 0 ≤ v) (hs : s + t + u = 1)
    (h₁ : a + b ≤ v * (1 - s ^ 2)) (h₂ : a + c ≤ v * (1 - t ^ 2))
    (h₃ : b + c ≤ v * (1 - u ^ 2)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    load a b c x y z ≤ v * dStar x y z := by
  calc
    _ ≤ x * (v * (1 - s ^ 2)) + y * (v * (1 - t ^ 2)) + z * (v * (1 - u ^ 2)) := by
      unfold load
      gcongr
    _ = v * (x + y + z - (x * s ^ 2 + y * t ^ 2 + z * u ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (weighted_sq hx hy hz hs) _) hv

private theorem optimizer {v : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hsum : s + t + u = 1) (h₁ : a + b = v * (1 - s ^ 2))
    (h₂ : a + c = v * (1 - t ^ 2)) (h₃ : b + c = v * (1 - u ^ 2)) :
    load a b c s⁻¹ t⁻¹ u⁻¹ = v * dStar s⁻¹ t⁻¹ u⁻¹ := by
  have he : s⁻¹ * t⁻¹ * u⁻¹ / (s⁻¹ * t⁻¹ + t⁻¹ * u⁻¹ + u⁻¹ * s⁻¹) = 1 := by
    field_simp
    linarith
  rw [load, h₁, h₂, h₃, dStar, he]
  have hr (p : ℝ) (hp : 0 < p) : p⁻¹ * (v * (1 - p ^ 2)) = v * (p⁻¹ - p) := by field_simp
  rw [hr s hs, hr t ht, hr u hu, ← hsum]
  ring

private theorem polar_ordered (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) : Polar a b c (benchmark a b c) := by
  have hM : area a b c = a + b := max_eq_left (max_le (by linarith) (by linarith))
  by_cases h : (a + b) * c ≤ a * b
  · have he : benchmark a b c = a + b := by simp [benchmark, max_eq_right (sub_nonpos.mpr h)]
    rw [he]
    refine ⟨hM.le, ?_, fun h' => (hM.ge.not_gt h').elim⟩
    intro x y z hx hy hz
    refine certificate (s := 0) (t := b / (a + b)) (u := a / (a + b))
      (by positivity) ?_ (by simp) ?_ ?_ hx hy hz
    · field_simp; ring
    · field_simp; nlinarith only [h]
    · field_simp; nlinarith only [h]
  · have h' : a * b < (a + b) * c := lt_of_not_ge h
    let K := a * b + a * c + b * c
    have hK : 0 < K := by unfold K; positivity
    let v := K ^ 2 / (4 * a * b * c)
    have hv : 0 < v := by unfold v; positivity
    have he : benchmark a b c = v := by
      rw [benchmark, max_eq_left (sub_nonneg.mpr h'.le)]
      unfold v K
      field_simp
      ring
    rw [he]
    let s := 1 - 2 * a * b / K
    let t := 1 - 2 * a * c / K
    let u := 1 - 2 * b * c / K
    have hs : 0 < s := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; linarith))
    have ht : 0 < t := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
    have hu : 0 < u := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
    have hsum : s + t + u = 1 := by unfold s t u; field_simp; unfold K; ring
    have h₁ : a + b = v * (1 - s ^ 2) := by unfold v s; field_simp; unfold K; ring
    have h₂ : a + c = v * (1 - t ^ 2) := by unfold v t; field_simp; unfold K; ring
    have h₃ : b + c = v * (1 - u ^ 2) := by unfold v u; field_simp; unfold K; ring
    refine ⟨?_, fun _ _ _ => certificate hv.le hsum h₁.le h₂.le h₃.le, fun _ =>
      ⟨s⁻¹, t⁻¹, u⁻¹, by positivity, by positivity, by positivity,
        optimizer hs ht hu hsum h₁ h₂ h₃⟩⟩
    rw [hM, ← he, benchmark]
    exact le_add_of_nonneg_right (by positivity)

theorem polar (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Polar a b c (U a b c) := by
  unfold U
  split_ifs with h h'
  · exact polar_ordered ha hb hc (le_min_iff.mp h).1 (le_min_iff.mp h).2
  · rw [min_eq_left h'] at h
    exact (polar_ordered hb hc ha h' (le_of_not_ge h)).rotate
  · rw [min_eq_right (le_of_not_ge h')] at h
    exact (polar_ordered hc ha hb (le_of_not_ge h) (le_of_not_ge h')).rotate.rotate

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-! # Three wires for a rectangular matrix product -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Compression.Spectral

/-- The output is at site 0, the two inputs at sites 1 and 2. -/
def tensor (K : Type) [Field K] (i j k : ℕ) : Tensor K (Fin 3) :=
  Tensor.wire K 0 1 i * Tensor.wire K 0 2 j * Tensor.wire K 1 2 k

theorem tensor_power (K : Type) [Field K] (i j k t : ℕ) :
    tensor K (i ^ t) (j ^ t) (k ^ t) = (tensor K i j k) ^ t := by
  induction t with
  | zero => simp [tensor, Tensor.wire, Tensor.shared_one]
  | succ t ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ, ← ih]
    simp only [tensor, Tensor.wire, Tensor.shared_mul]
    exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

variable {K : Type} [Field K]

abbrev rawWires (K : Type) [Field K] (i j k : ℕ) : Raw K (Fin 3) :=
  Raw.wire K 0 1 i * Raw.wire K 0 2 j * Raw.wire K 1 2 k

variable {i j k r : ℕ}

theorem coeff_wires (x : Fin 3 → (Fin i × Fin j) × Fin k) :
    (rawWires K i j k).coeff x =
      if (x 0).2.val = 0 ∧ (x 1).1.2.val = 0 ∧ (x 2).1.1.val = 0 then
        if (x 1).1.1 = (x 0).1.1 ∧ (x 1).2 = (x 2).2 ∧ (x 2).1.2 = (x 0).1.2 then 1 else 0
      else 0 := by
  change (∑ t : (Fin i × Fin j) × Fin k, ∏ s : Fin 3,
    ((if (x s).1.1 = Raw.port {0, 1} s t.1.1 then 1 else 0) *
      (if (x s).1.2 = Raw.port {0, 2} s t.1.2 then 1 else 0) *
      (if (x s).2 = Raw.port {1, 2} s t.2 then 1 else 0) : K)) = _
  rw [Fintype.sum_eq_single ((x 0).1, (x 1).2)]
  · simp [Fin.prod_univ_three, Raw.port]
    simp only [Fin.ext_iff]
    grind
  · intro t ht
    simp [Fin.prod_univ_three, Raw.port]
    grind

/-- Restriction from a diagonal is exactly a coefficient decomposition.
Each site in the three-wire model has one unused index fixed to zero. -/
theorem tensor_le_iff (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    tensor K i j k ≤ (r : Tensor K (Fin 3)) ↔ RankLE K i j k r := by
  rw [← Tensor.diag_fin]
  change (∃ A : Fin 3 → (Fin i × Fin j) × Fin k → Fin r → K,
    ∀ x : Fin 3 → (Fin i × Fin j) × Fin k,
      (rawWires K i j k).coeff x =
        ∑ l : Fin r, ∏ s, ∑ y : Fin r, A s (x s) y * if y = l then 1 else 0) ↔ _
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Fin.prod_univ_three, coeff_wires]
  constructor
  · rintro ⟨A, hA⟩
    let X (x : Pos i k) := ((x.1, (⟨0, hj⟩ : Fin j)), x.2)
    let Y (y : Pos k j) := (((⟨0, hi⟩ : Fin i), y.2), y.1)
    let Z (z : Pos i j) := (z, (⟨0, hk⟩ : Fin k))
    refine ⟨fun l x => A 1 (X x) l, fun l y => A 2 (Y y) l, fun l z => A 0 (Z z) l, ?_⟩
    intro x y z
    have ha := (hA ![Z z, X x, Y y]).symm
    simp [X, Y, Z, mul_assoc, mul_comm] at ha ⊢
    exact ha
  · rintro ⟨a, b, c, h⟩
    refine ⟨![fun p l => if p.2.val = 0 then c l p.1 else 0,
      fun p l => if p.1.2.val = 0 then a l (p.1.1, p.2) else 0,
      fun p l => if p.1.1.val = 0 then b l (p.2, p.1.2) else 0], ?_⟩
    intro x
    by_cases h₀ : (x 0).2.val = 0
    swap; · simp [h₀]
    by_cases h₁ : (x 1).1.2.val = 0
    swap; · simp [h₁]
    by_cases h₂ : (x 2).1.1.val = 0
    swap; · simp [h₂]
    simpa [h₀, h₁, h₂, mul_assoc, mul_comm, mul_left_comm] using
      (h ((x 1).1.1, (x 1).2) ((x 2).2, (x 2).1.2) (x 0).1).symm

end Unification.OmegaNetworks.Circuit.Rectangle
end

section

namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F : Type*} [Field F] {P : ℝ → ℝ → ℝ → Prop}

/-- A support representation by nonnegative normalized arms. -/
structure Support (F : Type*) [Field F] (P : ℝ → ℝ → ℝ → Prop) : Prop where
  nonneg : ∀ {x y z}, P x y z → 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  bound : ∀ {a b c x y z}, 0 ≤ a → 0 ≤ b → 0 ≤ c → P x y z →
    load a b c x y z ≤ exponent F a b c
  attains : ∀ {a b c}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∃ x y z, P x y z ∧ load a b c x y z = exponent F a b c

def DiagonalBound (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, P x y z → dStar x y z ≤ 1

theorem upper_of_diagonal (hs : Support F P) (hd : DiagonalBound P)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exponent F a b c ≤ U a b c := by
  have h := polar ha hb hc
  have hU : 0 ≤ U a b c := (add_pos ha hb).le.trans ((le_max_left _ _).trans h.area_le)
  obtain ⟨x, y, z, hP, he⟩ := hs.attains ha.le hb.le hc.le
  obtain ⟨hx, hy, hz⟩ := hs.nonneg hP
  exact he.ge.trans ((h.bound _ _ _ hx hy hz).trans
    (mul_le_of_le_one_right hU (hd x y z hP)))

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-! # Three-site spectral points and normalized prices -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Compression.Spectral
open scoped NNReal

variable {F : Type} [Field F]

abbrev Point (F : Type) [Field F] := Tensor F (Fin 3) →+* ℝ≥0

def dist (f : Point F) : Fin 3 → Fin 3 → ℝ := Tensor.dist (NNReal.toRealHom.comp f)

def score (f : Point F) (a b c : ℝ) : ℝ :=
  a * dist f 0 1 + b * dist f 0 2 + c * dist f 1 2

def Prices (F : Type) [Field F] (x y z : ℝ) : Prop :=
  ∃ f : Point F, Monotone f ∧ dist f 0 1 = x + y ∧ dist f 0 2 = x + z ∧ dist f 1 2 = y + z

variable {f : Point F} {x y z a b c : ℝ}

theorem mono_real (hf : Monotone f) : Monotone (NNReal.toRealHom.comp f) :=
  fun _ _ h => NNReal.coe_le_coe.mpr (hf h)

theorem dist_bounds (hf : Monotone f) (i j : Fin 3) : 0 ≤ dist f i j ∧ dist f i j ≤ 1 :=
  ⟨Tensor.dist_nonneg _ (mono_real hf) i j, Tensor.dist_le_one _ (mono_real hf) i j⟩

theorem Prices.nonneg (h : Prices F x y z) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := h
  have tri (i j k : Fin 3) : dist f i k ≤ dist f i j + dist f j k :=
    Tensor.dist_triangle _ (mono_real hf) i j k
  have comm (i j : Fin 3) : dist f i j = dist f j i := Tensor.dist_comm _ i j
  refine ⟨?_, ?_, ?_⟩
  · linarith [tri 1 0 2, comm 1 0]
  · linarith [tri 0 1 2]
  · linarith [tri 0 2 1, comm 2 1]

theorem Prices.score (h : Prices F x y z) :
    ∃ f : Point F, Monotone f ∧ load a b c x y z = score f a b c := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := h
  refine ⟨f, hf, ?_⟩
  rw [Rectangle.score, load, h₁, h₂, h₃]
  ring

theorem score_eq_load (hf : Monotone f) :
    ∃ x y z, Prices F x y z ∧ load a b c x y z = score f a b c := by
  let p := (dist f 0 1 + dist f 0 2 + dist f 1 2) / 2
  refine ⟨p - dist f 1 2, p - dist f 0 2, p - dist f 0 1, ⟨f, hf, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [p, load, score]; ring

private theorem nonempty_points (F : Type) [Field F] :
    (Compression.Spectrum.points (Tensor F (Fin 3))).Nonempty := by
  obtain ⟨f, hf, _⟩ := Compression.Spectrum.extension Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound (Nat.castRingHom (Tensor F (Fin 3)))
    (Nat.castRingHom ℝ≥0) (fun m n h => Nat.cast_le.mpr ((Tensor.natCast_le_iff m n).mp h))
  exact ⟨f, f, hf, rfl⟩

theorem maximum_score (F : Type) [Field F] (a b c : ℝ) :
    ∃ f : Point F, Monotone f ∧ ∀ g : Point F, Monotone g → score g a b c ≤ score f a b c := by
  let P := Compression.Spectrum.points (Tensor F (Fin 3))
  let d (i j : Fin 3) (g : Tensor F (Fin 3) → ℝ≥0) :=
    Real.log (g (Tensor.wire F i j 2)) / Real.log 2
  have hd (i j : Fin 3) : ContinuousOn (d i j) P := by
    apply ContinuousOn.div_const
    have hc : Continuous (fun g : Tensor F (Fin 3) → ℝ≥0 => (g (Tensor.wire F i j 2) : ℝ)) := by fun_prop
    apply ContinuousOn.log hc.continuousOn
    rintro _ ⟨g, hg, rfl⟩
    have h : 1 ≤ g (Tensor.wire F i j 2) := by
      simpa using hg (Tensor.one_le_wire F i j (n := 2) (by decide))
    exact ne_of_gt (show (0 : ℝ) < g (Tensor.wire F i j 2) by positivity)
  have ht : ContinuousOn (fun g => a * d 0 1 g + b * d 0 2 g + c * d 1 2 g) P :=
    (((hd 0 1).const_mul a).add ((hd 0 2).const_mul b)).add ((hd 1 2).const_mul c)
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ :=
    (Compression.Spectrum.compact_points Tensor.exists_bound).exists_isMaxOn (nonempty_points F) ht
  exact ⟨f, hf, fun g hg => h ⟨g, hg, rfl⟩⟩

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# The spectral formula for the arithmetic exponent

For a fixed integer format the tensor is the product of the three
wires. Rounding the dimensions up costs a factor of at most eight at
every spectral point. Strict spectral comparison and block recursion
turn a uniform spectral upper bound into an arithmetic one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Filter Compression.Spectral
open scoped NNReal

variable {F : Type} [Field F] {f : Point F} {a b c s : ℝ}

private theorem rounded_wire (hf : Monotone f) {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a)
    (i j : Fin 3) :
    (n : ℝ) ^ (a * dist f i j) ≤ f (Tensor.wire F i j (side n a)) ∧
    (f (Tensor.wire F i j (side n a)) : ℝ) ≤ 2 * (n : ℝ) ^ (a * dist f i j) := by
  have he : (f (Tensor.wire F i j (side n a)) : ℝ) = (side n a : ℝ) ^ dist f i j :=
    Tensor.price_wire _ (mono_real hf) i j (side_pos hn a)
  rw [he, Real.rpow_mul (by positivity)]
  obtain ⟨hl, hu⟩ := dist_bounds hf i j
  refine ⟨Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hl, ?_⟩
  calc
    _ ≤ (2 * (n : ℝ) ^ a) ^ dist f i j :=
      Real.rpow_le_rpow (by positivity) (side_le hn ha) hl
    _ = (2 : ℝ) ^ dist f i j * ((n : ℝ) ^ a) ^ dist f i j :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu

private theorem rounded_price (hf : Monotone f) {n : ℕ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let M := tensor F (side n a) (side n b) (side n c)
    (n : ℝ) ^ score f a b c ≤ f M ∧ (f M : ℝ) ≤ 8 * (n : ℝ) ^ score f a b c := by
  have hn₀ : 0 < (n : ℝ) := by positivity
  obtain ⟨la, ua⟩ := rounded_wire hf hn ha 0 1
  obtain ⟨lb, ub⟩ := rounded_wire hf hn hb 0 2
  obtain ⟨lc, uc⟩ := rounded_wire hf hn hc 1 2
  dsimp only
  simp only [score, Real.rpow_add hn₀, tensor, f.map_mul, NNReal.coe_mul]
  constructor
  · gcongr
  · calc
      _ ≤ (2 * (n : ℝ) ^ (a * dist f 0 1)) * (2 * (n : ℝ) ^ (b * dist f 0 2)) *
          (2 * (n : ℝ) ^ (c * dist f 1 2)) := by gcongr
      _ = _ := by ring

theorem score_le_exponent (hf : Monotone f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    score f a b c ≤ exponent F a b c := by
  by_contra! h
  obtain ⟨n, r, hn, hr, hsave⟩ := (exponent_lt_iff_rank ha hb hc).mp h
  have hn₀ : 0 < n := by omega
  have he := hf ((tensor_le_iff (side_pos hn₀ a) (side_pos hn₀ b) (side_pos hn₀ c)).mpr hr)
  rw [map_natCast] at he
  exact hsave.not_ge ((rounded_price hf hn₀ ha hb hc).1.trans (by exact_mod_cast he))

theorem price_gap {s t : ℝ} (hs : 0 ≤ s) (hlt : s < t) :
    ∃ n r : ℕ, 2 ≤ n ∧ 8 * (n : ℝ) ^ s < r ∧ (r : ℝ) < (n : ℝ) ^ t := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop 10)).exists
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.one_le_rpow hn₁ hs
  refine ⟨n, ⌈9 * (n : ℝ) ^ s⌉₊, hn, (lt_of_lt_of_le (by linarith) (Nat.le_ceil _)), ?_⟩
  calc
    _ < 9 * (n : ℝ) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
    _ ≤ 10 * (n : ℝ) ^ s := by linarith
    _ < (n : ℝ) ^ (t - s) * (n : ℝ) ^ s := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

private theorem exponent_le_of_scores (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ f : Point F, Monotone f → score f a b c ≤ s) : exponent F a b c ≤ s := by
  by_contra! hlt
  obtain ⟨n, r, hn, hlo, hhi⟩ := price_gap hs hlt
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn₀
  have hr : 0 < (r : ℝ) := (by positivity : 0 ≤ 8 * (n : ℝ) ^ s).trans_lt hlo
  have hne : (r : Tensor F (Fin 3)) ≠ 0 := by
    intro he
    have hh : r ≤ 0 := (Tensor.natCast_le_iff (K := F) (S := Fin 3) r 0).mp (by simp [he])
    exact hr.not_ge (by exact_mod_cast hh)
  let M := tensor F (side n a) (side n b) (side n c)
  have hp (f : Point F) (hf : Monotone f) : f M < f (r : Tensor F (Fin 3)) := by
    rw [map_natCast]
    apply NNReal.coe_lt_coe.mp
    calc
      (f M : ℝ) ≤ 8 * (n : ℝ) ^ score f a b c := (rounded_price hf hn₀ ha hb hc).2
      _ ≤ 8 * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (h f hf)) (by norm_num)
      _ < _ := hlo
  obtain ⟨C, hC⟩ := Compression.Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hne hp
  obtain ⟨p, hp', hsave⟩ := absorb_overhead (D := C) hn hr hhi
  have hR : RankLE F ((side n a) ^ p) ((side n b) ^ p) ((side n c) ^ p) (r ^ p * C) := by
    apply (tensor_le_iff (pow_pos (side_pos hn₀ a) p) (pow_pos (side_pos hn₀ b) p)
      (pow_pos (side_pos hn₀ c) p)).mp
    rw [tensor_power, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact hC p
  exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hp'
    (hR.cut (side_pow le_rfl p) (side_pow le_rfl p) (side_pow le_rfl p)) hsave)

/-- The exponent is a maximum, with no limit or closure in the set of prices. -/
theorem support (F : Type) [Field F] : Support F (Prices F) := by
  refine ⟨fun h => h.nonneg, ?_, ?_⟩
  · intro a b c x y z ha hb hc h
    obtain ⟨f, hf, he⟩ := h.score (a := a) (b := b) (c := c)
    exact he.trans_le (score_le_exponent hf ha hb hc)
  · intro a b c ha hb hc
    obtain ⟨f, hf, hmax⟩ := maximum_score F a b c
    obtain ⟨x, y, z, hP, he⟩ := score_eq_load (a := a) (b := b) (c := c) hf
    obtain ⟨hx, hy, hz⟩ := hP.nonneg
    have h₀ : 0 ≤ score f a b c := by rw [← he, load]; positivity
    exact ⟨x, y, z, hP, he.trans (le_antisymm (score_le_exponent hf ha hb hc)
      (exponent_le_of_scores ha hb hc h₀ hmax))⟩

end Unification.OmegaNetworks.Circuit.Rectangle

/-!
# Discrete weighted growth of three polynomial prices

Move the three widths from `n(A,B,C)` to `(n+1)(A,B,C)`. For each
pair of widths use both orders of the two increments. Their sum
allows the paired row estimates to be applied at each unchanged
width, both before and after the change. The harmonic lower bound
on the increments telescopes against a difference of logarithms.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Filter

variable {P Q R : ℕ → ℕ → ℝ} {x y z : ℝ}

/-- Paired growth for the logs of two prices with the same first input. -/
def Increments (P Q : ℕ → ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ m j k b c : ℕ, 0 < b → 0 < c →
    4 * d * b * c / (m + (j + b) + (k + c) + 2 : ℕ) ≤
      (P m (j + b) - P m j) * c + (Q m (k + c) - Q m k) * b

theorem increments_of_rows (hx : 0 < x)
    (hp : ∀ m n, 0 < P m n) (hq : ∀ m n, 0 < Q m n)
    (h₁ : ∀ m, Row (fun n => (P m n) ^ (1 / x)) (fun n => (Q m n) ^ (1 / x)) m)
    (h₂ : ∀ m, Row (fun n => (Q m n) ^ (1 / x)) (fun n => (P m n) ^ (1 / x)) m) :
    Increments (fun m n => Real.log (P m n)) (fun m n => Real.log (Q m n)) x := by
  intro m j k b c hb hc
  have h := paired_secants (h₁ m) (h₂ m) j k b c hb hc
  simp only [Real.log_rpow (hp _ _), Real.log_rpow (hq _ _)] at h
  dsimp only
  field_simp at h ⊢
  linarith only [h]

private theorem Increments.step (hp : Increments P Q x) (hx : 0 ≤ x)
    {A B C n m : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hm : m ≤ (n + 1) * A) :
    4 * x * B * C / (((n : ℝ) + 3) * (A + B + C)) ≤
      (P m ((n + 1) * B) - P m (n * B)) * C + (Q m ((n + 1) * C) - Q m (n * C)) * B := by
  have he := hp m (n * B) (n * C) B C hB hC
  simp only [← Nat.succ_mul] at he
  apply le_trans _ he
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  have hm' : (m : ℝ) ≤ (n + 1) * A := by exact_mod_cast hm
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  linarith

/-- If a potential grows by at least `v/(n+3)` at every step and is
at most `w log(n+3)+C`, then `v ≤ w`. -/
private theorem growth {f : ℕ → ℝ} {v w C : ℝ} (hv : 0 ≤ v)
    (hl : ∀ n : ℕ, v / ((n : ℝ) + 3) ≤ f (n + 1) - f n)
    (hu : ∀ n, f n ≤ w * Real.log ((n : ℝ) + 3) + C) : v ≤ w := by
  have hb (n : ℕ) : f 0 + v * (Real.log ((n : ℝ) + 3) - Real.log 3) ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : Real.log ((n : ℝ) + 4) - Real.log (n + 3) ≤ 1 / ((n : ℝ) + 3) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        field_simp
        ring
      have hh := mul_le_mul_of_nonneg_left h hv
      rw [mul_one_div] at hh
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 3 = n + 4 by ring]
      linarith [hl n]
  by_contra! hlt
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop ((C - f 0 + v * Real.log 3) / (v - w))).exists
  have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  linarith [hb n, hu n]

def LogBound (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, P i j ≤ Real.log ((i : ℝ) + j + 1)

theorem weighted_growth (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (p : Increments P Q x) (q : Increments (Function.swap P) R y)
    (r : Increments (Function.swap Q) (Function.swap R) z)
    (hP : LogBound P) (hQ : LogBound Q) (hR : LogBound R)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    4 * (x * B * C + y * A * C + z * A * B) ≤ ((A : ℝ) + B + C) ^ 2 := by
  let S := (A : ℝ) + B + C
  have hS : 0 < S := by unfold S; positivity
  let v := 4 * (x * B * C + y * A * C + z * A * B) / S
  let f (n : ℕ) := P (n * A) (n * B) * C + Q (n * A) (n * C) * B + R (n * B) (n * C) * A
  have hl (n : ℕ) : v / ((n : ℝ) + 3) ≤ f (n + 1) - f n := by
    have h (D : ℕ) : n * D ≤ (n + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ n)
    have h₁ := p.step hx hA hB hC (h A)
    have h₂ := p.step hx hA hB hC (n := n) le_rfl
    have h₃ := q.step hy hB hA hC (h B)
    have h₄ := q.step hy hB hA hC (n := n) le_rfl
    have h₅ := r.step hz hC hA hB (h C)
    have h₆ := r.step hz hC hA hB (n := n) le_rfl
    rw [show (B : ℝ) + A + C = S by unfold S; ring] at h₃ h₄
    rw [show (C : ℝ) + A + B = S by unfold S; ring] at h₅ h₆
    dsimp only [Function.swap, f, v, S] at *
    rw [div_div, mul_comm ((A : ℝ) + B + C)]
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  have hu (n : ℕ) : f n ≤ S * Real.log ((n : ℝ) + 3) + S * Real.log S := by
    have hu' {P : ℕ → ℕ → ℝ} (h : LogBound P) {i j : ℕ} (hij : (i : ℝ) + j ≤ S) :
        P (n * i) (n * j) ≤ Real.log ((n : ℝ) + 3) + Real.log S := by
      rw [← Real.log_mul (by positivity) hS.ne']
      refine (h _ _).trans (Real.log_le_log (by positivity) ?_)
      have h₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
      have h₂ := mul_le_mul_of_nonneg_left hij (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      unfold S at *
      linarith
    let L := Real.log ((n : ℝ) + 3) + Real.log S
    calc
      _ ≤ L * C + L * B + L * A := by
        unfold f
        gcongr
        · apply hu' hP; unfold S; linarith
        · apply hu' hQ; unfold S; linarith
        · apply hu' hR; unfold S; linarith
      _ = _ := by unfold L S; ring
  have he : v ≤ S := growth (by unfold v; positivity) hl hu
  exact (pow_two S).symm ▸ (div_le_iff₀ hS).mp he

end Unification.OmegaNetworks.Circuit.Rectangle
