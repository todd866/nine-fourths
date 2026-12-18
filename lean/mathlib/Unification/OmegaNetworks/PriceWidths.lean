-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSeams
import Unification.OmegaNetworks.PriceSelectors
import Mathlib.Algebra.BigOperators.Field

open Unification.OmegaNetworks.Compression.Rounds

/-!
# A center for prescribed widths

Minimize a smoothed transport cost over ordinary one-site extensions.
Pointwise compactness gives a minimizer. The tangent inequality for
square root makes the same extension minimize a weighted variance.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Center
open Real Spectral Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Extended (F A : Type) [Field F] [Fintype A] := Tensor F (A ⊕ Unit)

def radius (g : Extended F A →+* ℝ) (i : A) := Tensor.dist g (.inl i) (.inr ())

private theorem minimize (f : Tensor F A →+* ℝ) (hf : Monotone f) (a : A → ℝ) (τ : ℝ) :
    ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
        (∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2)) ≤ ∑ i, a i * sqrt (radius h i ^ 2 + τ ^ 2) := by
  let T := Extended F A
  let S : Set (T → ℝ) :=
    {v | ∃ g : T →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧ ⇑g = v}
  have closed : IsClosed S := by
    have eq : S = {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v ∧ (∀ t, v (Tensor.pad Unit t) = f t)} := by
      ext v
      constructor
      · rintro ⟨g, hg, he, rfl⟩
        exact ⟨g.map_zero, g.map_one, g.map_add, g.map_mul, hg, he⟩
      · rintro ⟨h₀, h₁, ha, hm, hg, he⟩
        exact ⟨{toFun := v, map_zero' := h₀, map_one' := h₁, map_add' := ha, map_mul' := hm},
          hg, he, rfl⟩
    rw [eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
      (isClosed_eq (continuous_apply 1) continuous_const).inter <|
        IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_monotone.inter ?_))
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have comp : IsCompact S := by
    choose N hN using fun t : T => Tensor.exists_bound t
    have hc : IsCompact {v : T → ℝ | ∀ t, v t ∈ Set.Icc 0 (N t : ℝ)} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    refine hc.of_isClosed_subset closed ?_
    rintro v ⟨g, hg, _, rfl⟩ t
    exact ⟨by simpa using hg (Tensor.zero_le t), by simpa using hg (hN t)⟩
  have ne : S.Nonempty := by
    let y (_ : Unit) := Classical.arbitrary A
    exact ⟨_, f.comp (Tensor.foldSites y), hf.comp (Tensor.foldSites_mono y),
      fun t => congrArg f (Tensor.foldSites_pad y t), rfl⟩
  let wire (i : A) : T := Tensor.wire F (.inl i) (.inr ()) 2
  let J (v : T → ℝ) := ∑ i, a i * sqrt ((log (max 1 (v (wire i))) / log 2) ^ 2 + τ ^ 2)
  have cont : Continuous J := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun v : T → ℝ => max 1 (v (wire i))) := by fun_prop
    have hl := h.log (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
    exact continuous_const.mul (((hl.div_const _).pow 2).add continuous_const).sqrt
  have eval (g : T →+* ℝ) (hg : Monotone g) : J g = ∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2) := by
    apply sum_congr rfl
    intro i _
    have hw : 1 ≤ g (wire i) := by simpa using hg (Tensor.one_le_wire F (.inl i) (.inr ()) (by decide : 0 < 2))
    rw [max_eq_right hw]
    rfl
  obtain ⟨_, ⟨g, hg, he, rfl⟩, hm⟩ := comp.exists_isMinOn ne cont.continuousOn
  refine ⟨g, hg, he, fun h hh he' => ?_⟩
  rw [← eval g hg, ← eval h hh]
  exact hm ⟨h, hh, he', rfl⟩

private def smooth (τ d : ℝ) := sqrt (d ^ 2 + τ ^ 2)

private theorem smooth_sq (τ d : ℝ) : smooth τ d ^ 2 = d ^ 2 + τ ^ 2 := sq_sqrt (by positivity)

private theorem smooth_bounds {τ d : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    τ ≤ smooth τ d ∧ smooth τ d ≤ 2 ∧ d + τ ^ 2 / 3 ≤ smooth τ d := by
  have hs : 0 ≤ smooth τ d := sqrt_nonneg _
  have h := smooth_sq τ d
  have hu : smooth τ d ≤ 2 := by nlinarith
  have hl : d ≤ smooth τ d := by nlinarith
  refine ⟨by nlinarith, hu, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3 - (smooth τ d + d) by linarith)]

private theorem tangent {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d) (x : ℝ) :
    2 * (a * smooth τ x - a * smooth τ d) ≤ (x / μ) ^ 2 - (d / μ) ^ 2 := by
  rw [div_pow, div_pow, ← sub_div, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : 2 * (a * smooth τ x - a * smooth τ d) * μ ^ 2 =
      2 * smooth τ d * (smooth τ x - smooth τ d) := by rw [← hμ]; ring
  rw [he]
  nlinarith only [sq_nonneg (smooth τ x - smooth τ d), smooth_sq τ x, smooth_sq τ d]

private theorem lower {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a * d - τ * a ≤ (d / μ) ^ 2 := by
  obtain ⟨h₁, _, h₂⟩ := smooth_bounds ht ht' hd hd'
  have hs : d ≤ smooth τ d := by nlinarith
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : (a * d - τ * a) * μ ^ 2 = (d - τ) * smooth τ d := by rw [← hμ]; ring
  rw [he]
  nlinarith only [smooth_sq τ d, mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_right hs (ht.le.trans h₁)]

/-- A common positive compact range of weights works for every
ordinary spectral point. -/
theorem choose_weights (a : A → ℝ) (ha : ∀ i, 0 < a i) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧
        ∃ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) ∧
          (∀ i, radius g i + τ ^ 2 / 3 ≤ a i * μ i ^ 2) ∧
          (∑ i, a i * radius g i) - τ * (∑ i, a i) ≤ ∑ i, (radius g i / μ i) ^ 2 ∧
          ∀ h : Extended F A →+* ℝ, Monotone h → (∀ t, h (Tensor.pad Unit t) = f t) →
            (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2 := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image a univ_nonempty
  obtain ⟨k, _, hk⟩ := univ.exists_max_image a univ_nonempty
  refine ⟨sqrt (τ / a k), sqrt (2 / a j), sqrt_pos.mpr (div_pos ht (ha k)),
    sqrt_pos.mpr (div_pos (by norm_num) (ha j)), fun f hf => ?_⟩
  obtain ⟨g, hg, he, hm⟩ := minimize f hf a τ
  let d := radius g
  have h₀ (i : A) : 0 ≤ d i := Tensor.dist_nonneg g hg _ _
  have h₁ (i : A) : d i ≤ 1 := Tensor.dist_le_one g hg _ _
  have hs (i : A) := smooth_bounds ht ht' (h₀ i) (h₁ i)
  let μ (i : A) := sqrt (smooth τ (d i) / a i)
  have hp (i : A) : 0 < smooth τ (d i) / a i := div_pos (ht.trans_le (hs i).1) (ha i)
  have hμ (i : A) : a i * μ i ^ 2 = smooth τ (d i) := by
    unfold μ
    rw [sq_sqrt (hp i).le, mul_div_cancel₀ _ (ha i).ne']
  refine ⟨g, hg, he, μ, fun i => ?_, fun i => ?_, ?_, fun h hh he' => ?_⟩
  · constructor
    · exact sqrt_le_sqrt (div_le_div₀ (ht.le.trans (hs i).1) (hs i).1 (ha i) (hk i (mem_univ i)))
    · exact sqrt_le_sqrt (div_le_div₀ (by norm_num) (hs i).2.1 (ha j) (hj i (mem_univ i)))
  · rw [hμ]
    exact (hs i).2.2
  · rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => lower (sqrt_pos.mpr (hp i)) (hμ i) ht ht' (h₀ i) (h₁ i)
  · have hi := sum_le_sum (fun i (_ : i ∈ univ) =>
      tangent (sqrt_pos.mpr (hp i)) (hμ i) (radius h i))
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at hi
    have hmin : (∑ i, a i * smooth τ (d i)) ≤ ∑ i, a i * smooth τ (radius h i) := hm h hh he'
    exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sub_nonneg.mpr hmin)).trans hi)

end Unification.OmegaNetworks.Compression.Routing.Center
end

/-!
# Uniform distance tests for weighted budgets

Penalties are squared rescaling factors. The new site pays the largest
allowed penalty. Since its probe energy is at most the optimizer scale,
this adds only a bounded term to the logarithmic error.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Center
open Spectral Real Filter Finset Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def price (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ) := log (f (sphereTensor z e))

private def penalty (μ : A → ℝ) (U : ℝ) (n : ℕ) (i : A ⊕ Unit) :=
  (Sum.elim μ (fun _ => U) i) ^ 2 * entropy ^ 2 / (2 * n)

omit [DecidableEq A] in
private theorem value_eq (f : Tensor F A →+* ℝ) (z : A → F) (μ : A → ℝ)
    (U : ℝ) (n : ℕ) (e : A → ℕ) :
    Budget.value (price f z) μ n e =
      log (f (sphereTensor z e)) - ∑ i, penalty μ U n (.inl i) * (e i : ℝ) := by
  unfold Budget.value price
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [penalty, Sum.elim_inl, mul_pow, width_sq]
  ring

private theorem weighted_cost (R U v : ℝ) (hR : 0 < R) (hv : 0 < v) (hU : v ≤ U)
    {n a q : ℕ} (hn : 1 ≤ (n : ℝ)) (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    v ^ 2 * entropy ^ 2 / (2 * n) * (Sphere.width q a - a) + U ^ 2 * entropy ^ 2 / (2 * n) * q ≤
      v ^ 2 * Routing.width a * Routing.width q / n + U ^ 2 * entropy ^ 2 * (sqrt R + 4) := by
  have hc := (probe_cost R hR hn ha hq).2
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hU 2)
    (show 0 ≤ entropy ^ 2 * (sqrt R + 3) * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show (q : ℝ) ≤ n by exact_mod_cast hq)
    (show 0 ≤ U ^ 2 * entropy ^ 2 by positivity)
  have h₄ : 0 ≤ v ^ 2 * entropy ^ 2 * q := by positivity
  have h₅ : 0 ≤ U ^ 2 * entropy ^ 2 * (sqrt R + 4) * n := by positivity
  field_simp
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem weighted_control (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) {l U R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) → ∀ e : A → ℕ,
      (∀ a, Budget.value (price f z) μ n a ≤ Budget.value (price f z) μ n e) →
      (∀ i, (e i : ℝ) ≤ R * (n : ℝ) ^ 2) → sphereForm z e ≠ 0 →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∀ i q, q ≤ n → radius g i / μ i * log (Fintype.card (Level 1 q)) ≤
          μ i * Routing.width (e i) / n * entropy * sqrt q + C * log n := by
  let c := U ^ 2 * entropy ^ 2 * (sqrt R + 4)
  let C := ((Fintype.card A + 12) * 4 + c) / l
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  obtain ⟨hn, hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  intro f hf μ hμ e he hbudget hne
  have hμpos i := hl.trans_le (hμ i).1
  let t := penalty μ U n
  have ht (i) : 0 ≤ t i ∧ t i ≤ t (.inr ()) := by
    refine ⟨by unfold t penalty; positivity, ?_⟩
    cases i with
    | inr i => rfl
    | inl i =>
      simp only [t, penalty, Sum.elim_inl, Sum.elim_inr]
      have := hμpos i
      gcongr
      exact (hμ i).2
  let B := Budget.value (price f z) μ n e
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t (.inl i) * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply sub_le_iff_le_add.mp
    rw [← value_eq f z μ U n a]
    exact he a
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨g, hg, hgf, fun i q hq => ?_⟩
  have hw := width_nonneg (e i)
  have hm := hμpos i
  have h₀ := entropy_pos
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    positivity
  have heM (j : A) : e j ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget j).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  have hlim := (probe_cost R hR hn (hbudget i) hq).1
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M :=
    Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B t (fun i => (ht i).1) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  unfold B at hp
  rw [value_eq f z μ U n e] at hp
  have hh := weighted_cost R U (μ i) hR hm (hμ i).2 hn (hbudget i) hq
  have hcoeff : (Fintype.card A + 12) * 4 + c ≤ μ i * C :=
    (mul_div_cancel₀ _ hl.ne').symm.le.trans (mul_le_mul_of_nonneg_right (hμ i).1 hC)
  have hk := mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans hnlog)
  have hcost := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Fintype.card A : ℝ) + 12 by positivity)
  have herr := mul_le_mul_of_nonneg_left hnlog hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_assoc _ entropy, ← Routing.width]
  unfold radius
  simp only [t, penalty, Sum.elim_inl, Sum.elim_inr] at hp
  unfold c at herr hk
  simp only [div_eq_mul_inv] at hp hh ⊢
  linarith only [hp, hh, hk, hcost, herr]

end Unification.OmegaNetworks.Compression.Routing.Center
end

/-!
# Uniform prescribed widths

A smoothed minimizing extension sets the weights of the quadratic
optimization. Its strict slack absorbs the uniform error in the
optimizing widths. The price and width bounds use natural logarithms.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Sphere Spectral Filter Finset Center

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem transport_bound (f : Tensor F A →+* ℝ) (g : Extended F A →+* ℝ)
    (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    (z : A → F) (μ : A → ℝ) (hμ : ∀ i, 0 < μ i) (e : A → ℕ) :
    Center.price f z e ≤ ∑ i, (radius g i / μ i) * (μ i * width (e i)) := by
  have h := Tensor.preparation hg (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e))
  rw [hgf] at h
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, div_mul_cancel₀ _ (hμ i).ne']
  exact mul_le_mul_of_nonneg_left (entropy_bound _) (Tensor.dist_nonneg g hg _ _)

omit [DecidableEq A] in
private theorem cost_zero (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ)
    (h : sphereForm z e = 0) : Center.price f z e = 0 := by
  have ht : sphereTensor z e = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : States 1 e, (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)).coeff v = 0
    simp [h]
  simp [Center.price, ht]

/-- Uniformity in both the price and a compact range of penalties. -/
private theorem profile (hE : WeightedExtension F) (hW : WireProbe F) (z : A → F)
    (hz : Function.Injective z) {l U η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ (g : Extended F A →+* ℝ), Monotone g → (∀ T, g (Tensor.pad Unit T) = f T) →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) →
        (∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
          (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2) →
        ∃ e : A → ℕ, (∀ i, μ i * width (e i) / n ≤ radius g i / μ i + η) ∧
          ∑ i, (radius g i / μ i) ^ 2 ≤ Center.price f z e / n + η ^ 2 + Fintype.card A * (1 / l) * η := by
  let D₀ := Fintype.card A * (1 / l) ^ 2
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  let R := 4 * (D₀ + 1) / (l * entropy) ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos (mul_pos hl entropy_pos))
  obtain ⟨C, ht⟩ := weighted_control (U := U) hE hW z hz hl hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and ht)
  filter_upwards [uniform_gap (I := A) D₀ (2 * (D₀ + 1)) C (by positivity) N (η ^ 2) (by positivity)]
    with n hn
  intro f hf g hg hgf μ hμ hvar
  let r i := radius g i / μ i
  let D := ∑ i, r i ^ 2
  have hp i := hl.trans_le (hμ i).1
  have hr (i : A) : 0 ≤ r i ∧ r i ≤ 1 / l :=
    ⟨div_nonneg (Tensor.dist_nonneg g hg _ _) (hp i).le,
      div_le_div₀ zero_le_one (Tensor.dist_le_one g hg _ _) hl (hμ i).1⟩
  have hD : D ≤ D₀ := by
    simpa [D, D₀] using sum_le_card_nsmul univ (fun i => r i ^ 2) ((1 / l) ^ 2)
      (fun i _ => pow_le_pow_left₀ (hr i).1 (hr i).2 2)
  have hprice : 0 ≤ Center.price f z (fun _ => 0) := by
    unfold Center.price
    generalize sphereTensor z (fun _ => 0) = T
    by_cases hT : T = 0
    · simp [hT]
    exact Real.log_nonneg (Tensor.value_one_le hf hT)
  have trans := transport_bound f g hg hgf z μ hp
  choose e he using Budget.maximizer trans hD hl (fun i => (hμ i).1) z hprice (cost_zero f z)
  let w (m : ℕ) i := μ i * width (e m i) / m
  let B (m : ℕ) := Budget.value (Center.price f z) μ m (e m)
  have bound (m : ℕ) (hm : 0 < m) (i : A) :
      w m i ≤ 2 * (D₀ + 1) ∧ (e m i : ℝ) ≤ R * (m : ℝ) ^ 2 :=
    Budget.bounds trans hD hl (fun j => (hμ j).1) m hm (e m) (he m hm).1 i
  have hb : D < 2 * (B n / n) + η ^ 2 := by
    refine hn D w B hD (fun m hm => (he m (hN m hm).1).1) ?_ ?_ ?_
    · intro m hm i
      exact ⟨div_nonneg (mul_nonneg (hp i).le (width_nonneg _)) (by positivity),
        (bound m (hN m hm).1 i).1⟩
    · intro m hm
      obtain ⟨hpos, htest⟩ := hN m hm
      obtain ⟨_, hne, hmax⟩ := he m hpos
      obtain ⟨q, hq, hqf, hdist⟩ := htest f hf μ hμ (e m) hmax (fun i => (bound m hpos i).2) hne
      exact ⟨fun i => radius q i / μ i, fun i => div_nonneg (Tensor.dist_nonneg q hq _ _) (hp i).le,
        hvar q hq hqf, hdist⟩
    · intro m hm
      unfold w B
      rw [Budget.increment (p := Center.price f z) _ _ (hN m hm).1]
      gcongr
      exact (he (m + 1) (by omega)).2.2 _
  have hs : 2 * (B n / n) + ∑ i, (w n i - r i) ^ 2 ≤ D := Budget.squares trans n (e n)
  have hi (i : A) : w n i ≤ r i + η ∧ r i ≤ w n i + η := by
    have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (w n j - r j)) (mem_univ i)
    constructor <;> nlinarith only [this, hs, hb, hη]
  refine ⟨e n, fun i => (hi i).1, ?_⟩
  have hi' (i : A) : r i ^ 2 ≤ w n i ^ 2 + 2 * (1 / l) * η := by
    nlinarith only [mul_le_mul_of_nonneg_left (hi i).2 (hr i).1,
      mul_le_mul_of_nonneg_right (hr i).2 hη.le, sq_nonneg (w n i - r i)]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => hi' i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  have heq : B n / n = Center.price f z (e n) / n - (∑ i, w n i ^ 2) / 2 := Budget.normalize n (e n)
  change D ≤ _
  unfold D at hb ⊢
  linarith only [hh, heq, hb, sq_nonneg η]

/-- At all sufficiently large scales, every spectral point respects a
sphere within the prescribed caps whose log price approaches the
transport cost of the caps at a single extended site. -/
theorem prescribed_widths (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) (a : A → ℝ) (ha : ∀ i, 0 < a i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∃ e : A → ℕ, (∀ i, width (e i) ≤ n * a i) ∧
          n * ((∑ i, a i * Tensor.dist g (.inl i) (.inr ())) - ε) ≤ Real.log (f (sphereTensor z e)) := by
  let S := ∑ i, a i
  have hS : 0 ≤ S := sum_nonneg fun i _ => (ha i).le
  let τ := min 1 (ε / 2 / (S + 1))
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  have ht' : τ * S ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < S + 1)).mp (show τ ≤ ε / 2 / (S + 1) from min_le_right _ _)
    linarith
  obtain ⟨l, U, hl, hU, weights⟩ := choose_weights (F := F) a ha ht (min_le_left _ _)
  let B := Fintype.card A * (1 / l)
  have hB : 0 ≤ B := by unfold B; positivity
  let η := min 1 (min (τ ^ 2 / 3 / U) (ε / 2 / (B + 1)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hslack : η * U ≤ τ ^ 2 / 3 :=
    (le_div_iff₀ hU).mp ((min_le_right _ _).trans (min_le_left _ _))
  have herr : η ^ 2 + B * η ≤ ε / 2 := by
    have hm : η ≤ 1 := min_le_left _ _
    have hh : η * (B + 1) ≤ ε / 2 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  filter_upwards [profile (U := U) hE hW z hz hl hη, eventually_gt_atTop 0] with n hp hn
  intro f hf
  obtain ⟨g, hg, he, μ, hμ, hs, hlow, hvar⟩ := weights f hf
  obtain ⟨e, hw, hc⟩ := hp f hf g hg he μ hμ hvar
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨g, hg, he, e, fun i => ?_, ?_⟩
  · have hm := hl.trans_le (hμ i).1
    have hi := mul_le_mul_of_nonneg_right (hw i) hm.le
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at hi
    rw [mul_comm, ← div_le_iff₀ hn']
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      _ = μ i * width (e i) / n * μ i := by ring
      _ ≤ radius g i + η * μ i := hi
      _ ≤ radius g i + τ ^ 2 / 3 :=
        add_le_add_right ((mul_le_mul_of_nonneg_left (hμ i).2 hη.le).trans hslack) _
      _ ≤ _ := hs i
  · rw [mul_comm, ← le_div_iff₀ hn']
    change (∑ i, a i * radius g i) - ε ≤ Center.price f z e / n
    unfold S at ht'
    unfold B at herr
    linarith only [hc, hlow, ht', herr]

end Unification.OmegaNetworks.Compression.Routing
end
