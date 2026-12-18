-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRecovery
import Mathlib.Algebra.BigOperators.Field

/-!
# Weighted quadratic budgets

A transport bound implies coercivity, hence a maximizing nonzero form at
every positive scale. The normalized deficit dominates the sum of squared
distances of the rescaled widths from their targets.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.Budget
open Sphere Spectral Filter Finset

variable {A F : Type} [Fintype A] [Field F]

def value (p : (A → ℕ) → ℝ) (μ : A → ℝ) (n : ℕ) (e : A → ℕ) : ℝ :=
  p e - (∑ i, (μ i * Routing.width (e i)) ^ 2) / (2 * n)

variable {p : (A → ℕ) → ℝ} {μ r : A → ℝ}

theorem normalize (n : ℕ) (e : A → ℕ) :
    value p μ n e / n = p e / n - (∑ i, (μ i * Routing.width (e i) / n) ^ 2) / 2 := by
  unfold value
  simp only [div_pow, ← sum_div]
  ring

theorem increment (e : A → ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ i, (μ i * Routing.width (e i) / n) ^ 2) * ((n : ℝ) / (n + 1)) =
      2 * (value p μ (n + 1) e - value p μ n e) := by
  simp only [value, div_pow, ← sum_div, Nat.cast_add, Nat.cast_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable (ht : ∀ e, p e ≤ ∑ i, r i * (μ i * Routing.width (e i)))
include ht

theorem squares (n : ℕ) (e : A → ℕ) :
    2 * (value p μ n e / n) + ∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2 ≤ ∑ i, r i ^ 2 := by
  rw [normalize]
  have hb : p e / n ≤ ∑ i, r i * (μ i * Routing.width (e i) / n) := by
    simp only [← mul_div_assoc, ← sum_div]
    exact div_le_div_of_nonneg_right (ht e) (by positivity)
  have he : (∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2) =
      (∑ i, (μ i * Routing.width (e i) / n) ^ 2) -
        2 * (∑ i, r i * (μ i * Routing.width (e i) / n)) + ∑ i, r i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith only [he, hb]

variable {D l : ℝ} (hD : ∑ i, r i ^ 2 ≤ D) (hl : 0 < l) (hμ : ∀ i, l ≤ μ i)
include hD hl hμ

theorem bounds (n : ℕ) (hn : 0 < n) (e : A → ℕ) (he : 0 ≤ value p μ n e) (i : A) :
    μ i * Routing.width (e i) / n ≤ 2 * (D + 1) ∧
      (e i : ℝ) ≤ (4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2 := by
  have hs := (squares ht n e).trans hD
  have hp : 0 ≤ value p μ n e / n := div_nonneg he (by positivity)
  have hd := (single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (r j)) (mem_univ i)).trans hD
  have hw := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (μ j * Routing.width (e j) / n - r j))
    (mem_univ i)
  have hb : (μ i * Routing.width (e i) / (n : ℝ)) ^ 2 ≤ 4 * D := by
    nlinarith only [hs, hp, hd, hw, sq_nonneg (μ i * Routing.width (e i) / n - 2 * r i)]
  constructor
  · nlinarith only [hb, sq_nonneg (μ i * Routing.width (e i) / n - 1)]
  · rw [div_pow, mul_pow, width_sq, div_le_iff₀ (by positivity)] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (mul_pos hl entropy_pos))]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hμ i) 2)
      (show 0 ≤ entropy ^ 2 * (e i : ℝ) by positivity)
    nlinarith only [hb, h, sq_nonneg (n : ℝ)]

theorem maximizer (z : A → F) (hp : 0 ≤ p (fun _ => 0))
    (hzero : ∀ e, sphereForm z e = 0 → p e = 0) (n : ℕ) :
    ∃ e : A → ℕ, 0 < n → 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0 ∧
      ∀ a, value p μ n a ≤ value p μ n e := by
  by_cases hn : 0 < n
  swap
  · exact ⟨fun _ => 0, fun hh => (hn hh).elim⟩
  let N := ⌊(4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2⌋₊
  let S := {e | 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0}
  have hS : S.Finite := by
    apply (Set.Finite.pi' (fun _ : A => Set.finite_Iic N)).subset
    exact fun e he i => Nat.le_floor (bounds ht hD hl hμ n hn e he.1 i).2
  have he : S.Nonempty := by
    refine ⟨fun _ => 0, ?_, sphereForm_vacuum z⟩
    simpa [value, Routing.width] using hp
  obtain ⟨e, ⟨hpos, hne⟩, hmax⟩ := S.exists_max_image (value p μ n) hS he
  refine ⟨e, fun _ => ⟨hpos, hne, fun a => ?_⟩⟩
  by_cases ha : 0 ≤ value p μ n a
  swap
  · exact (le_of_not_ge ha).trans hpos
  by_cases hz : sphereForm z a = 0
  · refine le_trans ?_ hpos
    rw [value, hzero a hz, zero_sub, neg_nonpos]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · exact hmax _ ⟨ha, hz⟩

end Unification.OmegaNetworks.Compression.Routing.Budget
end

/-!
# Distance tests from a synchronized extension and wire recovery

Use the same extended price for all site probes. A cubic energy cutoff
absorbs the bounded quadratic optimizer budgets. The logarithm of the
polynomial overhead in the recovered wire is then logarithmic in the
optimizer scale.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Sphere Spectral Real Filter Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y]

theorem probe_cost (R : ℝ) (hR : 0 < R) {n a q : ℕ} (hn : 1 ≤ (n : ℝ))
    (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    Sphere.width q a ≤ (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ∧
      entropy ^ 2 * (Sphere.width q a + q - a) ≤
        2 * width a * width q + entropy ^ 2 * (sqrt R + 3) * n := by
  have hnq : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hs : sqrt (a : ℝ) ≤ sqrt R * n :=
    sqrt_le_iff.mpr ⟨by positivity, by rwa [mul_pow, sq_sqrt hR.le]⟩
  have ht : sqrt (q : ℝ) ≤ (n : ℝ) := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hh := pow_le_pow_left₀ (show 0 ≤ sqrt (q : ℝ) + sqrt (a : ℝ) + 1 by positivity)
    (show sqrt (q : ℝ) + sqrt (a : ℝ) + 1 ≤ (sqrt R + 2) * n by linarith) 2
  unfold Sphere.width
  constructor
  · nlinarith only [hh, sqrt_nonneg q, sqrt_nonneg a]
  · have hk : (sqrt q + sqrt a) ^ 2 + (sqrt q + sqrt a) + q - a ≤
        2 * sqrt a * sqrt q + (sqrt R + 3) * n := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg q), sq_sqrt (Nat.cast_nonneg a), hnq, hs, ht]
    unfold width
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg entropy)]

omit [DecidableEq A] in
private theorem value_pos {f : Tensor F A →+* ℝ} (hf : Monotone f) {z : A → F} {e : A → ℕ}
    (he : sphereForm z e ≠ 0) : 0 < f (sphereTensor z e) := by
  refine zero_lt_one.trans_le (Tensor.value_one_le hf ?_)
  intro ht
  apply he
  funext v
  simpa using (Tensor.ofRaw_eq_zero _).mp ht v

omit [DecidableEq A] in
private theorem objective_eq (f : Tensor F A →+* ℝ) (d : ℝ) (z : A → F) (n : ℕ) (e : A → ℕ) :
    objective (Tensor.values d f) z n e =
      d * log (f (sphereTensor z e)) - entropy ^ 2 / (2 * n) * ∑ i, (e i : ℝ) := by
  simp only [objective, spherePrice, tablePrice, Tensor.values, width_sq, ← mul_sum]
  rw [mul_assoc, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  unfold sphereTensor
  ring

omit [Nonempty A] in
private theorem sum_added (t : A ⊕ Unit → ℝ) (e : A → ℕ) (i : A) (h q : ℕ) :
    ∑ j : A ⊕ Unit, t j * ((Sum.elim (Function.update e i h) (fun _ => q) j : ℕ) : ℝ) =
      (∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i + t (.inl i) * h + t (.inr ()) * q := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => t (.inl j) * (e j : ℝ)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, t (.inl j) * ((Function.update e i h j : ℕ) : ℝ) = ∑ j ∈ univ.erase i, t (.inl j) * (e j : ℝ) :=
    sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he, Function.update_self, add_sub_cancel_right]

theorem probe_log (hW : WireProbe F) {f : Tensor F A →+* ℝ} (hf : Monotone f)
    {g : Tensor F (A ⊕ Unit) →+* ℝ} (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    {z : A → F} (hz : Function.Injective z) (B : ℝ) (t : A ⊕ Unit → ℝ) (ht : ∀ i, 0 ≤ t i) (M : ℕ)
    (hg' : ∀ s ∉ Set.range z, ∀ e : A ⊕ Unit → ℕ, (∀ j, e j ≤ M) →
      g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
        ((M : ℝ) + 2) ^ (Fintype.card A + 8) * exp (B + ∑ j, t j * (e j : ℝ)))
    (e : A → ℕ) (he : sphereForm z e ≠ 0) (i : A) (q : ℕ)
    (hA : Fintype.card A ≤ M) (heM : ∀ j, e j ≤ M)
    (hH : ⌊Sphere.width q (e i)⌋₊ ≤ M) (hq : q ≤ M) (hq' : 0 < Fintype.card (Level 1 q)) :
    log (f (sphereTensor z e)) + Tensor.dist g (.inl i) (.inr ()) * log (Fintype.card (Level 1 q)) ≤
      (Fintype.card A + 12) * log (M + 2) + B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q) := by
  let H := ⌊Sphere.width q (e i)⌋₊
  let p := (M : ℝ) + 2
  let b := B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q)
  let D := Fintype.card A + 8
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨T, hT, hcard, hw⟩ := hW A z hz e i q
  have hTC : (T.card : ℝ) ≤ p ^ 3 := by
    have hs : (∑ j, e j) ≤ M * M := calc
      _ ≤ Fintype.card A * M := by simpa using sum_le_card_nsmul univ e M (fun j _ => heM j)
      _ ≤ M * M := Nat.mul_le_mul_right M hA
    have hc : T.card ≤ (M + 2) ^ 3 := calc
      _ ≤ 1 + M * (M * M + M + M) := hcard.trans (by gcongr)
      _ ≤ _ := by ring_nf; omega
    unfold p
    exact_mod_cast hc
  let X (h : ℕ) (s : F) : Tensor F (A ⊕ Unit) := sphereTensor (Sum.elim z (fun _ => s))
    (Sum.elim (Function.update e i h) (fun _ => q))
  have hs (h : ℕ) (hh : h ∈ range (H + 1)) (s : F) (hs : s ∈ T) : g (X h s) ≤ p ^ D * exp b := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hh)
    have hle' : (h : ℝ) ≤ Sphere.width q (e i) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by unfold Sphere.width; positivity))
    apply (hg' s (hT s hs) _ ?_).trans
    · rw [sum_added]
      unfold p D b
      gcongr
      exact ht _
    · rintro (j | _)
      · change Function.update e i h j ≤ M
        by_cases hji : j = i
        · simpa [hji] using hle.trans hH
        · simpa [hji] using heM j
      · exact hq
  have hh : (H : ℝ) + 1 ≤ p := by unfold p; exact_mod_cast (show H + 1 ≤ M + 2 by omega)
  have hw' : f (sphereTensor z e) * (Fintype.card (Level 1 q) : ℝ) ^ Tensor.dist g (.inl i) (.inr ()) ≤
      p ^ (D + 4) * exp b := by
    calc
      _ ≤ ∑ h ∈ range (H + 1), ∑ s ∈ T, g (X h s) := by
        have hb := hg hw
        rw [g.map_mul, hgf, Tensor.price_wire g hg _ _ hq'] at hb
        simpa only [map_sum] using hb
      _ ≤ ∑ _ ∈ range (H + 1), ∑ _ ∈ T, p ^ D * exp b :=
        sum_le_sum (fun h hh => sum_le_sum (hs h hh))
      _ = ((H : ℝ) + 1) * (T.card * (p ^ D * exp b)) := by simp
      _ ≤ p * (p ^ 3 * (p ^ D * exp b)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have h₁ := value_pos hf he
  have h₂ : (0 : ℝ) < Fintype.card (Level 1 q) := by exact_mod_cast hq'
  have h := log_le_log (by positivity) hw'
  rw [log_mul (by positivity) (by positivity), log_rpow h₂, log_mul (by positivity) (by positivity),
    log_pow, log_exp] at h
  unfold p D b at h
  push_cast at h
  linarith only [h]

theorem probe_window (R : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 ≤ log n ∧ ∃ M : ℕ, n ≤ M ∧ k ≤ M ∧
      (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M ∧ log ((M : ℝ) + 2) ≤ 4 * log n := by
  filter_upwards [eventually_ge_atTop (k), eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((sqrt R + 2) ^ 2),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hnA hn₂ hnR hnlog
  have hn : 0 < (n : ℝ) := by positivity
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn₂
  let M := n ^ 3
  have hnM : n ≤ M := Nat.le_self_pow (by decide) _
  have hcap : (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M := by
    unfold M
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))]
  have hlog : log ((M : ℝ) + 2) ≤ 4 * log n := by
    have h : (M : ℝ) + 2 ≤ (n : ℝ) ^ 4 := by
      have := (Nat.cast_le (α := ℝ)).mpr hnM
      unfold M at this ⊢
      push_cast at this ⊢
      nlinarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg hn.le 3), hn', this]
    simpa using log_le_log (by positivity) h
  exact ⟨by linarith, hnlog, M, hnM, hnA.trans hnM, hcap, hlog⟩

theorem controlled_of_probes (hV : VarianceTest F Y) (hE : BoundedExtension F)
    (hW : WireProbe F) (hS : SpectralSpace F Y) : Controlled F Y := by
  intro A _ _ _ x o ho z hz
  by_cases hzero : (∑ i, dist o (x i) ^ 2) ≤ 0
  · obtain ⟨P, _, hp⟩ := hS A x
    refine ⟨P, hp, fun _ _ => ⟨0, ?_⟩⟩
    filter_upwards with n
    intro e _ _ _
    refine ⟨fun _ => 0, fun _ => le_rfl, by simpa using hzero, fun i g _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) (by positivity)
  let i₀ : A := Classical.arbitrary A
  have : Nontrivial A := by
    by_contra hn
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    have hx (i : A) : x i = x i₀ := congrArg x (Subsingleton.elim _ _)
    have hy := ho (x i₀)
    simp [hx] at hy
    exact hzero (by simp [hx, hy])
  obtain ⟨d, hd, f, hf, hP, hvar⟩ := hV A x o ho
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with hd | hd
    · let y (_ : Unit) := i₀
      have hh := hvar (f.comp (Tensor.foldSites y)) (hf.comp (Tensor.foldSites_mono y))
        (fun T => congrArg f (Tensor.foldSites_pad y T))
      exact (hzero (by simpa [← hd] using hh)).elim
    · exact hd
  refine ⟨Tensor.values d f, hP, fun R hR => ?_⟩
  let c := entropy ^ 2 * (sqrt R + 3) / 2
  let C := d * (Fintype.card A + 12) * 4 + c
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  intro e he hbudget hne
  obtain ⟨hn', hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  have hn : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have heM (i : A) : e i ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget i).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  let B := objective (Tensor.values d f) z n e / d
  let t := entropy ^ 2 / (2 * n) / d
  have ht : 0 ≤ t := by unfold t; positivity
  have hdt : d * t = entropy ^ 2 / (2 * n) := mul_div_cancel₀ _ hd'.ne'
  have hB : d * B = objective (Tensor.values d f) z n e := mul_div_cancel₀ _ hd'.ne'
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply (mul_le_mul_iff_right₀ hd').mp
    rw [← mul_sum, mul_add, hB, ← mul_assoc, hdt]
    have := he a
    rw [objective_eq] at this
    linarith only [this]
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨fun i => d * Tensor.dist g (.inl i) (.inr ()),
    fun i => mul_nonneg hd (Tensor.dist_nonneg g hg _ _), hvar g hg hgf, fun i q hq => ?_⟩
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) hn.le)
      (mul_nonneg hC (zero_le_one.trans hnlog))
  obtain ⟨hlim, hw⟩ := probe_cost R hR (by linarith : 1 ≤ (n : ℝ)) (hbudget i) hq
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M := by
    exact Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B (fun _ => t) (fun _ => ht) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  simp only [← mul_sum, ← mul_sub, ← mul_add] at hp
  have hp' := mul_le_mul_of_nonneg_left hp hd
  rw [mul_add, mul_add, mul_add, hB, objective_eq, ← mul_assoc d t, hdt] at hp'
  have hh : entropy ^ 2 / (2 * n) * (Sphere.width q (e i) + q - e i) ≤
      width (e i) * width q / n + c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold c
    refine hw.trans_eq ?_
    field_simp
  have hl := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d * (Fintype.card A + 12) by positivity)
  have he' := mul_le_mul_of_nonneg_left hnlog hc
  unfold C
  linarith only [hp', hh, hl, he']

end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral

/-- A price extension with a separate energy penalty at each site. -/
def WeightedExtension (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B : ℝ) (t : A ⊕ Unit → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ))) →
    ∀ M : ℕ, ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧
      (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ (s : F), s ∉ Set.range z → ∀ e : A ⊕ Unit → ℕ, (∀ i, e i ≤ M) →
        g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
          ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e i : ℝ))

theorem WeightedExtension.uniform {F : Type} [Field F] (h : WeightedExtension F) :
    BoundedExtension F := by
  intro A _ _ _ f hf z hz B t ht
  exact h A f hf z hz B (fun _ => t) (fun _ => ⟨ht, le_rfl⟩)

end Unification.OmegaNetworks.Compression.Routing
end

/-! Simultaneous price bounds for one moving sphere insertion. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral Sphere Finset Polynomial
open scoped Classical

variable {A F : Type} [Field F] [Fintype A]

private theorem regular_denominator (a : A → Fin 2 → F) (s : F)
    (h : Function.Injective (fun i => position (a i) s 1)) :
    denominator (directions a) s 1 ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun d hd => ?_
  rcases mem_insert.mp hd with hnone | hm
  · simp [linearFactor, hnone]
  obtain ⟨_, hk, rfl⟩ := mem_image.mp hm
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hk
  have hi := through_left (a i) (a j)
  have hj := through_right (a i) (a j)
  generalize through (a i) (a j) = k at *
  obtain ⟨_ | d, t⟩ := k
  · exact one_ne_zero
  intro he
  have hs : s = -d := by simpa [linearFactor, add_eq_zero_iff_eq_neg] using he
  apply (mem_filter.mp hij).2
  apply h
  simpa [projection, position, hs, sub_eq_add_neg, add_comm, mul_comm] using hi.trans hj.symm

variable [Nonempty A]

private theorem scalar_le (X : A → Type) [∀ i, Fintype (X i)]
    (T U : (∀ i, X i) → F) (c : F) (h : ∀ v, T v = c * U v) :
    Tensor.ofRaw (Raw.ofTable X T) ≤ Tensor.ofRaw (Raw.ofTable X U) := by
  simpa using Tensor.span_le X T (fun _ : Unit => U) (fun _ => c) (by simp [h])

omit [Nonempty A] in
private theorem movingFamily (z : A → F) (hz : Function.Injective z) (e : A ⊕ Unit → ℕ) :
    ∃ p : States 1 e → F[X], ∀ s ∉ Set.range z,
      Prices.evalFamily (fun i => Level 1 (e i)) p s = sphereTensor (Sum.elim z (fun _ => s)) e := by
  let a : A ⊕ Unit → Fin 2 → F := Sum.elim (fun i => ![0, z i]) (fun _ => ![1, 0])
  refine ⟨fun v => correlatorPoly a (X : F[X]) 1 (inputs v), fun s hs => ?_⟩
  let t := Sum.elim z (fun _ : Unit => s)
  have he (i) : position (a i) s 1 = t i := by cases i <;> simp [a, position, t]
  have hi : Function.Injective t := by
    rintro (i|⟨⟩) (j|⟨⟩) h
    · exact congrArg Sum.inl (hz h)
    · exact (hs ⟨i, h⟩).elim
    · exact (hs ⟨j, h.symm⟩).elim
    · rfl
  have hd := regular_denominator a s (by simpa only [he] using hi)
  let c := denominator (directions a) s 1 ^ ((∑ i, e i) / 2)
  have hc : c ≠ 0 := pow_ne_zero _ hd
  have eqn (v : States 1 e) :
      (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s = c * sphereForm t e v := by
    have h := correlator_map (aeval s) a (X : F[X]) 1 (inputs v)
    simp only [aeval_X, map_one, correlator_specialize _ _ _ hd, he, weight_inputs] at h
    simpa [c, sphereForm] using h
  refine le_antisymm (scalar_le _ _ _ c eqn) (scalar_le _ _ _ c⁻¹ fun v => ?_)
  change sphereForm t e v = c⁻¹ * (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s
  rw [eqn, inv_mul_cancel_left₀ hc]

theorem BoundedForms.weighted (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    WeightedExtension F := by
  intro A _ _ _ f hf z hz B t ht he M
  let I := {e : A ⊕ Unit → ℕ // ∀ i, e i ≤ M}
  let X (e : I) (i) := Level 1 (e.1 i)
  let p (e : I) := ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e.1 i : ℝ))
  choose P hP using fun i : I => movingFamily z hz i.1
  obtain ⟨g, hg, hext, hbound⟩ := sync A I f hf (univ.image z) X P p (by
    intro s hs w T hT
    have hs' : s ∉ Set.range z := by simpa using hs
    have hh := h A f hf z hz B t ht he s hs' M
      (w.map Subtype.val) (by
        intro e he
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        exact v.2) T
    simp only [List.map_map, Function.comp_def] at hh
    apply hh
    simpa only [X, hP _ s hs'] using hT)
  refine ⟨g, hg, hext, fun s hs e he => ?_⟩
  have eq := hP ⟨e, he⟩ s hs
  change Prices.evalFamily (X ⟨e, he⟩) (P ⟨e, he⟩) s = sphereTensor _ e at eq
  rw [← eq]
  exact hbound ⟨e, he⟩ s (by simpa using hs)

theorem BoundedForms.extension (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    BoundedExtension F := (h.weighted sync).uniform

end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices

namespace Atlas
variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S]

variable {X : Type*} [MetricSpace X] (A : Atlas K X) [Nonempty S]

include A in
theorem space : Routing.SpectralSpace K X :=
  fun _ _ _ _ x => ⟨A.price x, A.wire x, fun _ _ h => A.realized x h⟩

theorem represents (x : S → X) : Routing.Represents K (A.price x) x := by
  refine ⟨A.wire x, fun _ _ _ _ z _ _ h => ?_⟩
  rw [← A.place]
  exact A.realized _ h

end Atlas
end Unification.OmegaNetworks.Compression.Prices
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral Filter Topology

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

variable (K S) in
omit [Nonempty S] in
theorem realize_zero :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K (0 : Tensor K S → ℝ) x := by
  have eq0 (a b : Unit) : dist a b = 0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
  have H (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (y : T → Unit)
      (D : ℝ) (hD : 0 < D) : Realized y (0 : Tensor K T → ℝ) D := by
    refine ⟨fun i j => (eq0 _ _).le.trans hD.le, ?_⟩
    intro U _ _ _ z _
    let _ := Prices.Atlas.sum_nontrivial T U
    exact ⟨0, Tensor.zero_ordinary (by positivity), fun _ => rfl, fun _ _ => (eq0 _ _).symm⟩
  refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_, ?_, ?_⟩
  · intro a b t _ _
    exact ⟨(), by simp, by simp⟩
  · intro T _ _ _ x
    exact ⟨0, fun _ _ => (eq0 _ _).symm, fun D hD _ => H T x D hD⟩
  · exact ⟨fun _ _ => (eq0 _ _).symm, fun T _ _ _ _ D hD _ => H T _ D hD⟩

theorem realize (hc : SpectralComparison K) {D : ℝ} {P : Tensor K S → ℝ}
    (hp : P ∈ Tensor.ordinary K S D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K P x := by
  obtain ⟨Y, _, _, x, C, A, rfl⟩ := realize_atlas hc hp
  exact ⟨Y, inferInstance, inferInstance, x, C, A.space, A.represents x⟩

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Optimizing the sphere price

Transport makes the quadratic objective coercive. One-site controls
therefore apply to actual maximizers. Their increments and the completed
square bound determine the limiting normalized price and widths.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Sphere Spectral Filter Finset
open scoped Topology

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

omit [DecidableEq A] in
private theorem unit_objective (z : A → F) (n : ℕ) (e : A → ℕ) :
    Budget.value (spherePrice P z) (fun _ => 1) n e = objective P z n e := by
  simp [Budget.value, objective]

theorem saturation_of_controlled (h : Controlled F Y) : Saturation F Y := by
  intro A _ _ _ x o ho z hz
  obtain ⟨P, hP, htest⟩ := h x o ho z hz
  let D := ∑ i, dist o (x i) ^ 2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  let R := 4 * (D + 1) / entropy ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos entropy_pos)
  obtain ⟨C, hc⟩ := htest R hR
  have transport (e : A → ℕ) : spherePrice P z e ≤ ∑ i, dist o (x i) * (1 * width (e i)) := by
    simpa using hP.spherePrice_le z e o
  choose e he using Budget.maximizer transport le_rfl zero_lt_one (fun _ => le_rfl)
    z (hP.spherePrice_nonneg _ _) (fun _ ht => hP.spherePrice_zero ht)
  simp only [unit_objective] at he
  let w (n : ℕ) i := width (e n i) / n
  let B (n : ℕ) := objective P z n (e n)
  have hb (n : ℕ) (hn : 0 < n) (i : A) : w n i ≤ 2 * (D + 1) ∧ (e n i : ℝ) ≤ R * (n : ℝ) ^ 2 := by
    have hh := Budget.bounds transport le_rfl zero_lt_one (fun _ => le_rfl) n hn (e n)
      (by rw [unit_objective]; exact (he n hn).1) i
    simpa only [one_mul] using hh
  have hlim : (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (dist o (x i)))) ∧
      Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
    apply optimizer_limits (C := C) (by positivity : 0 ≤ 2 * (D + 1))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (he n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact fun i => ⟨div_nonneg (width_nonneg _) (by positivity), (hb n hn i).1⟩
    · filter_upwards [eventually_gt_atTop 0, hc] with n hn htest
      obtain ⟨_, hne, hm⟩ := he n hn
      obtain ⟨δ, hδ, hδ', hδ''⟩ := htest (e n) hm (fun i => (hb n hn i).2) hne
      refine ⟨δ, hδ, hδ', fun i g hg => ?_⟩
      rw [mul_assoc, ← width]
      unfold w
      rw [div_mul_eq_mul_div]
      exact hδ'' i g hg
    · filter_upwards with n
      simpa only [unit_objective, one_mul] using Budget.squares transport n (e n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      unfold w B
      have hi := Budget.increment (μ := fun _ => 1) (p := spherePrice P z) (e n) n hn
      simp only [unit_objective, one_mul] at hi
      rw [hi]
      gcongr
      exact (he (n + 1) (by omega)).2.2 _
  refine ⟨P, hP, e, hlim.1, ?_⟩
  have hs : Tendsto (fun n => ∑ i, (w n i) ^ 2) atTop (𝓝 D) :=
    tendsto_finsetSum _ (fun i _ => (hlim.1 i).pow 2)
  have ht := hlim.2.add (hs.div_const 2)
  rw [add_halves] at ht
  apply ht.congr'
  filter_upwards with n
  unfold w B
  have hi := Budget.normalize (μ := fun _ => 1) (p := spherePrice P z) n (e n)
  simp only [unit_objective, one_mul] at hi
  rw [hi, sub_add_cancel]

end Unification.OmegaNetworks.Compression.Routing
end
