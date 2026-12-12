import Unification.ContinuumDiffusion

/-!
# Fixed observations, escaping spectral weight and higher norms

If every fixed shell converges but the total has a positive excess, at
least that excess escapes every fixed cutoff in the limit. Every finite
weighted total with weights tending to infinity then diverges. For the
continuum shear, only the escaping part can sustain a squared error.
-/
namespace Unification.SpectralDefect
open Filter Topology Finset Unification.ContinuumDiffusion
noncomputable section

def mass (w : ℕ → ℝ) := ∑' j, w j

def tail (w : ℕ → ℝ) (K : ℕ) := mass w - ∑ j ∈ range K, w j

/-- These are hypotheses on the spectra alone. No particular evolution
equation or mechanism of energy transfer is assumed. -/
structure Spectra (W : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (D : ℝ) : Prop where
  pos : ∀ n j, 0 ≤ W n j
  finite : ∀ n, Summable (W n)
  limitPos : ∀ j, 0 ≤ w j
  limitFinite : Summable w
  observed : ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))
  total : Tendsto (fun n => mass (W n)) atTop (𝓝 (mass w + D))

variable {W : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {D : ℝ}

theorem tail_nonneg (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (K : ℕ) :
    0 ≤ tail w K :=
  sub_nonneg.mpr (hs.sum_le_tsum _ (fun j _ => hw j))

theorem tail_eq (hs : Summable w) (K : ℕ) :
    tail w K = ∑' j, w (j+K) := by
  unfold tail mass
  rw [← hs.sum_add_tsum_nat_add K,add_sub_cancel_left]

theorem tail_zero (hs : Summable w) : Tendsto (tail w) atTop (𝓝 0) := by
  have h : Tendsto (fun K => ∑ j ∈ range K, w j) atTop (𝓝 (mass w)) := hs.hasSum.tendsto_sum_nat
  have H := (tendsto_const_nhds (x := mass w)).sub h
  rw [sub_self] at H
  exact H

theorem tail_limit (S : Spectra W w D) (K : ℕ) :
    Tendsto (fun n => tail (W n) K) atTop (𝓝 (tail w K + D)) := by
  have h : Tendsto (fun n => ∑ j ∈ range K, W n j) atTop (𝓝 (∑ j ∈ range K, w j)) :=
    tendsto_finsetSum _ (fun j _ => S.observed j)
  unfold tail
  rw [show mass w - ∑ j ∈ range K, w j + D = mass w + D - ∑ j ∈ range K, w j by ring]
  exact S.total.sub h

theorem defect_nonneg (S : Spectra W w D) : 0 ≤ D := by
  have h (K : ℕ) : 0 ≤ tail w K + D :=
    ge_of_tendsto (tail_limit S K)
      (Eventually.of_forall fun n => tail_nonneg (S.pos n) (S.finite n) K)
  simpa using ge_of_tendsto ((tail_zero S.limitFinite).add_const D) (Eventually.of_forall h)

/-- The two orders of taking the cutoff and sequence limits differ by D. -/
theorem limit_order (S : Spectra W w D) :
    (∀ n, Tendsto (tail (W n)) atTop (𝓝 0)) ∧
    (∀ K, Tendsto (fun n => tail (W n) K) atTop (𝓝 (tail w K + D))) ∧
    Tendsto (fun K => tail w K + D) atTop (𝓝 D) := by
  exact ⟨fun n => tail_zero (S.finite n),tail_limit S,
    by simpa using (tail_zero S.limitFinite).add_const D⟩

theorem escapes (S : Spectra W w D) {δ : ℝ} (hd : δ < D) (K : ℕ) :
    ∀ᶠ n in atTop, δ < tail (W n) K :=
  (tail_limit S K).eventually (Ioi_mem_nhds (by
    linarith [tail_nonneg S.limitPos S.limitFinite K]))

theorem high_bound (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hf : Summable (fun j => p j * w j))
    (K : ℕ) (L : ℝ) (hL : ∀ j ≥ K, L ≤ p j) :
    L * tail w K ≤ mass (fun j => p j * w j) := by
  let v := fun j => p j * w j
  have h1 : L * tail w K ≤ tail v K := by
    rw [tail_eq hs,tail_eq hf,← tsum_mul_left]
    exact (((summable_nat_add_iff K).mpr hs).mul_left L).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (hL (j+K) (by omega)) (hw _))
      ((summable_nat_add_iff K).mpr hf)
  exact h1.trans (sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (hp j) (hw j)))

/-- For example, take shell energies and p(j) = (j+1)^2 for a
gradient-weighted sum. Finiteness is required at each sequence index. -/
theorem higher_diverges (S : Spectra W w D) (hd : 0 < D) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hg : Tendsto p atTop atTop)
    (hf : ∀ n, Summable (fun j => p j * W n j)) :
    Tendsto (fun n => mass (fun j => p j * W n j)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let L := max B 0 / (D/2)
  have hL : 0 ≤ L := div_nonneg (le_max_right _ _) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop L))
  filter_upwards [escapes S (half_lt_self hd) K] with n hn
  calc
    B ≤ max B 0 := le_max_left _ _
    _ = L * (D/2) := (div_mul_cancel₀ _ (by positivity : D/2 ≠ 0)).symm
    _ ≤ L * tail (W n) K := mul_le_mul_of_nonneg_left hn.le hL
    _ ≤ _ := high_bound (S.pos n) (S.finite n) hp (hf n) K L hK

/-- For a moving sequence of inputs, an error vanishing at every
fixed mode can persist only through weight beyond all fixed cutoffs. -/
theorem error_budget (S : Spectra W w D) (f : ℕ → ℕ → ℝ)
    (hf : ∀ n, Summable (f n)) (hb : ∀ n j, f n j ≤ 4 * W n j)
    (hz : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, mass (f n) < 4*D + δ := by
  have e := ((tail_zero S.limitFinite).eventually
    (Iio_mem_nhds (by positivity : (0:ℝ) < δ/4))).exists
  obtain ⟨K,hK⟩ := e
  change tail w K < δ/4 at hK
  have h1 : Tendsto (fun n => ∑ j ∈ range K, f n j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) (fun j _ => hz j)
  have h2 := h1.add ((tail_limit S K).const_mul 4)
  filter_upwards [h2.eventually (Iio_mem_nhds
    (show 0 + 4*(tail w K + D) < 4*D + δ by linarith))] with n hn
  have h : tail (f n) K ≤ 4 * tail (W n) K := by
    rw [tail_eq (hf n),tail_eq (S.finite n),← tsum_mul_left]
    exact ((summable_nat_add_iff K).mpr (hf n)).tsum_le_tsum (fun j => hb n (j+K))
      (((summable_nat_add_iff K).mpr (S.finite n)).mul_left 4)
  apply lt_of_le_of_lt _ hn
  change mass (f n) ≤ (∑ j ∈ range K, f n j) + 4 * tail (W n) K
  unfold tail at h ⊢
  linarith only [h]

theorem shear_budget (S : Spectra W w D) {ε : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (hl : Tendsto ε atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, errorSum (W n) (ε n) t < 4*D + δ := by
  let f := fun n => envelope (W n) (ε n)
  have hb (n j : ℕ) : f n j ≤ 4 * W n j := by
    rw [mul_comm]
    exact (le_abs_self _).trans (envelope_bound (S.pos n) (ε n) j)
  have hz (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 0) := by
    let k := fun s : ℝ => min 2 (3*(s*((j:ℝ)+1))^2) ^ 2
    have hc : Continuous k := by unfold k; fun_prop
    have h0 : k 0 = 0 := by simp [k]
    have h := (S.observed j).mul ((hc.tendsto 0).comp hl)
    rw [h0,mul_zero] at h
    exact h
  filter_upwards [error_budget S f (fun n =>
    summable_envelope (S.pos n) (S.finite n) (ε n)) hb hz hd] with n hn
  intro t ht
  exact (spectrum_bound (S.pos n) (S.finite n) (he n) ht).2.trans_lt hn

/-- A bound available before passing to any limit. When w consists
of modal energies the right side uses the gradient-weighted sum. -/
theorem gradient_budget (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (hf : Summable (fun j : ℕ => ((j:ℝ)+1)^2 * w j)) {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t) :
    errorSum w ε t ≤ 6*ε^2 * mass (fun j : ℕ => ((j:ℝ)+1)^2 * w j) := by
  unfold errorSum mass
  rw [← tsum_mul_left]
  apply (spectrum_bound hw hs he ht).1.tsum_le_tsum _ (hf.mul_left _)
  intro j
  let k := (j:ℝ)+1
  have h := spatial_bound he (show 0 < k by unfold k; positivity) ht
  have h0 : 0 ≤ modeGap ε k t := norm_nonneg _
  have h1 := le_trans h (min_le_left _ _)
  have h2 := le_trans h (min_le_right _ _)
  have e : modeGap ε k t ^2 ≤ 2*(3*(ε*k)^2) := by
    rw [sq]
    exact mul_le_mul h1 h2 h0 zero_le_two
  exact (mul_le_mul_of_nonneg_left e (hw j)).trans_eq (by unfold k; ring)

/-- At frequency k, initial amplitude 1/k keeps the gradient amplitude
at one. Velocity error vanishes with 1/k, but a gradient discrepancy
remains at half a collision time. The initial data move with k. -/
theorem small_velocity_large_gradient {k : ℝ} (hk : 0 < k) :
    (∀ t ≥ 0, modeGap (1/k) k t / k ≤ 2/k) ∧
    3/40 ≤ k * (modeGap (1/k) k (1/(2*k^2)) / k) := by
  constructor
  · intro t ht
    exact div_le_div_of_nonneg_right
      ((spatial_bound (one_div_pos.mpr hk) hk ht).trans (min_le_left _ _)) hk.le
  · rw [mul_div_cancel₀ _ hk.ne']
    exact moving_mode hk

/-- The same escaping unit mode is accurately predicted if ε = k⁻²
instead. A defect alone therefore gives no lower bound on mismatch. -/
theorem resolved_mode {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    modeGap (1/k^2) k t ≤ 3/k^2 := by
  have h := spatial_bound (by positivity : 0 < 1/k^2) hk ht
  exact (h.trans (min_le_right _ _)).trans_eq (by field_simp)

end
end Unification.SpectralDefect

#print axioms Unification.SpectralDefect.tail_nonneg
#print axioms Unification.SpectralDefect.tail_eq
#print axioms Unification.SpectralDefect.tail_zero
#print axioms Unification.SpectralDefect.tail_limit
#print axioms Unification.SpectralDefect.defect_nonneg
#print axioms Unification.SpectralDefect.limit_order
#print axioms Unification.SpectralDefect.escapes
#print axioms Unification.SpectralDefect.high_bound
#print axioms Unification.SpectralDefect.higher_diverges
#print axioms Unification.SpectralDefect.error_budget
#print axioms Unification.SpectralDefect.shear_budget
#print axioms Unification.SpectralDefect.gradient_budget
#print axioms Unification.SpectralDefect.small_velocity_large_gradient
#print axioms Unification.SpectralDefect.resolved_mode
