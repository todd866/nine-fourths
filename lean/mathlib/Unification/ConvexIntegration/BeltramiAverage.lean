import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# CI2: the spatial average of a Beltrami wave

Blueprint item CI2 (`turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`): the
spatial average of `W ⊗ W` for a finite Beltrami sum `W(x) = ∑_k a_k B_k e^{2πi k·x}` on the
torus.

Bridges (statements only; everything below is proved outright, there are no named inputs):
* De Lellis–Székelyhidi (2013), "Dissipative continuous Euler flows", Invent. Math. 193,
  377–407, doi 10.1007/s00222-012-0429-9: Lemma 3.2 (the average of `W ⊗ W`).
* Isett, arXiv:1608.08301 (the threshold `1/3`).
* Buckmaster–De Lellis–Székelyhidi–Vicol, arXiv:1701.08678.
* Bruè–De Lellis, arXiv:2207.06301 (forced Navier–Stokes).

## What is proved

* `integral_wave`: the characters `e^{2πi n·x}` of `𝕋^d = (ℝ/ℤ)^d` are orthogonal (any `d`).
* `average_outer`: for a finite trigonometric sum with pairwise distinct wave vectors, the
  average of `W_i conj W_j` is `∑_k |a_k|² B_{k,i} conj B_{k,j}` (any `d`).
* `trigVec_real`: under the conjugate-pair symmetry `k ↦ -k` the sum is real-valued (any `d`).
* `beltrami_polarization`: a Beltrami vector `B` with `v · B = 0` and `i (v × B) = |v| B`
  satisfies `Re(B ⊗ B̄) = (|B|²/2)(Id − v ⊗ v/|v|²)`.
* `beltrami_average`, `beltrami_average_unit`, `beltrami_average_matrix`: the blueprint
  statement `⟨W ⊗ W⟩ = ∑_k (|a_k|²/2)(Id − k ⊗ k/|k|²)` for unit Beltrami vectors.
  `|a|²` is written `‖a‖ ^ 2`.

Change of meaning against the blueprint text. The hypothesis "the frequency set has no
resonant pairs other than `k, −k`" is replaced by its exact form on the torus: the
wave-vector map is injective on the frequency set (`hinj`). The pair `(k, −k)` is harmless
only because `e^{2πi·2k·x}` also averages to zero, and the cross terms vanish exactly when no
two distinct summands carry the same wave vector. The factor `1/2` is a consequence of the
Beltrami condition, not of the normalisation alone: `beltrami_polarization` gives
`Re(B ⊗ B̄) = (|B|²/2)(Id − v ⊗ v/|v|²)`, so the blueprint's form needs `|B_k| = 1`
(hypothesis `hunit`).
-/

noncomputable section

namespace Unification.ConvexIntegration.BeltramiAverage

open Finset MeasureTheory Classical
open scoped BigOperators Matrix ComplexConjugate

/-- The period of the torus used here is `1`, so `Fact (0 < 1)` is needed for `AddCircle`. -/
instance instFactAddCircleOne : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-! ### The torus and its plane waves -/

/-- The `d`-torus `𝕋^d = (ℝ / ℤ)^d`. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- The plane wave `x ↦ e^{2 π i n · x}` of the integer wave vector `n`. -/
def wave {d : ℕ} (n : Fin d → ℤ) (x : Torus d) : ℂ := ∏ i, fourier (n i) (x i)

lemma volume_addCircle_one :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

lemma torus_volume (d : ℕ) :
    (volume : Measure (Torus d)) = Measure.pi fun _ => AddCircle.haarAddCircle := by
  rw [MeasureTheory.volume_pi]; congr 1; funext i; exact volume_addCircle_one

lemma integral_fourier (n : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier n x ∂AddCircle.haarAddCircle
      = if n = 0 then 1 else 0 := by
  have h : (fun x : AddCircle (1 : ℝ) => fourier n x)
      = fun x => fourier (-(-n)) x • fourier 0 x := by
    funext x; simp [neg_neg]
  rw [h]
  have h2 := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-n)
  rw [fourierCoeff] at h2
  rw [h2, Pi.single_apply]
  by_cases hn : n = 0
  · simp [hn]
  · have hne : n ≠ -n := by
      intro hc; omega
    simp [hne]

/-- **Orthogonality of the characters** of `𝕋^d`: the average of `e^{2πi n·x}` is `1` for
`n = 0` and `0` for every other integer wave vector. -/
lemma integral_wave {d : ℕ} (n : Fin d → ℤ) :
    ∫ x : Torus d, wave n x = if n = 0 then 1 else 0 := by
  rw [show (wave n : Torus d → ℂ) = fun x => ∏ i, fourier (n i) (x i) from rfl, torus_volume,
    MeasureTheory.integral_fintype_prod_eq_prod]
  simp only [integral_fourier]
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hn (funext hcon)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [hn]

lemma wave_add {d : ℕ} (n m : Fin d → ℤ) (x : Torus d) :
    wave (n + m) x = wave n x * wave m x := by
  simp [wave, Finset.prod_mul_distrib]

lemma wave_neg {d : ℕ} (n : Fin d → ℤ) (x : Torus d) :
    wave (-n) x = conj (wave n x) := by
  simp [wave, map_prod (starRingEnd ℂ)]

lemma integrable_fourier (n : ℤ) :
    Integrable (fun x : AddCircle (1 : ℝ) => fourier n x) AddCircle.haarAddCircle := by
  refine Integrable.of_bound (map_continuous (fourier n)).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  simpa using ContinuousMap.norm_coe_le_norm (fourier n) x

lemma integrable_wave {d : ℕ} (n : Fin d → ℤ) :
    Integrable (fun x : Torus d => wave n x) (Measure.pi fun _ => AddCircle.haarAddCircle) := by
  show Integrable (fun x : Torus d => ∏ i, fourier (n i) (x i)) _
  exact Integrable.fintype_prod fun i => integrable_fourier (n i)

lemma integral_const_mul_wave {d : ℕ} (c : ℂ) (n : Fin d → ℤ) :
    ∫ x : Torus d, c * wave n x = c * (if n = 0 then 1 else 0) := by
  rw [MeasureTheory.integral_const_mul c, integral_wave]

/-! ### Trigonometric sums and their average -/

/-- The trigonometric sum `W(x) = ∑_{k ∈ S} a_k B_k e^{2πi ν_k · x}` as a `Fin d → ℂ`-valued
function on the torus: `ν k` is the integer wave vector, `a k` the amplitude and `B k` the
polarisation of the `k`-th wave. -/
def trigVec {d : ℕ} {κ : Type*} (S : Finset κ) (a : κ → ℂ) (B : κ → Fin d → ℂ)
    (ν : κ → Fin d → ℤ) (x : Torus d) : Fin d → ℂ :=
  fun i => ∑ k ∈ S, a k * B k i * wave (ν k) x

lemma integrable_const_mul_wave' {d : ℕ} (c : ℂ) (n : Fin d → ℤ) :
    Integrable (fun x : Torus d => c * wave n x) volume := by
  rw [show (volume : Measure (Torus d)) = Measure.pi fun _ => AddCircle.haarAddCircle from
    torus_volume d]
  exact (integrable_wave n).const_mul c

/-- The average of `conj W_i · W_j` for a trigonometric sum whose wave vectors are pairwise
distinct on `S`: all cross terms average to zero. -/
theorem average_outer {d : ℕ} {κ : Type*} (S : Finset κ) (a : κ → ℂ) (B : κ → Fin d → ℂ)
    (ν : κ → Fin d → ℤ) (hinj : ∀ k ∈ S, ∀ l ∈ S, ν k = ν l → k = l) (i j : Fin d) :
    ∫ x : Torus d, trigVec S a B ν x i * conj (trigVec S a B ν x j)
      = ∑ k ∈ S, (a k * conj (a k)) * (B k i * conj (B k j)) := by
  have key : (fun x : Torus d => trigVec S a B ν x i * conj (trigVec S a B ν x j))
      = fun x => ∑ k ∈ S, ∑ l ∈ S, (a k * B k i * conj (a l * B l j)) * wave (ν k - ν l) x := by
    funext x
    have hconj : conj (trigVec S a B ν x j)
        = ∑ l ∈ S, conj (a l * B l j) * conj (wave (ν l) x) := by
      simp only [trigVec, map_sum (starRingEnd ℂ), map_mul (starRingEnd ℂ), mul_assoc]
    rw [hconj]
    simp only [trigVec]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show ν k - ν l = ν k + -ν l by ring, wave_add, ← wave_neg]
    ring
  have hint : ∀ k ∈ S, ∀ l ∈ S,
      ∫ x : Torus d, (a k * B k i * conj (a l * B l j)) * wave (ν k - ν l) x
        = if k = l then (a k * conj (a k)) * (B k i * conj (B k j)) else 0 := by
    intro k hk l hl
    rw [integral_const_mul_wave]
    by_cases hkl : k = l
    · subst hkl
      simp only [sub_self, ↓reduceIte, mul_one, map_mul (starRingEnd ℂ)]
      ring
    · have hne : ν k - ν l ≠ 0 := fun hc => hkl (hinj k hk l hl (sub_eq_zero.mp hc))
      rw [ite_eq_right hne, mul_zero, ite_eq_right hkl]
  rw [key]
  rw [integral_finsetSum S (fun k _ => integrable_finsetSum S fun l _ =>
      integrable_const_mul_wave' _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum S fun l _ =>
      integrable_const_mul_wave' (a k * B k i * conj (a l * B l j)) (ν k - ν l),
    Finset.sum_congr rfl fun l hl => hint k hk l hl]
  rw [Finset.sum_ite_eq, ite_eq_left hk]

/-- Under the conjugate-pair symmetry `σ : k ↦ -k` (wave vectors negate, amplitudes and
polarisations conjugate) the trigonometric sum is real-valued. -/
theorem trigVec_real {d : ℕ} {κ : Type*} (S : Finset κ) (σ : κ ≃ κ) (ν : κ → Fin d → ℤ)
    (a : κ → ℂ) (B : κ → Fin d → ℂ) (hS : ∀ k ∈ S, σ k ∈ S)
    (hν : ∀ k ∈ S, ν (σ k) = -(ν k)) (ha : ∀ k ∈ S, a (σ k) = conj (a k))
    (hB : ∀ k ∈ S, ∀ i, B (σ k) i = conj (B k i)) (x : Torus d) (i : Fin d) :
    conj (trigVec S a B ν x i) = trigVec S a B ν x i := by
  have h1 : conj (trigVec S a B ν x i)
      = ∑ k ∈ S, conj (a k) * conj (B k i) * conj (wave (ν k) x) := by
    simp only [trigVec, map_sum (starRingEnd ℂ), map_mul (starRingEnd ℂ), mul_assoc]
  have himg : S.image σ = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hS) ?_
    rw [Finset.card_image_of_injective _ σ.injective]
  have hS' : ∀ k, k ∈ S ↔ σ k ∈ S := fun k =>
    ⟨hS k, fun h => by
      rw [← himg, Finset.mem_image] at h
      obtain ⟨m, hm, hmk⟩ := h
      rwa [σ.injective hmk] at hm⟩
  rw [h1]
  refine Finset.sum_equiv σ hS' fun k hk => ?_
  rw [hν k hk, ha k hk, hB k hk i, wave_neg]

/-! ### The polarization identity of a Beltrami vector -/

private lemma dot_def (u w : Fin 3 → ℝ) : u ⬝ᵥ w = ∑ i, u i * w i := rfl

private lemma dot_neg_right (u w : Fin 3 → ℝ) : u ⬝ᵥ (-w) = -(u ⬝ᵥ w) := by simp [dot_def]

private lemma dot_sub_left (u w z : Fin 3 → ℝ) : (u - w) ⬝ᵥ z = u ⬝ᵥ z - w ⬝ᵥ z := by
  simp [dot_def]

private lemma dot_sub_right (u w z : Fin 3 → ℝ) : u ⬝ᵥ (w - z) = u ⬝ᵥ w - u ⬝ᵥ z := by
  simp [dot_def]

private lemma dot_smul_left (r : ℝ) (u w : Fin 3 → ℝ) : (r • u) ⬝ᵥ w = r * (u ⬝ᵥ w) := by
  rw [dot_def, dot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma dot_smul_right (r : ℝ) (u w : Fin 3 → ℝ) : u ⬝ᵥ (r • w) = r * (u ⬝ᵥ w) := by
  rw [dot_def, dot_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma dot_smul_smul (r : ℝ) (u w : Fin 3 → ℝ) :
    (r • u) ⬝ᵥ (r • w) = r * r * (u ⬝ᵥ w) := by
  rw [dot_smul_left, dot_smul_right, mul_assoc]

private lemma cross_anti (u w : Fin 3 → ℝ) : u ⨯₃ w = -(w ⨯₃ u) := by
  rw [← cross_anticomm u w]; simp

/-- A real vector seen as a complex vector. -/
def toC (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (v i : ℝ)

/-- The real and imaginary parts of a Beltrami pair have the same norm. -/
theorem beltrami_norm (v b c : Fin 3 → ℝ) (s : ℝ) (hs : s ≠ 0) (hv : s ^ 2 = v ⬝ᵥ v)
    (hvb : v ⬝ᵥ b = 0) (hcross : v ⨯₃ b = s • c) : c ⬝ᵥ c = b ⬝ᵥ b := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have h := cross_dot_cross v b v b
  rw [hcross, dot_smul_smul, hvb, zero_mul, sub_zero, ← hv] at h
  apply mul_right_cancel₀ hs2
  linear_combination h

/-- **Polarization of a real Beltrami pair.** If `b ⊥ v` and `v × b = s c` with
`s² = |v|² ≠ 0`, then `b ⊗ b + c ⊗ c = (|b|²/|v|²)(Id − v ⊗ v)`, entrywise. -/
theorem real_polarization (v b c : Fin 3 → ℝ) (s : ℝ) (hs : s ≠ 0) (hv : s ^ 2 = v ⬝ᵥ v)
    (hvb : v ⬝ᵥ b = 0) (hcross : v ⨯₃ b = s • c) (i j : Fin 3) :
    b i * b j + c i * c j
      = ((b ⬝ᵥ b) / s ^ 2) * ((if i = j then s ^ 2 else 0) - v i * v j) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have hcb : c ⬝ᵥ c = b ⬝ᵥ b := beltrami_norm v b c s hs hv hvb hcross
  have hbv : b ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hvb
  have hvc : v ⬝ᵥ c = 0 := by
    have h : s * (v ⬝ᵥ c) = 0 := by
      rw [← dot_smul_right, ← hcross]; exact dot_self_cross v b
    exact (mul_eq_zero.mp h).resolve_left hs
  have hc2 : s • (v ⨯₃ c) = -(s ^ 2) • b := by
    have h1 : s • (v ⨯₃ c) = v ⨯₃ (s • c) := (map_smul (crossProduct v) s c).symm
    rw [h1, ← hcross, cross_cross_eq_smul_sub_smul', hvb, zero_smul, zero_sub, hv]
    simp [hv]
  have hy0 : v ⨯₃ (b ⨯₃ c) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hvc, hbv]
    simp
  have hyv : (b ⨯₃ c) ⬝ᵥ v = s * (c ⬝ᵥ c) := by
    rw [dotProduct_comm, ← triple_product_permutation c v b, hcross,
      dot_smul_right]
  have hys : s • (b ⨯₃ c) = (b ⬝ᵥ b) • v := by
    have h1 : (b ⨯₃ c) ⬝ᵥ (b ⨯₃ c) * s ^ 2 = ((b ⨯₃ c) ⬝ᵥ v) ^ 2 := by
      have h : v ⬝ᵥ v * ((b ⨯₃ c) ⬝ᵥ (b ⨯₃ c))
          - v ⬝ᵥ (b ⨯₃ c) * ((b ⨯₃ c) ⬝ᵥ v) = 0 := by
        have h0 := cross_dot_cross v (b ⨯₃ c) v (b ⨯₃ c)
        rw [hy0] at h0
        rw [← h0]
        simp [dot_def]
      have hcomm : v ⬝ᵥ (b ⨯₃ c) = (b ⨯₃ c) ⬝ᵥ v := dotProduct_comm _ _
      rw [hv]
      linear_combination h + ((b ⨯₃ c) ⬝ᵥ v) * hcomm
    set r : ℝ := ((b ⨯₃ c) ⬝ᵥ v) / s ^ 2 with hr
    have hY : (b ⨯₃ c) ⬝ᵥ v = r * s ^ 2 := by
      rw [hr, div_mul_cancel₀ _ hs2]
    have h1r : (b ⨯₃ c) ⬝ᵥ (b ⨯₃ c) * s ^ 2 = (r * s ^ 2) ^ 2 := by
      rw [← hY]; exact h1
    have hX : (b ⨯₃ c) ⬝ᵥ (b ⨯₃ c) = r * r * s ^ 2 := by
      apply mul_right_cancel₀ hs2
      linear_combination h1r
    have h2 : ((b ⨯₃ c) - r • v) ⬝ᵥ ((b ⨯₃ c) - r • v) = 0 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_smul_smul]
      rw [dotProduct_comm v (b ⨯₃ c), hY, hX, ← hv]
      ring
    have h3 := sub_eq_zero.mp (dotProduct_self_eq_zero.mp h2)
    have hr' : r * s ^ 2 = s * (b ⬝ᵥ b) := by rw [← hY, hyv, hcb]
    have hsr : s * r = b ⬝ᵥ b := by
      apply mul_right_cancel₀ hs2
      rw [mul_assoc, hr']; ring
    rw [h3, smul_smul, hsr]
  have hdot1 : ∀ ζ : Fin 3 → ℝ, b ⬝ᵥ (v ⨯₃ ζ) = -(s * (c ⬝ᵥ ζ)) := by
    intro ζ
    have hb : b ⬝ᵥ (v ⨯₃ ζ) = ζ ⬝ᵥ (b ⨯₃ v) := by
      rw [triple_product_permutation b v ζ, triple_product_permutation v ζ b]
    have hs' : (v ⨯₃ b) ⬝ᵥ ζ = ζ ⬝ᵥ (v ⨯₃ b) := dotProduct_comm _ _
    have hca : b ⨯₃ v = -(v ⨯₃ b) := cross_anti b v
    rw [hb, hca, dot_neg_right, ← hs', hcross, dot_smul_left]
  have hdot2 : ∀ ζ : Fin 3 → ℝ, c ⬝ᵥ (v ⨯₃ ζ) = s * (b ⬝ᵥ ζ) := by
    intro ζ
    have hc : c ⬝ᵥ (v ⨯₃ ζ) = ζ ⬝ᵥ (c ⨯₃ v) := by
      rw [triple_product_permutation c v ζ, triple_product_permutation v ζ c]
    have hca : c ⨯₃ v = -(v ⨯₃ c) := cross_anti c v
    have h1 : s * (ζ ⬝ᵥ -(v ⨯₃ c)) = ζ ⬝ᵥ -(s • (v ⨯₃ c)) := by
      rw [dot_neg_right, dot_neg_right, dot_smul_right]; ring
    have key : s * (c ⬝ᵥ (v ⨯₃ ζ)) = s * (s * (b ⬝ᵥ ζ)) := by
      rw [hc, hca, h1, hc2]
      simp only [neg_smul, dot_neg_right, neg_neg, dot_smul_right]
      rw [dotProduct_comm b ζ]
      ring
    exact mul_left_cancel₀ hs key
  have hA : ∀ (ζ : Fin 3 → ℝ) (i : Fin 3),
      ∑ l, (b i * b l + c i * c l) * (v ⨯₃ ζ) l = (b ⬝ᵥ b) * (v ⨯₃ ζ) i := by
    intro ζ i
    have hsum : ∑ l, (b i * b l + c i * c l) * (v ⨯₃ ζ) l
        = b i * (b ⬝ᵥ (v ⨯₃ ζ)) + c i * (c ⬝ᵥ (v ⨯₃ ζ)) := by
      rw [dot_def, dot_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e1 : ((b ⬝ᵥ b) • v) ⨯₃ ζ = s • ((b ⨯₃ c) ⨯₃ ζ) := by
      rw [← hys]
      have hm := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => f ζ)
        (map_smul crossProduct s (b ⨯₃ c))
      exact hm
    have e2 := congrArg (fun w : Fin 3 → ℝ => w i) e1
    simp only [map_smul crossProduct (b ⬝ᵥ b) v, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      cross_cross_eq_smul_sub_smul, Pi.sub_apply] at e2
    rw [hsum, hdot1 ζ, hdot2 ζ, e2]
    ring
  have hlin : ∀ (r : ℝ) (u w : Fin 3 → ℝ),
      (∑ l, (b i * b l + c i * c l) * (r * u l - w l))
        = r * (∑ l, (b i * b l + c i * c l) * u l) - ∑ l, (b i * b l + c i * c l) * w l := by
    intro r u w
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hNv : ∑ l, (b i * b l + c i * c l) * v l = 0 := by
    have : ∀ l, (b i * b l + c i * c l) * v l = b i * (v l * b l) + c i * (v l * c l) :=
      fun l => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← dot_def, hvb, hvc, mul_zero,
      add_zero]
  have hmain : ∀ ξ : Fin 3 → ℝ,
      s ^ 2 * (∑ l, (b i * b l + c i * c l) * ξ l)
        = (b ⬝ᵥ b) * (s ^ 2 * ξ i - (v ⬝ᵥ ξ) * v i) := by
    intro ξ
    have e3 : ∀ m : Fin 3, (v ⨯₃ (v ⨯₃ ξ)) m = (v ⬝ᵥ ξ) * v m - s ^ 2 * ξ m := by
      have h := cross_cross_eq_smul_sub_smul' v v ξ
      rw [← hv] at h
      intro m
      have h' := congrArg (fun w : Fin 3 → ℝ => w m) h
      simpa using h'
    have e1 : s ^ 2 * (∑ l, (b i * b l + c i * c l) * ξ l)
        = ∑ l, (b i * b l + c i * c l) * (s ^ 2 * ξ l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∀ l, s ^ 2 * ξ l = (v ⬝ᵥ ξ) * v l - (v ⨯₃ (v ⨯₃ ξ)) l := by
      intro l; rw [e3 l]; ring
    rw [e1]
    simp only [e2]
    rw [hlin, hNv, mul_zero, zero_sub, hA (v ⨯₃ ξ) i, e3 i]
    ring
  have h1 : (b i * b j + c i * c j) * s ^ 2
      = (b ⬝ᵥ b) * (s ^ 2 * (if i = j then 1 else 0) - v j * v i) := by
    have h := hmain (fun m => if j = m then (1 : ℝ) else 0)
    have hs1 : ∑ l, (b i * b l + c i * c l) * (if j = l then (1 : ℝ) else 0)
        = b i * b j + c i * c j := by simp
    have hs2 : v ⬝ᵥ (fun m => if j = m then (1 : ℝ) else 0) = v j := by simp [dot_def]
    have hs3 : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      simp [eq_comm]
    rw [hs1, hs2, hs3] at h
    linear_combination h
  have h0 : s ^ 2 * (if i = j then 1 else 0) = if i = j then s ^ 2 else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hd : (b ⬝ᵥ b) / s ^ 2 * s ^ 2 = b ⬝ᵥ b := by field_simp
  refine mul_right_cancel₀ hs2 ?_
  rw [mul_comm ((b ⬝ᵥ b) / s ^ 2) _, mul_assoc, hd, ← h0]
  linear_combination h1

private lemma cross_cast (p q : Fin 3 → ℝ) : toC p ⨯₃ toC q = toC (p ⨯₃ q) := by
  funext i
  fin_cases i <;> simp [cross_apply, toC] <;> push_cast <;> ring

/-- **Polarization of a Beltrami vector.** For a complex vector `B` with `v · B = 0` and
`i (v × B) = s B`, where `s² = |v|² ≠ 0`, the real part of `B ⊗ B̄` is
`(|B|²/2)(Id − v ⊗ v/|v|²)`, entrywise. -/
theorem beltrami_polarization (v : Fin 3 → ℝ) (B : Fin 3 → ℂ) (s : ℝ) (hs : s ≠ 0)
    (hv : s ^ 2 = v ⬝ᵥ v) (hperp : toC v ⬝ᵥ B = 0)
    (hbel : Complex.I • (toC v ⨯₃ B) = (s : ℂ) • B) (i j : Fin 3) :
    (B i * conj (B j)).re
      = ((∑ l, (B l * conj (B l)).re) / (2 * s ^ 2))
          * ((if i = j then s ^ 2 else 0) - v i * v j) := by
  have key : ∀ (X Y X' Y' : ℂ),
      (X + Y * Complex.I) * (X' - Y' * Complex.I)
        = (X * X' + Y * Y') + (Y * X' - X * Y') * Complex.I := by
    intro X Y X' Y'
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(Y * Y') * hI
  have hre : ∀ (r t : ℝ), (((r : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I).re = r := by
    intro r t
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : ∀ (r t : ℝ), (((r : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I).im = t := by
    intro r t
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one]
    simp only [add_zero, zero_add]
  have hBi : ∀ l, B l = (B l).re + (B l).im * Complex.I := fun l => (Complex.re_add_im (B l)).symm
  have hconj : ∀ l, conj (B l) = (B l).re - (B l).im * Complex.I :=
    fun l => RCLike.conj_eq_re_sub_im (B l)
  have hcast1 : ∀ p q : Fin 3, (((B p).re : ℂ) * (B q).re + (B p).im * (B q).im : ℂ)
      = (((B p).re * (B q).re + (B p).im * (B q).im : ℝ) : ℂ) := fun p q => by push_cast; ring
  have hcast2 : ∀ p q : Fin 3, (((B p).im : ℂ) * (B q).re - (B p).re * (B q).im : ℂ)
      = (((B p).im * (B q).re - (B p).re * (B q).im : ℝ) : ℂ) := fun p q => by push_cast; ring
  have hprod : ∀ p q, (B p * conj (B q)).re = (B p).re * (B q).re + (B p).im * (B q).im := by
    intro p q
    rw [hBi p, hconj q, key, hcast1 p q, hcast2 p q, hre]
    simp only [hre, him]
  have hsum : ∑ l, ((v l : ℝ) : ℂ) * B l = 0 := hperp
  have hsumre : ∑ l, v l * (B l).re = 0 := by
    have h := congrArg Complex.re hsum
    rw [Complex.re_sum] at h
    have hterm : ∀ l, (((v l : ℝ) : ℂ) * B l).re = v l * (B l).re := by
      intro l
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Finset.sum_congr rfl fun l _ => hterm l] at h
    exact h
  have hvb : v ⬝ᵥ (fun m => (B m).re) = 0 := by rw [dot_def]; exact hsumre
  have hB : B = toC (fun m => (B m).re) + Complex.I • toC (fun m => (B m).im) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toC]
    calc B l = ((B l).re : ℂ) + ((B l).im : ℂ) * Complex.I := hBi l
      _ = _ := by ring
  have hb' : toC v ⨯₃ B
      = toC (v ⨯₃ fun m => (B m).re) + Complex.I • toC (v ⨯₃ fun m => (B m).im) := by
    conv_lhs => rw [hB]
    rw [map_add, map_smul, cross_cast, cross_cast]
  have hs' : (s : ℂ) • B
      = toC (fun m => s * (B m).re) + Complex.I • toC (fun m => s * (B m).im) := by
    conv_lhs => rw [hB]
    rw [smul_add, smul_smul]
    have e1 : ((s : ℝ) : ℂ) • toC (fun m => (B m).re) = toC (fun m => s * (B m).re) := by
      funext m; simp only [Pi.smul_apply, smul_eq_mul, toC]; push_cast; ring
    have e2 : (((s : ℝ) : ℂ) * Complex.I) • toC (fun m => (B m).im)
        = Complex.I • toC (fun m => s * (B m).im) := by
      funext m; simp only [Pi.smul_apply, smul_eq_mul, toC]; push_cast; ring
    rw [e1, e2]
  have hb'bel : Complex.I • (toC (v ⨯₃ fun m => (B m).re)
      + Complex.I • toC (v ⨯₃ fun m => (B m).im)) = (s : ℂ) • B := by
    rw [← hb']; exact hbel
  have hcomp0 : ∀ l, Complex.I • ((((v ⨯₃ fun m => (B m).re) l : ℝ) : ℂ)
        + Complex.I • (((v ⨯₃ fun m => (B m).im) l : ℝ) : ℂ))
      = (((s * (B l).re : ℝ) : ℂ) + Complex.I • ((s * (B l).im : ℝ) : ℂ)) := fun l =>
    congrFun (hb'bel.trans hs') l
  have himl : ∀ l, ((v ⨯₃ fun m => (B m).re) l : ℝ) = s * (B l).im := by
    intro l
    have h := congrArg Complex.im (hcomp0 l)
    simpa using h
  have hcross : v ⨯₃ (fun m => (B m).re) = s • (fun m => (B m).im) := funext himl
  have hpol := real_polarization v (fun m => (B m).re) (fun m => (B m).im) s hs hv hvb hcross i j
  have hcb := beltrami_norm v (fun m => (B m).re) (fun m => (B m).im) s hs hv hvb hcross
  rw [hprod i j]
  have hs2 : ∑ l, (B l * conj (B l)).re
      = (fun m => (B m).re) ⬝ᵥ (fun m => (B m).re)
        + (fun m => (B m).im) ⬝ᵥ (fun m => (B m).im) := by
    rw [dot_def, dot_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hprod l l
  rw [hs2, hcb, hpol]
  congr 1
  field_simp
  ring

/-! ### The average of `W ⊗ W` -/

/-- `Id − k ⊗ k/|k|²`, entry `(i, j)`, for an integer wave vector `k ≠ 0`. -/
def proj (k : Fin 3 → ℤ) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - (k i : ℝ) * (k j : ℝ) / (∑ l, (k l : ℝ) ^ 2)

/-- **CI2: the spatial average of `W ⊗ W`** for the Beltrami sum
`W(x) = ∑_{k ∈ S} a_k B_k e^{2πi ν_k·x}` on `𝕋³`. The sum is real-valued (pairing `σ`), the
wave vectors are pairwise distinct on `S`, and each `B_k` is a Beltrami vector for `ν_k`.
The average is `∑_k |a_k|² Re(B_k ⊗ B̄_k)`, in any dimension `3`. -/
theorem beltrami_average {κ : Type*} (S : Finset κ) (σ : κ ≃ κ) (ν : κ → Fin 3 → ℤ)
    (a : κ → ℂ) (B : κ → Fin 3 → ℂ)
    (hS : ∀ k ∈ S, σ k ∈ S)
    (hν : ∀ k ∈ S, ν (σ k) = -(ν k))
    (ha : ∀ k ∈ S, a (σ k) = conj (a k))
    (hB : ∀ k ∈ S, ∀ i, B (σ k) i = conj (B k i))
    (hinj : ∀ k ∈ S, ∀ l ∈ S, ν k = ν l → k = l)
    (hBel : ∀ k ∈ S, ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = ∑ l, ((ν k l : ℝ)) ^ 2
      ∧ (toC (fun m => (ν k m : ℝ)) ⬝ᵥ B k = 0)
      ∧ Complex.I • (toC (fun m => (ν k m : ℝ)) ⨯₃ B k) = (s : ℂ) • B k)
    (i j : Fin 3) :
    ∫ x : Torus 3, trigVec S a B ν x i * trigVec S a B ν x j
      = ∑ k ∈ S, ((‖a k‖ * ‖a k‖ : ℝ) : ℂ)
          * (((∑ l, (B k l * conj (B k l)).re) / (2 * ∑ l, ((ν k l : ℝ)) ^ 2))
            * ((if i = j then ∑ l, ((ν k l : ℝ)) ^ 2 else 0) - (ν k i : ℝ) * (ν k j))) := by
  have hreal : ∀ x i, conj (trigVec S a B ν x i) = trigVec S a B ν x i := fun x i =>
    trigVec_real S σ ν a B hS hν ha hB x i
  have hpoint : (fun x : Torus 3 => trigVec S a B ν x i * trigVec S a B ν x j)
      = fun x => trigVec S a B ν x i * conj (trigVec S a B ν x j) := by
    funext x; rw [hreal x j]
  rw [hpoint]
  have hint := average_outer S a B ν hinj i j
  have hintc : ∫ x : Torus 3, conj (trigVec S a B ν x i * conj (trigVec S a B ν x j))
      = conj (∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)) :=
    integral_conj
  have hfeq : (fun x : Torus 3 => conj (trigVec S a B ν x i * conj (trigVec S a B ν x j)))
      = fun x => trigVec S a B ν x i * conj (trigVec S a B ν x j) := by
    funext x
    rw [map_mul (starRingEnd ℂ), hreal x j, hreal x i, hreal x j]
  rw [hfeq] at hintc
  obtain ⟨-, h2⟩ := RCLike.ext_iff.1 hintc
  have h2' : (∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).im
      = (conj (∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j))).im := h2
  rw [Complex.conj_im] at h2'
  have h0 : (∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).im = 0 := by
    linarith
  have hI : (((∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).re : ℝ) : ℂ)
      = ∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j) := by
    calc ((∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).re : ℝ)
        = ((∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).re : ℝ)
            + (∫ x : Torus 3, trigVec S a B ν x i * conj (trigVec S a B ν x j)).im * Complex.I := by
          rw [h0]; simp
      _ = _ := Complex.re_add_im _
  rw [← hI, hint, Complex.re_sum]
  have hterm : ∀ k ∈ S,
      ((a k * conj (a k)) * (B k i * conj (B k j))).re
        = ‖a k‖ * ‖a k‖ * (((∑ l, (B k l * conj (B k l)).re) / (2 * ∑ l, ((ν k l : ℝ)) ^ 2))
            * ((if i = j then ∑ l, ((ν k l : ℝ)) ^ 2 else 0) - (ν k i : ℝ) * (ν k j))) := by
    intro k hk
    obtain ⟨t, ht0, ht, htp, htb⟩ := hBel k hk
    have hvk : t ^ 2 = (fun m => (ν k m : ℝ)) ⬝ᵥ (fun m => (ν k m : ℝ)) := by
      rw [ht, dot_def]
      exact Finset.sum_congr rfl fun l _ => pow_two _
    have hp : (B k i * conj (B k j)).re
        = ((∑ l, (B k l * conj (B k l)).re) / (2 * t ^ 2))
            * ((if i = j then t ^ 2 else 0) - (ν k i : ℝ) * (ν k j)) :=
      beltrami_polarization (fun m => (ν k m : ℝ)) (B k) t ht0 hvk htp htb i j
    rw [ht] at hp
    have hz : a k * conj (a k) = ((‖a k‖ : ℝ) : ℂ) ^ 2 := RCLike.mul_conj (a k)
    have hzr : (a k * conj (a k)).re = ‖a k‖ * ‖a k‖ := by
      rw [hz, pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hzi : (a k * conj (a k)).im = 0 := by
      rw [hz]
      simp only [pow_two, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero]
    rw [Complex.mul_re, hzr, hzi, zero_mul, sub_zero, hp]
  rw [Finset.sum_congr rfl hterm]
  push_cast
  rfl

/-- **CI2, blueprint form.** With unit Beltrami vectors `B_k` (`∑_l |B_{k,l}|² = 1`),
`⟨W_i W_j⟩ = ∑_k (|a_k|²/2) (Id − k ⊗ k/|k|²)_{ij}`. -/
theorem beltrami_average_unit {κ : Type*} (S : Finset κ) (σ : κ ≃ κ) (ν : κ → Fin 3 → ℤ)
    (a : κ → ℂ) (B : κ → Fin 3 → ℂ)
    (hS : ∀ k ∈ S, σ k ∈ S)
    (hν : ∀ k ∈ S, ν (σ k) = -(ν k))
    (ha : ∀ k ∈ S, a (σ k) = conj (a k))
    (hB : ∀ k ∈ S, ∀ i, B (σ k) i = conj (B k i))
    (hinj : ∀ k ∈ S, ∀ l ∈ S, ν k = ν l → k = l)
    (hBel : ∀ k ∈ S, ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = ∑ l, ((ν k l : ℝ)) ^ 2
      ∧ (toC (fun m => (ν k m : ℝ)) ⬝ᵥ B k = 0)
      ∧ Complex.I • (toC (fun m => (ν k m : ℝ)) ⨯₃ B k) = (s : ℂ) • B k)
    (hunit : ∀ k ∈ S, ∑ l, (B k l * conj (B k l)).re = 1) (i j : Fin 3) :
    ∫ x : Torus 3, trigVec S a B ν x i * trigVec S a B ν x j
      = ((∑ k ∈ S, (‖a k‖ ^ 2 / 2) * proj (ν k) i j : ℝ) : ℂ) := by
  have key : ∀ k ∈ S, ‖a k‖ * ‖a k‖
      * (((∑ l, (B k l * conj (B k l)).re) / (2 * ∑ l, ((ν k l : ℝ)) ^ 2))
          * ((if i = j then ∑ l, ((ν k l : ℝ)) ^ 2 else 0) - (ν k i : ℝ) * (ν k j)))
      = ‖a k‖ ^ 2 / 2 * proj (ν k) i j := by
    intro k hk
    obtain ⟨t, ht0, ht, -, -⟩ := hBel k hk
    have hK : (∑ l, ((ν k l : ℝ)) ^ 2) ≠ 0 := by rw [← ht]; exact pow_ne_zero _ ht0
    have hsplit : ∀ X : ℝ, (1 / (2 * ∑ l, ((ν k l : ℝ)) ^ 2)) * X
        = (1 / 2) * (X / ∑ l, ((ν k l : ℝ)) ^ 2) := by
      intro X
      rw [one_div, mul_comm, ← div_eq_mul_inv, ← div_div, div_eq_iff hK, mul_assoc,
        div_mul_cancel₀ _ hK]
      ring
    rw [hunit k hk, hsplit, sub_div, proj]
    by_cases h : i = j <;> simp [h, div_self hK, zero_div] <;> ring
  rw [beltrami_average S σ ν a B hS hν ha hB hinj hBel i j]
  exact_mod_cast Finset.sum_congr rfl key

/-- **CI2, matrix form.** `⟨W ⊗ W⟩ = ∑_k (|a_k|²/2) (Id − k ⊗ k/|k|²)` as symmetric
`3×3` matrices; `⟨·⟩` is the average over `𝕋³` (normalised Haar measure, total mass `1`).
The entries are real because `W` is real-valued (`trigVec_real`). -/
theorem beltrami_average_matrix {κ : Type*} (S : Finset κ) (σ : κ ≃ κ) (ν : κ → Fin 3 → ℤ)
    (a : κ → ℂ) (B : κ → Fin 3 → ℂ)
    (hS : ∀ k ∈ S, σ k ∈ S)
    (hν : ∀ k ∈ S, ν (σ k) = -(ν k))
    (ha : ∀ k ∈ S, a (σ k) = conj (a k))
    (hB : ∀ k ∈ S, ∀ i, B (σ k) i = conj (B k i))
    (hinj : ∀ k ∈ S, ∀ l ∈ S, ν k = ν l → k = l)
    (hBel : ∀ k ∈ S, ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = ∑ l, ((ν k l : ℝ)) ^ 2
      ∧ (toC (fun m => (ν k m : ℝ)) ⬝ᵥ B k = 0)
      ∧ Complex.I • (toC (fun m => (ν k m : ℝ)) ⨯₃ B k) = (s : ℂ) • B k)
    (hunit : ∀ k ∈ S, ∑ l, (B k l * conj (B k l)).re = 1) :
    (Matrix.of fun i j : Fin 3 =>
        (((∫ x : Torus 3, trigVec S a B ν x i * trigVec S a B ν x j).re : ℝ)))
      = ∑ k ∈ S, (‖a k‖ ^ 2 / 2) • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
          - (1 / (∑ l, ((ν k l : ℝ)) ^ 2)) •
            (Matrix.of fun p q : Fin 3 => ((ν k p : ℝ) * (ν k q : ℝ) : ℝ))) := by
  ext i j
  have h : (∫ x : Torus 3, trigVec S a B ν x i * trigVec S a B ν x j).re
      = ∑ k ∈ S, (‖a k‖ ^ 2 / 2) * proj (ν k) i j := by
    rw [beltrami_average_unit S σ ν a B hS hν ha hB hinj hBel hunit i j, Complex.ofReal_re]
  rw [Matrix.sum_apply]
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, proj, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

#print axioms integral_wave
#print axioms average_outer
#print axioms trigVec_real
#print axioms beltrami_norm
#print axioms real_polarization
#print axioms beltrami_polarization
#print axioms beltrami_average
#print axioms beltrami_average_unit
#print axioms beltrami_average_matrix

end Unification.ConvexIntegration.BeltramiAverage
