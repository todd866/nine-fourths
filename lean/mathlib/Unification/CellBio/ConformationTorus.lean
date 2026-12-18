/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.NestedTorus
import Unification.TimeEquidistributed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Target occupancy on an idealized backbone torus

The model assigns two angles to each of `N` residues and fixes all remaining geometry and
terminal conventions. A target is any point of this ambient torus.

* `native_measure` gives the product Haar probability that every angle lies within `δ` of its
  target. For `0 < δ ≤ π` it is `(δ/π)^(2N)`. At fixed `0 < δ < π` this decreases exponentially
  with `N`. At `δ = π` it is one.
* `primeLog_target_occupancy` gives the same value for the limiting fraction of time in the
  target neighbourhood when the `2N` angles have speeds `c log p` for the primes up to a cutoff.
  The starting phase is arbitrary and the common speed factor `c` is any nonzero real number.
  The proof translates the target by the starting phase and rescales time by `|c|`.
  Reflection handles negative speeds. Open and closed target balls have the same measure,
  so the bounds from equidistribution give the occupation limit.
* For `N > 0`, repeating one angle pair gives an injective map. For the repeated speeds
  `log 2` and `log 3`, `diagonal_lockSubtorus` identifies the zero lock level on the turn
  torus: all even coordinates agree and all odd coordinates agree. Combined with
  `frequencyRank_and_lockLevel`, the locks `e_j − e_i` from `diagonal_lockLattice_iff` mean that
  coordinates with the same speed keep their initial difference along the flow (not stated
  separately here).
* For natural numbers `p, q` with `p > 0`, a rotation by `q/p` turns advances the lift by `q`
  turns in `p` steps. If `p` and `q` are coprime, the phase has order `p` and the first `p`
  phases are distinct. The rotation angle is an independent input.
* If the full rational span of the integer locks has rank `r`, the frequency rank is `2N − r`
  and the orbit stays in the coset with the initial lock readings. A family of `r` independent
  locks alone gives the upper bound `2N − r`.
-/

namespace Unification.CellBio.ConformationTorus

open Unification.TimeLineHull Unification.TimeLineMoments Unification.TimeEquidistributed
  Unification.NestedTorus
open scoped BigOperators Topology
open Set Metric MeasureTheory Filter

noncomputable section

/-! ## The native neighbourhood -/

/-- **DEFINITION**. One circle `ℝ / 2πℤ` for each dihedral angle. -/
abbrev Angle := AddCircle (2 * Real.pi)

/-- **DEFINITION**. The conformation torus `T^{2N}`: two angles for each of `N` residues. -/
abbrev Conformation (N : ℕ) := Fin (2 * N) → Angle

/-- **DEFINITION**. The native neighbourhood `U_δ(θ*)`: every angle lies within `δ` of the target,
distance taken on the circle. -/
def nativeNbhd {ι : Type*} (tgt : ι → Angle) (δ : ℝ) : Set (ι → Angle) :=
  {θ | ∀ j, dist (θ j) (tgt j) < δ}

lemma nativeNbhd_eq_ball {ι : Type*} [Fintype ι] (tgt : ι → Angle) {δ : ℝ} (hδ : 0 < δ) :
    nativeNbhd tgt δ = ball tgt δ := by
  ext θ
  simp only [nativeNbhd, mem_ofPred_eq, mem_ball, dist_pi_lt_iff hδ]

/-- Normalised Haar measure of one arc `|x − x*| < δ` on `ℝ / 2πℤ`, for `0 < δ ≤ π`. -/
lemma haar_arc {x : Angle} {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    AddCircle.haarAddCircle (ball x δ) = ENNReal.ofReal (δ / Real.pi) := by
  have hle : 2 * δ ≤ 2 * Real.pi := by linarith
  have hclosed : volume (closedBall x δ) = ENNReal.ofReal (2 * δ) := by
    rw [AddCircle.volume_closedBall]
    simp [min_eq_right hle]
  have hball : volume (ball x δ) = ENNReal.ofReal (2 * δ) := by
    have heq : volume (closedBall x δ) = volume (ball x δ) :=
      measure_congr (AddCircle.closedBall_ae_eq_ball (x := x) (ε := δ))
    rw [← heq, hclosed]
  have hsmul : volume (ball x δ) =
      ENNReal.ofReal (2 * Real.pi) * AddCircle.haarAddCircle (ball x δ) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    rfl
  have hmul : ENNReal.ofReal (2 * Real.pi) * AddCircle.haarAddCircle (ball x δ) =
      ENNReal.ofReal (2 * δ) := by
    rw [← hsmul, hball]
  have hc0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  rw [(ENNReal.eq_div_iff hc0 ENNReal.ofReal_ne_top).2 hmul,
    ← ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  congr 1
  field_simp

lemma haar_closedArc {x : Angle} {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    AddCircle.haarAddCircle (closedBall x δ) = ENNReal.ofReal (δ / Real.pi) := by
  have hle : 2 * δ ≤ 2 * Real.pi := by linarith
  have hclosed : volume (closedBall x δ) = ENNReal.ofReal (2 * δ) := by
    rw [AddCircle.volume_closedBall]
    simp [min_eq_right hle]
  have hsmul : volume (closedBall x δ) =
      ENNReal.ofReal (2 * Real.pi) * AddCircle.haarAddCircle (closedBall x δ) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    rfl
  have hmul : ENNReal.ofReal (2 * Real.pi) * AddCircle.haarAddCircle (closedBall x δ) =
      ENNReal.ofReal (2 * δ) := by
    rw [← hsmul, hclosed]
  have hc0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  rw [(ENNReal.eq_div_iff hc0 ENNReal.ofReal_ne_top).2 hmul,
    ← ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  congr 1
  field_simp

/-- For `0 < δ ≤ π`, a sup-metric ball on a torus of `d` circles has product Haar measure
`(δ/π)^d`. -/
lemma haar_ball_pi {ι : Type*} [Fintype ι] (θ : ι → Angle) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (Measure.pi fun _ : ι => AddCircle.haarAddCircle) (ball θ δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ Fintype.card ι) := by
  rw [Measure.pi_ball (fun _ => AddCircle.haarAddCircle) θ hδ0]
  simp only [haar_arc hδ0 hδπ]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (div_nonneg hδ0.le Real.pi_pos.le)]

lemma haar_closedBall_pi {ι : Type*} [Fintype ι] (θ : ι → Angle) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (Measure.pi fun _ : ι => AddCircle.haarAddCircle) (closedBall θ δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ Fintype.card ι) := by
  rw [Measure.pi_closedBall (fun _ => AddCircle.haarAddCircle) θ hδ0.le]
  simp only [haar_closedArc hδ0 hδπ]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (div_nonneg hδ0.le Real.pi_pos.le)]

/-- **THEOREM**. The Haar probability measure of the native neighbourhood `U_δ(θ*)` is
`(δ/π)^{2N}` whenever `0 < δ ≤ π`. -/
theorem native_measure {N : ℕ} (tgt : Conformation N) {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (Measure.pi fun _ : Fin (2 * N) => AddCircle.haarAddCircle) (nativeNbhd tgt δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ (2 * N)) := by
  rw [nativeNbhd_eq_ball tgt hδ0]
  simpa [Fintype.card_fin] using haar_ball_pi tgt hδ0 hδπ

/-- For a fixed radius `0 < δ < π`, target probabilities tend to zero as
the number of angle pairs grows, for every choice of targets. -/
theorem native_measure_tendsto_zero (tgt : (N : ℕ) → Conformation N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ < Real.pi) :
    Tendsto (fun N => (Measure.pi fun _ : Fin (2 * N) => AddCircle.haarAddCircle)
      (nativeNbhd (tgt N) δ)) atTop (𝓝 0) := by
  have hpos := div_pos hδ0 Real.pi_pos
  have hlt : δ / Real.pi < 1 := (div_lt_one Real.pi_pos).2 hδπ
  have hsq : (δ / Real.pi) ^ 2 < 1 := by nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
  simpa only [native_measure _ hδ0 hδπ.le, pow_mul, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq)

/-- At a half-turn the open target neighbourhood has full measure. -/
theorem native_measure_pi {N : ℕ} (tgt : Conformation N) :
    (Measure.pi fun _ : Fin (2 * N) => AddCircle.haarAddCircle)
      (nativeNbhd tgt Real.pi) = 1 := by
  simp [native_measure tgt Real.pi_pos le_rfl, Real.pi_pos.ne']

/-! ## Target occupancy along the prime-log flow -/

/-- **DEFINITION**. The fraction of `t ∈ [0, T]` for which the prime-log time line sits in `A`. -/
def visitFrac (s : Finset ℕ) (A : Set (PhaseTorus s)) (T : ℝ) : ENNReal :=
  ENNReal.ofReal T⁻¹ * volume {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ timePhase s t ∈ A}

lemma visitFrac_mono {s : Finset ℕ} {A B : Set (PhaseTorus s)} (hAB : A ⊆ B) (T : ℝ) :
    visitFrac s A T ≤ visitFrac s B T := by
  show ENNReal.ofReal T⁻¹ * volume {t | t ∈ Icc (0 : ℝ) T ∧ timePhase s t ∈ A} ≤
      ENNReal.ofReal T⁻¹ * volume {t | t ∈ Icc (0 : ℝ) T ∧ timePhase s t ∈ B}
  gcongr

lemma torusMeasure_ball {P : ℕ} (θ : PhaseTorus (primeClocks P)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    torusMeasure (primeClocks P) (ball θ δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ Fintype.card ↥(primeClocks P)) := by
  simpa [torusMeasure] using haar_ball_pi θ hδ0 hδπ

lemma torusMeasure_closedBall {P : ℕ} (θ : PhaseTorus (primeClocks P)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    torusMeasure (primeClocks P) (closedBall θ δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ Fintype.card ↥(primeClocks P)) := by
  simpa [torusMeasure] using haar_closedBall_pi θ hδ0 hδπ

/-- For `0 < δ ≤ π`, the time fraction in an open ball of radius `δ` tends to its Haar measure. -/
lemma tendsto_visitFrac_ball {P : ℕ} (θ : PhaseTorus (primeClocks P)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (visitFrac (primeClocks P) (ball θ δ)) atTop
      (𝓝 (torusMeasure (primeClocks P) (ball θ δ))) := by
  have hliminf : torusMeasure (primeClocks P) (ball θ δ) ≤
      liminf (visitFrac (primeClocks P) (ball θ δ)) atTop :=
    timeAvg_set_liminf_ge P (isOpen_ball (x := θ) (ε := δ))
  have hlimsupF : limsup (visitFrac (primeClocks P) (closedBall θ δ)) atTop ≤
      torusMeasure (primeClocks P) (closedBall θ δ) :=
    timeAvg_set_limsup_le P (isClosed_closedBall (x := θ) (ε := δ))
  have hle : ∀ T, visitFrac (primeClocks P) (ball θ δ) T ≤
      visitFrac (primeClocks P) (closedBall θ δ) T :=
    fun T => visitFrac_mono ball_subset_closedBall T
  have hlimsup : limsup (visitFrac (primeClocks P) (ball θ δ)) atTop ≤
      torusMeasure (primeClocks P) (ball θ δ) := by
    calc limsup (visitFrac (primeClocks P) (ball θ δ)) atTop
        ≤ limsup (visitFrac (primeClocks P) (closedBall θ δ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hle)
      _ ≤ torusMeasure (primeClocks P) (closedBall θ δ) := hlimsupF
      _ = torusMeasure (primeClocks P) (ball θ δ) := by
          rw [torusMeasure_ball θ hδ0 hδπ, torusMeasure_closedBall θ hδ0 hδπ]
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- Speeding the time line up by `c > 0` only reparametrises the long-time fraction. -/
lemma visitFrac_comp_mul {s : Finset ℕ} {c : ℝ} (hc : 0 < c)
    (A : Set (PhaseTorus s)) (T : ℝ) :
    ENNReal.ofReal T⁻¹ * volume {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ timePhase s (c * t) ∈ A} =
      visitFrac s A (c * T) := by
  by_cases hT : 0 < T
  · let P : Set ℝ := {u | timePhase s u ∈ A}
    have hset : {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ timePhase s (c * t) ∈ A} =
        (fun t => c * t) ⁻¹' (P ∩ Icc (0 : ℝ) (c * T)) := by
      ext t
      simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_Icc, P]
      constructor
      · intro ⟨⟨ht0, htT⟩, hA⟩
        exact ⟨hA, mul_nonneg hc.le ht0, mul_le_mul_of_nonneg_left htT hc.le⟩
      · intro ⟨hA, ht0, htT⟩
        rw [mul_comm] at ht0
        exact ⟨⟨nonneg_of_mul_nonneg_left ht0 hc, le_of_mul_le_mul_left htT hc⟩, hA⟩
    rw [hset, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le)]
    have hinv : T⁻¹ * c⁻¹ = (c * T)⁻¹ := by field_simp
    rw [hinv]
    simp only [visitFrac, P]
    congr 2
    ext u
    simp [and_comm]
  · have hTle : T ≤ 0 := le_of_not_gt hT
    have h1 : ENNReal.ofReal T⁻¹ = 0 := ENNReal.ofReal_of_nonpos (inv_nonpos.mpr hTle)
    have h2 : ENNReal.ofReal (c * T)⁻¹ = 0 :=
      ENNReal.ofReal_of_nonpos
        (inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hTle))
    rw [visitFrac, h1, h2, zero_mul, zero_mul]

lemma tendsto_visitFrac_scaled {P : ℕ} {c : ℝ} (hc : 0 < c)
    (θ : PhaseTorus (primeClocks P)) {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ timePhase (primeClocks P) (c * t) ∈ ball θ δ})
      atTop (𝓝 (torusMeasure (primeClocks P) (ball θ δ))) := by
  have hfun : (fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc (0 : ℝ) T ∧
          timePhase (primeClocks P) (c * t) ∈ ball θ δ}) =
      fun T => visitFrac (primeClocks P) (ball θ δ) (c * T) := by
    funext T
    exact visitFrac_comp_mul hc (ball θ δ) T
  rw [hfun]
  exact (tendsto_visitFrac_ball θ hδ0 hδπ).comp (tendsto_id.const_mul_atTop hc)

lemma timePhase_neg (s : Finset ℕ) (t : ℝ) : timePhase s (-t) = -timePhase s t := by
  funext q
  simp [timePhase, neg_mul]

lemma dist_translate {s : Finset ℕ} (a x y : PhaseTorus s) :
    dist (a + x) y = dist x (y - a) := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  ext q
  simp [Pi.add_apply, Pi.sub_apply]
  abel

lemma neg_mem_ball_iff {s : Finset ℕ} (φ z : PhaseTorus s) (δ : ℝ) :
    -φ ∈ ball z δ ↔ φ ∈ ball (-z) δ := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
  have : -φ - z = -(φ - -z) := by
    ext q
    simp
    abel
  rw [this, norm_neg]

/-- **DEFINITION**. Dihedral angles drifting from `θ₀` at frequencies `c log p`. -/
def dihedralFlow (s : Finset ℕ) (c : ℝ) (θ₀ : PhaseTorus s) (t : ℝ) : PhaseTorus s :=
  fun q => θ₀ q + timePhase s (c * t) q

lemma dihedralFlow_mem_ball_iff {s : Finset ℕ} (c : ℝ) (θ₀ tgt : PhaseTorus s) (δ : ℝ) (t : ℝ) :
    dihedralFlow s c θ₀ t ∈ ball tgt δ ↔ timePhase s (c * t) ∈ ball (tgt - θ₀) δ := by
  unfold dihedralFlow
  rw [mem_ball, mem_ball]
  change dist (θ₀ + timePhase s (c * t)) tgt < δ ↔ dist (timePhase s (c * t)) (tgt - θ₀) < δ
  rw [dist_translate]

/-- The frequencies `c log p` for the primes `p ≤ P` are linearly independent over `ℚ` when
`c ≠ 0`. -/
lemma blindFreq_independent (P : ℕ) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun q : ↥(primeClocks P) => c * Real.log (q : ℕ)) := by
  let p : ↥(primeClocks P) → Nat.Primes := fun q => ⟨q.1, primeClocks_prime P q.1 q.2⟩
  have hinj : Function.Injective p := by
    intro a b h
    apply Subtype.ext
    exact congrArg (Subtype.val : Nat.Primes → ℕ) h
  have hlog : LinearIndependent ℚ (fun q : ↥(primeClocks P) => Real.log (q : ℕ)) :=
    primeLog_independent p hinj
  rw [linearIndependent_iff'] at hlog ⊢
  intro s g hg i hi
  apply hlog s g ?_ i hi
  have hfac : ∑ j ∈ s, g j • (c * Real.log (j : ℕ)) =
      c • ∑ j ∈ s, g j • Real.log (j : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def]
    exact mul_left_comm ((algebraMap ℚ ℝ) (g j)) c (Real.log (j : ℕ))
  rw [hfac] at hg
  exact (smul_eq_zero.mp hg).resolve_left hc

/-- **THEOREM**. For `0 < δ ≤ π`, along the drift `θ_j(t) = θ_j(0) + c t log p_j`, with `π(P) = 2N` and
`c ≠ 0`, the fraction of time spent in `U_δ(θ*)` tends to `(δ/π)^{2N}`. -/
theorem primeLog_target_occupancy {N : ℕ} (P : ℕ) (hcount : Nat.primeCounting P = 2 * N) {c : ℝ}
    (hc : c ≠ 0) (θ₀ tgt : PhaseTorus (primeClocks P)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδπ : δ ≤ Real.pi) :
    Tendsto (fun T => ENNReal.ofReal T⁻¹ * volume {t : ℝ | t ∈ Icc (0 : ℝ) T ∧
        dihedralFlow (primeClocks P) c θ₀ t ∈ nativeNbhd tgt δ}) atTop
      (𝓝 (ENNReal.ofReal ((δ / Real.pi) ^ (2 * N)))) := by
  have hcard : Fintype.card ↥(primeClocks P) = 2 * N := by
    rw [Fintype.card_coe, primeClocks_card, hcount]
  have hball : nativeNbhd tgt δ = ball tgt δ := nativeNbhd_eq_ball tgt hδ0
  have hμ : torusMeasure (primeClocks P) (ball (tgt - θ₀) δ) =
      ENNReal.ofReal ((δ / Real.pi) ^ (2 * N)) := by
    rw [torusMeasure_ball (tgt - θ₀) hδ0 hδπ, hcard]
  have hset : ∀ T, {t : ℝ | t ∈ Icc (0 : ℝ) T ∧
        dihedralFlow (primeClocks P) c θ₀ t ∈ nativeNbhd tgt δ} =
      {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ timePhase (primeClocks P) (c * t) ∈ ball (tgt - θ₀) δ} := by
    intro T
    ext t
    simp only [mem_ofPred_eq, hball, and_congr_right_iff]
    intro _
    exact dihedralFlow_mem_ball_iff c θ₀ tgt δ t
  simp_rw [hset]
  rcases lt_trichotomy c 0 with hcneg | hc0 | hcpos
  · have hb : 0 < -c := neg_pos.mpr hcneg
    have hnegset : ∀ T, {t : ℝ | t ∈ Icc (0 : ℝ) T ∧
          timePhase (primeClocks P) (c * t) ∈ ball (tgt - θ₀) δ} =
        {t : ℝ | t ∈ Icc (0 : ℝ) T ∧
          timePhase (primeClocks P) ((-c) * t) ∈ ball (-(tgt - θ₀)) δ} := by
      intro T
      ext t
      simp only [mem_ofPred_eq]
      constructor
      · intro ⟨ht, hmem⟩
        refine ⟨ht, ?_⟩
        have htime : timePhase (primeClocks P) (c * t) =
            -timePhase (primeClocks P) ((-c) * t) := by
          rw [show c * t = -((-c) * t) by ring, timePhase_neg]
        rw [htime] at hmem
        exact (neg_mem_ball_iff _ _ δ).1 hmem
      · intro ⟨ht, hmem⟩
        refine ⟨ht, ?_⟩
        have htime : timePhase (primeClocks P) (c * t) =
            -timePhase (primeClocks P) ((-c) * t) := by
          rw [show c * t = -((-c) * t) by ring, timePhase_neg]
        rw [htime, neg_mem_ball_iff]
        exact hmem
    simp_rw [hnegset]
    have hμneg : torusMeasure (primeClocks P) (ball (-(tgt - θ₀)) δ) =
        ENNReal.ofReal ((δ / Real.pi) ^ (2 * N)) := by
      rw [torusMeasure_ball _ hδ0 hδπ, hcard]
    have hlim := tendsto_visitFrac_scaled hb (-(tgt - θ₀)) hδ0 hδπ
    rwa [hμneg] at hlim
  · exact absurd hc0 hc
  · have hlim := tendsto_visitFrac_scaled hcpos (tgt - θ₀) hδ0 hδπ
    rwa [hμ] at hlim

/-! ## Repeated angle pairs -/

/-- **DEFINITION**. The conformation in which every residue has the same backbone angles
`(φ, ψ)`. Even coordinates are `φ`, odd coordinates are `ψ`. -/
def lockedConformation (N : ℕ) (φ ψ : Angle) : Conformation N :=
  fun j => if Even (j : ℕ) then φ else ψ

/-- **DEFINITION**. Logarithms of `2` and `3`, used as a pair of `ℚ`-independent speeds. -/
def twoThreeLog (i : Fin 2) : ℝ := if i = 0 then Real.log 2 else Real.log 3

lemma twoThreeLog_independent : LinearIndependent ℚ twoThreeLog := by
  classical
  let p : Fin 2 → Nat.Primes :=
    fun i => if i = 0 then ⟨2, Nat.prime_two⟩ else ⟨3, Nat.prime_three⟩
  have hinj : Function.Injective p := by
    intro a b h
    have hv : ((p a : Nat.Primes) : ℕ) = p b := congrArg Subtype.val h
    fin_cases a <;> fin_cases b
    · rfl
    · simp [p] at hv
    · simp [p] at hv
    · rfl
  have h := primeLog_independent p hinj
  have hfun : (fun i => Real.log ((p i : Nat.Primes) : ℕ)) = twoThreeLog := by
    funext i
    fin_cases i <;> simp [twoThreeLog, p]
  simpa [hfun] using h

lemma logTwoThree_int {a b : ℤ}
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) : a = 0 ∧ b = 0 := by
  have hli := twoThreeLog_independent
  rw [linearIndependent_iff_injective_fintypeLinearCombination] at hli
  let f : Fin 2 → ℚ := fun i => if i = 0 then (a : ℚ) else (b : ℚ)
  have hf0 : Fintype.linearCombination ℚ twoThreeLog f = 0 := by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_two]
    simp only [twoThreeLog, f, Algebra.smul_def]
    push_cast
    exact h
  have hf : f = 0 := hli (by simpa using hf0)
  constructor
  · have := congrFun hf 0
    simp [f] at this
    exact_mod_cast this
  · have := congrFun hf 1
    simp [f] at this
    exact_mod_cast this

/-- **DEFINITION**. Equal φ-speed `log 2` on even coordinates and equal ψ-speed `log 3` on odd
coordinates. -/
def diagonalFrequency (N : ℕ) : Fin (2 * N) → ℝ :=
  fun j => if Even (j : ℕ) then Real.log 2 else Real.log 3

lemma frequencyRank_diagonal {N : ℕ} (hN : 0 < N) : frequencyRank (diagonalFrequency N) = 2 := by
  have hspan : Submodule.span ℚ (Set.range (diagonalFrequency N)) =
      Submodule.span ℚ (Set.range twoThreeLog) := by
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : Even (j : ℕ)
      · exact ⟨0, by simp [twoThreeLog, diagonalFrequency, hj]⟩
      · exact ⟨1, by simp [twoThreeLog, diagonalFrequency, hj]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · have h0 : Even (0 : ℕ) := by decide
        exact ⟨⟨0, by omega⟩, by simp [diagonalFrequency, twoThreeLog, h0]⟩
      · have h1 : ¬Even (1 : ℕ) := by decide
        exact ⟨⟨1, by omega⟩, by simp [diagonalFrequency, twoThreeLog, h1]⟩
  rw [frequencyRank, hspan]
  simpa [Fintype.card_fin] using finrank_span_eq_card twoThreeLog_independent

/-- Even and odd dihedral coordinates. -/
def evenIdx (N : ℕ) : Finset (Fin (2 * N)) := Finset.univ.filter fun j => Even (j : ℕ)

def oddIdx (N : ℕ) : Finset (Fin (2 * N)) := Finset.univ.filter fun j => ¬Even (j : ℕ)

lemma even_odd_disjoint (N : ℕ) : Disjoint (evenIdx N) (oddIdx N) := by
  rw [Finset.disjoint_left]
  intro j hj ho
  simp only [evenIdx, oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj ho
  exact ho hj

lemma even_odd_union (N : ℕ) : evenIdx N ∪ oddIdx N = Finset.univ := by
  ext j
  simp only [evenIdx, oddIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact em (Even (j : ℕ))

lemma diagonal_dot (N : ℕ) (k : Fin (2 * N) → ℤ) :
    ∑ j, (k j : ℝ) * diagonalFrequency N j =
      Real.log 2 * ∑ j ∈ evenIdx N, (k j : ℝ) +
        Real.log 3 * ∑ j ∈ oddIdx N, (k j : ℝ) := by
  classical
  have hun := even_odd_union N
  have hdis := even_odd_disjoint N
  have hsplit : ∑ j, (k j : ℝ) * diagonalFrequency N j =
      ∑ j ∈ evenIdx N, (k j : ℝ) * diagonalFrequency N j +
        ∑ j ∈ oddIdx N, (k j : ℝ) * diagonalFrequency N j := by
    rw [← hun, Finset.sum_union hdis]
  rw [hsplit]
  have he : ∑ j ∈ evenIdx N, (k j : ℝ) * diagonalFrequency N j =
      Real.log 2 * ∑ j ∈ evenIdx N, (k j : ℝ) := by
    have hcong : ∑ j ∈ evenIdx N, (k j : ℝ) * diagonalFrequency N j =
        ∑ j ∈ evenIdx N, Real.log 2 * (k j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : Even (j : ℕ) := by
        simpa only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      simp [diagonalFrequency, hj', mul_comm]
    rw [hcong, ← Finset.mul_sum]
  have ho : ∑ j ∈ oddIdx N, (k j : ℝ) * diagonalFrequency N j =
      Real.log 3 * ∑ j ∈ oddIdx N, (k j : ℝ) := by
    have hcong : ∑ j ∈ oddIdx N, (k j : ℝ) * diagonalFrequency N j =
        ∑ j ∈ oddIdx N, Real.log 3 * (k j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : ¬Even (j : ℕ) := by
        simpa only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      simp [diagonalFrequency, hj', mul_comm]
    rw [hcong, ← Finset.mul_sum]
  rw [he, ho]

lemma diagonal_lockLattice_iff {N : ℕ} (k : Fin (2 * N) → ℤ) :
    k ∈ lockLattice (diagonalFrequency N) ↔
      ∑ j ∈ evenIdx N, k j = 0 ∧ ∑ j ∈ oddIdx N, k j = 0 := by
  rw [lockLattice, LinearMap.mem_ker, Fintype.linearCombination_apply]
  simp_rw [zsmul_eq_mul, diagonal_dot]
  constructor
  · intro h
    have hcast : Real.log 2 * ((∑ j ∈ evenIdx N, k j : ℤ) : ℝ) +
        Real.log 3 * ((∑ j ∈ oddIdx N, k j : ℤ) : ℝ) = 0 := by
      simpa [Int.cast_sum] using h
    exact logTwoThree_int (by simpa [mul_comm] using hcast)
  · intro ⟨he, ho⟩
    have he' : ∑ j ∈ evenIdx N, (k j : ℝ) = 0 := by
      rw [← Int.cast_sum, he, Int.cast_zero]
    have ho' : ∑ j ∈ oddIdx N, (k j : ℝ) = 0 := by
      rw [← Int.cast_sum, ho, Int.cast_zero]
    simp [he', ho']

lemma diagonal_lockSubtorus {N : ℕ} (hN : 0 < N) :
    lockSubtorus (lockLattice (diagonalFrequency N)) =
      {θ : Fin (2 * N) → AddCircle (1 : ℝ) |
        ∀ j, θ j = if Even (j : ℕ) then θ ⟨0, by omega⟩ else θ ⟨1, by omega⟩} := by
  classical
  have h0lt : (0 : ℕ) < 2 * N := by omega
  have h1lt : (1 : ℕ) < 2 * N := by omega
  let i0 : Fin (2 * N) := ⟨0, h0lt⟩
  let i1 : Fin (2 * N) := ⟨1, h1lt⟩
  have hi0e : Even (i0 : ℕ) := by
    unfold i0
    change Even 0
    decide
  have hi1o : ¬Even (i1 : ℕ) := by
    unfold i1
    change ¬Even 1
    decide
  have hi0eq : i0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hi1eq : i1 = ⟨1, by omega⟩ := Fin.ext rfl
  have hi0mem : i0 ∈ evenIdx N := by
    simp only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and, hi0e]
  have hi1mem : i1 ∈ oddIdx N := by
    simp only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi1o
  ext θ
  constructor
  · intro hθ j
    by_cases hj : Even (j : ℕ)
    · by_cases hje : j = i0
      · subst hje
        rw [ite_eq_left hi0e, hi0eq]
      · let k : Fin (2 * N) → ℤ := Pi.single j 1 - Pi.single i0 1
        have hk : k ∈ lockLattice (diagonalFrequency N) := by
          rw [diagonal_lockLattice_iff]
          have hjmem : j ∈ evenIdx N := by simp [evenIdx, hj]
          have hsumEven : ∑ i ∈ evenIdx N, k i = 0 := by
            simp only [k, Pi.sub_apply, Finset.sum_sub_distrib]
            have hsingle (a : Fin (2 * N)) (ha : a ∈ evenIdx N) :
                ∑ i ∈ evenIdx N, Pi.single a (1 : ℤ) i = 1 := by
              rw [Finset.sum_eq_single_of_mem a ha]
              · simp
              · intro b hb hba
                simp [Pi.single_eq_of_ne hba]
            have hoddZero (a : Fin (2 * N)) (ha : a ∈ evenIdx N) :
                ∑ i ∈ oddIdx N, Pi.single a (1 : ℤ) i = 0 := by
              apply Finset.sum_eq_zero
              intro b hb
              have hne : b ≠ a := by
                intro hba
                have hb' : ¬Even (b : ℕ) := by
                  simpa only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hb
                have ha' : Even (a : ℕ) := by
                  simpa only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and] using ha
                rw [hba] at hb'
                exact hb' ha'
              simp [Pi.single_eq_of_ne hne]
            rw [hsingle j hjmem, hsingle i0 hi0mem]
            simp
          have hsumOdd : ∑ i ∈ oddIdx N, k i = 0 := by
            simp only [k, Pi.sub_apply, Finset.sum_sub_distrib]
            have hoddZero (a : Fin (2 * N)) (ha : a ∈ evenIdx N) :
                ∑ i ∈ oddIdx N, Pi.single a (1 : ℤ) i = 0 := by
              apply Finset.sum_eq_zero
              intro b hb
              have hne : b ≠ a := by
                intro hba
                have hb' : ¬Even (b : ℕ) := by
                  simpa only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hb
                have ha' : Even (a : ℕ) := by
                  simpa only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and] using ha
                rw [hba] at hb'
                exact hb' ha'
              simp [Pi.single_eq_of_ne hne]
            rw [hoddZero j (by simp [evenIdx, hj]), hoddZero i0 hi0mem]
            simp
          exact ⟨hsumEven, hsumOdd⟩
        have hsum := hθ k hk
        have hread : ∑ i, k i • θ i = θ j - θ i0 := by
          simp only [k, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
          simp
        rw [Spine.Torus.χ, hread] at hsum
        rw [ite_eq_left hj, sub_eq_zero.mp hsum, hi0eq]
    · by_cases hjo : j = i1
      · subst hjo
        rw [ite_eq_right hi1o, hi1eq]
      · let k : Fin (2 * N) → ℤ := Pi.single j 1 - Pi.single i1 1
        have hk : k ∈ lockLattice (diagonalFrequency N) := by
          rw [diagonal_lockLattice_iff]
          have hjmem : j ∈ oddIdx N := by
            simp only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hj
          have hsingleOdd (a : Fin (2 * N)) (ha : a ∈ oddIdx N) :
              ∑ i ∈ oddIdx N, Pi.single a (1 : ℤ) i = 1 := by
            rw [Finset.sum_eq_single_of_mem a ha]
            · simp
            · intro b hb hba
              simp [Pi.single_eq_of_ne hba]
          have hevenZero (a : Fin (2 * N)) (ha : a ∈ oddIdx N) :
              ∑ i ∈ evenIdx N, Pi.single a (1 : ℤ) i = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            have hne : b ≠ a := by
              intro hba
              have hb' : Even (b : ℕ) := by
                simpa only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hb
              have ha' : ¬Even (a : ℕ) := by
                simpa only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using ha
              rw [hba] at hb'
              exact ha' hb'
            simp [Pi.single_eq_of_ne hne]
          refine ⟨?_, ?_⟩
          · simp only [k, Pi.sub_apply, Finset.sum_sub_distrib]
            rw [hevenZero j hjmem, hevenZero i1 hi1mem]
            simp
          · simp only [k, Pi.sub_apply, Finset.sum_sub_distrib]
            rw [hsingleOdd j hjmem, hsingleOdd i1 hi1mem]
            simp
        have hsum := hθ k hk
        have hread : ∑ i, k i • θ i = θ j - θ i1 := by
          simp only [k, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
          simp
        rw [Spine.Torus.χ, hread] at hsum
        rw [ite_eq_right hj, sub_eq_zero.mp hsum, hi1eq]
  · intro hθ k hk
    rw [diagonal_lockLattice_iff] at hk
    have hsplit : ∑ i, k i • θ i =
        ∑ i ∈ evenIdx N, k i • θ i0 + ∑ i ∈ oddIdx N, k i • θ i1 := by
      have hun := even_odd_union N
      have hdis := even_odd_disjoint N
      rw [← hun, Finset.sum_union hdis]
      refine congrArg₂ HAdd.hAdd ?_ ?_
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : Even (i : ℕ) := by
          simpa only [evenIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        simp [hθ i, hi', i0]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : ¬Even (i : ℕ) := by
          simpa only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        simp [hθ i, hi', i1]
    rw [Spine.Torus.χ, hsplit, ← Finset.sum_smul, ← Finset.sum_smul, hk.1, hk.2, zero_zsmul, zero_zsmul,
      add_zero]

lemma nsmul_sub_cancel {u : AddCircle (1 : ℝ)} {m n : ℕ} (h : m • u = n • u) (hle : n ≤ m) :
    (m - n) • u = 0 := by
  have hsum : (n + (m - n)) • u = n • u := by
    rw [Nat.add_sub_of_le hle]
    exact h
  rw [add_nsmul, add_comm] at hsum
  have hsub : (m - n) • u = n • u - n • u := eq_sub_of_add_eq hsum
  simpa [sub_self] using hsub

/-- Different pairs give different repeated angle sequences when there is at least one residue. -/
theorem lockedConformation_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (fun a : Angle × Angle => lockedConformation N a.1 a.2) := by
  intro a b h
  have hφ := congrFun h ⟨0, by omega⟩
  have hψ := congrFun h ⟨1, by omega⟩
  have h0 : Even (0 : ℕ) := by decide
  have h1 : ¬Even (1 : ℕ) := by decide
  simp [lockedConformation, h0, h1] at hφ hψ
  exact Prod.ext hφ hψ

/-- Rational rank of all relations between the repeated speeds. -/
theorem lockRank_diagonal {N : ℕ} (hN : 0 < N) :
    Module.finrank ℚ (lockSpan (diagonalFrequency N)) = 2 * (N - 1) := by
  have h := frequencyRank_add_lockRank (diagonalFrequency N)
  rw [Fintype.card_fin, frequencyRank_diagonal hN] at h
  omega

/-! ## Rational rotation in turns -/

/-- Real angle in turns after `i` steps of size `q/p`, starting at zero. -/
def rotationLift (p q i : ℕ) : ℝ := i • ((q : ℝ) / p)

/-- Reducing the lifted angle modulo one turn gives the iterated circle rotation. -/
theorem rotationLift_mod_one (p q i : ℕ) :
    (rotationLift p q i : AddCircle (1 : ℝ)) = i • (↑((q : ℝ) / p) : AddCircle (1 : ℝ)) :=
  AddCircle.coe_nsmul 1

/-- For natural `p, q` with `p > 0`, the lift advances by exactly `q` turns in any `p` steps. -/
theorem rotationLift_add_period {p : ℕ} (hp : 0 < p) (q i : ℕ) :
    rotationLift p q (i + p) - rotationLift p q i = q := by
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  simp only [rotationLift, nsmul_eq_mul, Nat.cast_add, add_mul]
  field_simp [hp']
  ring

/-- Positive numerator and denominator give a strictly increasing lift. -/
theorem rotationLift_strictMono {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    StrictMono (rotationLift p q) := by
  intro i j hij
  simpa only [rotationLift, nsmul_eq_mul] using
    mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij)
      (div_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hp))

/-- For coprime natural `p, q` with `p > 0`, the phase `q/p` has order `p` and the first `p`
angular positions are distinct. -/
theorem rational_rotation_orbit {p q : ℕ} (hp : 0 < p) (hgcd : Nat.gcd p q = 1) :
    addOrderOf (↑((q : ℝ) / p) : AddCircle (1 : ℝ)) = p ∧
      Function.Injective (fun i : Fin p => (i : ℕ) • (↑((q : ℝ) / p) : AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hgcd' : q.gcd p = 1 := by rwa [Nat.gcd_comm]
  have hord : addOrderOf (↑((q : ℝ) / p) : AddCircle (1 : ℝ)) = p := by
    simpa only [mul_one] using
      AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := q) hp hgcd'
  refine ⟨hord, fun a b hab => Fin.ext ?_⟩
  apply nsmul_injOn_Iio_addOrderOf _ _ hab <;> rw [hord]
  exacts [a.isLt, b.isLt]

/-! ## Frequency rank and conserved lock readings -/

/-- **DEFINITION**. Conformations whose integer locks read the same values as `θ`. -/
def lockLevel {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℤ))
    (θ : ι → AddCircle (1 : ℝ)) : Set (ι → AddCircle (1 : ℝ)) :=
  {φ | ∀ k ∈ L, ∑ i, k i • φ i = ∑ i, k i • θ i}

lemma lockLevel_eq_coset {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℤ))
    (θ : ι → AddCircle (1 : ℝ)) :
    lockLevel L θ = (fun φ => θ + φ) '' lockSubtorus L := by
  ext φ
  constructor
  · intro hφ
    refine ⟨fun i => φ i - θ i, ?_, ?_⟩
    · intro k hk
      have h := hφ k hk
      simp only [Spine.Torus.χ, smul_sub, Finset.sum_sub_distrib] at h ⊢
      rw [sub_eq_zero]
      exact h
    · ext i
      simp
  · rintro ⟨ψ, hψ, rfl⟩
    intro k hk
    have h0 : ∑ i, k i • ψ i = 0 := hψ k hk
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h0, add_zero]

/-- Exhibiting `r` independent integer locks bounds the frequency rank from above. -/
theorem frequencyRank_le_of_independent_locks {N r : ℕ} (ω : Fin (2 * N) → ℝ)
    (k : Fin r → lockLattice ω)
    (hind : LinearIndependent ℚ (fun j i => ((k j).val i : ℚ))) :
    frequencyRank ω ≤ 2 * N - r := by
  have hsub : Submodule.span ℚ (Set.range (fun j i => ((k j).val i : ℚ))) ≤ lockSpan ω := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨k j, rfl⟩
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hind, Fintype.card_fin] at hle
  have h := frequencyRank_add_lockRank ω
  rw [Fintype.card_fin] at h
  omega

/-- If the full rational span of the integer locks has rank `r`, the frequency rank is
`2N − r`. The flow preserves every lock reading and stays in the corresponding coset. -/
theorem frequencyRank_and_lockLevel {N : ℕ} (ω : Fin (2 * N) → ℝ)
    (θ : Fin (2 * N) → AddCircle (1 : ℝ)) {r : ℕ}
    (hr : Module.finrank ℚ (lockSpan ω) = r) :
    frequencyRank ω = 2 * N - r ∧
      lockLevel (lockLattice ω) θ = (fun φ => θ + φ) '' lockSubtorus (lockLattice ω) ∧
      ∀ t : ℝ, θ + flow ω t ∈ lockLevel (lockLattice ω) θ := by
  refine ⟨?_, lockLevel_eq_coset (lockLattice ω) θ, ?_⟩
  · have h := frequencyRank_add_lockRank ω
    rw [Fintype.card_fin, hr] at h
    omega
  · intro t k hk
    simpa [Pi.add_apply] using lock_phase_conserved ω θ k hk t

#print axioms native_measure
#print axioms native_measure_tendsto_zero
#print axioms native_measure_pi
#print axioms primeLog_target_occupancy
#print axioms blindFreq_independent
#print axioms lockedConformation_injective
#print axioms diagonal_lockSubtorus
#print axioms frequencyRank_diagonal
#print axioms lockRank_diagonal
#print axioms rational_rotation_orbit
#print axioms rotationLift_mod_one
#print axioms rotationLift_add_period
#print axioms rotationLift_strictMono
#print axioms frequencyRank_le_of_independent_locks
#print axioms frequencyRank_and_lockLevel

end

end Unification.CellBio.ConformationTorus
