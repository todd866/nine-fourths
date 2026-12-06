import Unification.PhaseCascade

/-!
# Minimal Quadratic Order for Translation-Equivariant Inter-Shell Energy Transfer (F1)

This module formalizes the conditional minimality theorem (F1) on an arbitrary finite
Fourier truncation `T : Triads.Truncation`:

1. **Wavevector-block and shell preservation (`complex_linear_preserves_wavevector_block`,
   `real_linear_preserves_conjugate_pair_block`, `real_linear_preserves_shell`)**:
   Spatial translation `s ↦ Triads.translate T s` acts diagonally by Fourier characters
   `e^{i k · s}` on `Triads.ModeField T`. Any translation-equivariant `ℂ`-linear
   generator preserves each wavevector block `k : T.K` individually; any
   translation-equivariant `ℝ`-linear generator preserves each conjugate pair `{k, -k}`,
   and therefore preserves every spectral shell `|k|² = S`.
2. **Per-shell energy conservation (`quadraticEnergy_shell_orthogonal`,
   `linear_conserves_each_shell`)**:
   Every positive, translation-invariant quadratic energy `E(u) = B(u, u)` is orthogonal
   across distinct shells. If a translation-equivariant linear generator conserves `E`
   globally (`2 B(u, L u) = 0`), it conserves every shell's energy separately
   (`2 B(P_S u, P_S (L u)) = 0`).
3. **Minimal degree two (`poly_shell_transfer_requires_deg_ge_two`)**:
   Any translation-equivariant polynomial generator (decomposed into constant, linear,
   and homogeneous degree `≥ 2` terms) that conserves a positive translation-invariant
   quadratic energy globally and transfers energy between shells must have a nonzero
   term of degree `≥ 2`.
4. **Necessity of translation equivariance (`skew_rotation_transfers_energy_linearly`)**:
   Without translation equivariance, a linear skew rotation between two modes in
   distinct shells conserves the total quadratic kinetic energy globally while
   transferring energy between those shells linearly.

## Epistemic Scope
All statements in this module are pure finite-dimensional theorems about finite Fourier
cuts `T : Triads.Truncation` and polynomial vector fields on `Triads.ModeField T`.
Translation equivariance, global conservation of a positive translation-invariant
quadratic energy, and nonvanishing inter-shell transfer are explicit hypotheses.
-/

namespace Unification.QuadraticMinimal

open Finset
open scoped BigOperators

/-! ### Section 1: Projections, Translation Equivariance, and Quadratic Energies -/

/-- Orthogonal projection of a Fourier mode field onto the shell `|k|² = S`. -/
def shellProj (T : Triads.Truncation) (S : ℤ) (u : Triads.ModeField T) : Triads.ModeField T :=
  fun k => if Triads.waveNormSq k.1 = S then u k else 0

/-- Spatial translation equivariance of a vector field `F` on `Triads.ModeField T`. -/
def IsTranslationEquivariant (T : Triads.Truncation)
    (F : Triads.ModeField T → Triads.ModeField T) : Prop :=
  ∀ (s : Fin 3 → ℝ) (u : Triads.ModeField T),
    F (Triads.translate T s u) = Triads.translate T s (F u)

/-- A positive, translation-invariant quadratic energy `E(u) = B(u, u)` on a finite
Fourier cut `T`, specified by its symmetric real bilinear form `form`. -/
structure QuadraticEnergy (T : Triads.Truncation) where
  /-- Symmetric real bilinear form `B` defining `E(u) = B(u, u)`. -/
  form : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T →ₗ[ℝ] ℝ
  /-- Symmetry of `form`. -/
  symm : ∀ u v, form u v = form v u
  /-- Strict positivity on nonzero fields. -/
  pos : ∀ u, u ≠ 0 → 0 < form u u
  /-- Invariance under spatial translations `Triads.translate T s`. -/
  translate_inv : ∀ (s : Fin 3 → ℝ) (u v : Triads.ModeField T),
    form (Triads.translate T s u) (Triads.translate T s v) = form u v

/-- Quadratic energy value `E(u) = B(u, u)`. -/
def QuadraticEnergy.eval {T : Triads.Truncation} (E : QuadraticEnergy T)
    (u : Triads.ModeField T) : ℝ :=
  E.form u u

/-- Shell energy `E_S(u) = B(P_S u, P_S u)`. -/
def QuadraticEnergy.shellEnergy {T : Triads.Truncation} (E : QuadraticEnergy T)
    (S : ℤ) (u : Triads.ModeField T) : ℝ :=
  E.form (shellProj T S u) (shellProj T S u)

/-- Instantaneous global energy rate `d/dt E(u) = 2 B(u, F(u))` along a generator `F`. -/
def QuadraticEnergy.rate {T : Triads.Truncation} (E : QuadraticEnergy T)
    (F : Triads.ModeField T → Triads.ModeField T) (u : Triads.ModeField T) : ℝ :=
  2 * E.form u (F u)

/-- Instantaneous energy rate in shell `S`, `d/dt E_S(u) = 2 B(P_S u, P_S(F(u)))`,
along a generator `F`. -/
def QuadraticEnergy.shellRate {T : Triads.Truncation} (E : QuadraticEnergy T)
    (S : ℤ) (F : Triads.ModeField T → Triads.ModeField T) (u : Triads.ModeField T) : ℝ :=
  2 * E.form (shellProj T S u) (shellProj T S (F u))

/-- Standard kinetic energy `(1/2) ∑_k |û(k)|²` packaged as a `QuadraticEnergy T`. -/
noncomputable def standardKineticEnergy (T : Triads.Truncation) : QuadraticEnergy T where
  form :=
    { toFun := fun u =>
        { toFun := fun v =>
            (1 / 2 : ℝ) * ∑ k : T.K, (Triads.cDot (Triads.vecConj (u k)) (v k)).re
          map_add' := fun v₁ v₂ => by
            simp only [Pi.add_apply, Triads.cDot_add_right, Complex.add_re,
              Finset.sum_add_distrib, mul_add]
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
            have hsmul : ∀ k : T.K, (r • v k : Triads.Vec3C) = (r : ℂ) • v k := fun k => by
              ext j; simp [Complex.real_smul]
            have hterm : ∀ k : T.K,
                (Triads.cDot (Triads.vecConj (u k)) (r • v k)).re =
                  r * (Triads.cDot (Triads.vecConj (u k)) (v k)).re := fun k => by
              rw [hsmul k, Triads.cDot_smul_right]
              simp [Complex.mul_re]
            simp_rw [hterm, ← Finset.mul_sum]
            ring }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          Triads.vecConj_add, Triads.cDot_add_left, Complex.add_re, Finset.sum_add_distrib,
          mul_add]
      map_smul' := fun r u => by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Triads.vecConj_rsmul]
        have hsmul : ∀ k : T.K, (r • Triads.vecConj (u k) : Triads.Vec3C) =
            (r : ℂ) • Triads.vecConj (u k) := fun k => by
          ext j; simp [Complex.real_smul]
        have hterm : ∀ k : T.K,
            (Triads.cDot (r • Triads.vecConj (u k)) (v k)).re =
              r * (Triads.cDot (Triads.vecConj (u k)) (v k)).re := fun k => by
          rw [hsmul k, Triads.cDot_smul_left]
          simp [Complex.mul_re]
        simp_rw [hterm, ← Finset.mul_sum]
        ring }
  symm := fun u v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconj :
        starRingEnd ℂ (Triads.cDot (Triads.vecConj (u k)) (v k)) =
          Triads.cDot (Triads.vecConj (v k)) (u k) := by
      rw [Triads.conj_cDot, Triads.vecConj_vecConj, Triads.cDot_comm]
    rw [← Complex.conj_re, hconj]
  pos := fun u hu => by
    have heq :
        (1 / 2 : ℝ) * ∑ k : T.K, (Triads.cDot (Triads.vecConj (u k)) (u k)).re =
          PhaseCascade.fieldEnergy T u := by
      unfold PhaseCascade.fieldEnergy
      congr 1
      refine Finset.sum_congr rfl fun k _ => PhaseCascade.cDot_vecConj_self_re (u k)
    change 0 < (1 / 2 : ℝ) * ∑ k : T.K, (Triads.cDot (Triads.vecConj (u k)) (u k)).re
    rw [heq]
    have hnn := PhaseCascade.fieldEnergy_nonneg T u
    have hne : PhaseCascade.fieldEnergy T u ≠ 0 :=
      mt (PhaseCascade.fieldEnergy_eq_zero_iff T u).mp hu
    exact lt_of_le_of_ne hnn hne.symm
  translate_inv := fun s u v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Triads.translate
    rw [Triads.vecConj_smul, Triads.cDot_smul_left, Triads.cDot_smul_right, ← mul_assoc]
    have h1 :
        starRingEnd ℂ (Triads.phaseFactor k.1 s) * Triads.phaseFactor k.1 s = 1 := by
      rw [mul_comm, Complex.mul_conj, Triads.phaseFactor, PhaseCascade.normSq_exp_I_mul_real]
      norm_num
    rw [h1, one_mul]

theorem standardKineticEnergy_eval_eq (T : Triads.Truncation) (u : Triads.ModeField T) :
    (standardKineticEnergy T).eval u = PhaseCascade.fieldEnergy T u := by
  unfold QuadraticEnergy.eval standardKineticEnergy PhaseCascade.fieldEnergy
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun k _ => PhaseCascade.cDot_vecConj_self_re (u k)

/-! ### Section 2: Fourier Character Separation and Wavevector-Block Preservation -/

/-- Decomposition of any mode field into single-wavevector atoms `Pi.single p (u p)`. -/
lemma modeField_eq_sum_single (T : Triads.Truncation) (u : Triads.ModeField T) :
    u = ∑ p : T.K, Pi.single p (u p) := by
  classical
  ext k j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro p _ hpk
    simp [Pi.single_eq_of_ne hpk.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Decomposition of a shell projection into single-wavevector atoms inside shell `S`. -/
lemma shellProj_eq_sum_single (T : Triads.Truncation) (S : ℤ) (u : Triads.ModeField T) :
    shellProj T S u =
      ∑ p ∈ Finset.univ.filter (fun k : T.K => Triads.waveNormSq k.1 = S),
        Pi.single p (u p) := by
  classical
  ext k j
  simp only [shellProj, Finset.sum_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single k]
  · split_ifs <;> simp
  · intro p _ hpk
    split_ifs <;> simp [Pi.single_eq_of_ne hpk.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Translation of a single-wavevector atom scales it by the Fourier character
`e^{i p · s}`. -/
lemma translate_single (T : Triads.Truncation) (s : Fin 3 → ℝ) (p : T.K) (v : Triads.Vec3C) :
    Triads.translate T s (Pi.single p v) = Triads.phaseFactor p.1 s • Pi.single p v := by
  classical
  ext k j
  by_cases h : k = p
  · subst h
    simp [Triads.translate]
  · simp [Triads.translate, Pi.single_eq_of_ne h]

/-- Sum of opposite translations on a single mode multiplies it by the real scalar
`2 * cos(p · s)`. -/
lemma translate_add_neg_single (T : Triads.Truncation) (s : Fin 3 → ℝ) (p : T.K)
    (v : Triads.Vec3C) :
    Triads.translate T s (Pi.single p v) + Triads.translate T (-s) (Pi.single p v) =
      (2 * Real.cos (Triads.kDotReal p.1 s)) • Pi.single p v := by
  have hcos :
      Triads.phaseFactor p.1 s + Triads.phaseFactor p.1 (-s) =
        ((2 * Real.cos (Triads.kDotReal p.1 s) : ℝ) : ℂ) := by
    have hdot : Triads.kDotReal p.1 (-s) = -Triads.kDotReal p.1 s := by
      simp [Triads.kDotReal, Finset.sum_neg_distrib]
    unfold Triads.phaseFactor
    rw [hdot]
    have h1 : Complex.I * (Triads.kDotReal p.1 s : ℂ) = (Triads.kDotReal p.1 s : ℂ) * Complex.I :=
      mul_comm _ _
    have h2 : Complex.I * ((-Triads.kDotReal p.1 s : ℝ) : ℂ) =
        (-(Triads.kDotReal p.1 s : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    ring
  rw [translate_single, translate_single, ← add_smul, hcos]
  ext k j
  simp [Complex.real_smul]

/-- Componentwise evaluation of `translate s u + translate (-s) u` at wavevector `q`. -/
lemma translate_add_neg_apply (T : Triads.Truncation) (s : Fin 3 → ℝ)
    (u : Triads.ModeField T) (q : T.K) :
    (Triads.translate T s u + Triads.translate T (-s) u) q =
      (2 * Real.cos (Triads.kDotReal q.1 s)) • u q := by
  have hcos :
      Triads.phaseFactor q.1 s + Triads.phaseFactor q.1 (-s) =
        ((2 * Real.cos (Triads.kDotReal q.1 s) : ℝ) : ℂ) := by
    have hdot : Triads.kDotReal q.1 (-s) = -Triads.kDotReal q.1 s := by
      simp [Triads.kDotReal, Finset.sum_neg_distrib]
    unfold Triads.phaseFactor
    rw [hdot]
    have h1 : Complex.I * (Triads.kDotReal q.1 s : ℂ) = (Triads.kDotReal q.1 s : ℂ) * Complex.I :=
      mul_comm _ _
    have h2 : Complex.I * ((-Triads.kDotReal q.1 s : ℝ) : ℂ) =
        (-(Triads.kDotReal q.1 s : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    ring
  ext j
  simp only [Pi.add_apply, Triads.translate, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← add_mul, hcos]

/-- Two nonzero integer wavevectors have a real direction `s₀` with nonzero inner
product with both. -/
lemma exists_shift_two_dots_ne_zero {a b : Triads.WaveVec} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s₀ : Fin 3 → ℝ, Triads.kDotReal a s₀ ≠ 0 ∧ Triads.kDotReal b s₀ ≠ 0 := by
  have hne_a : ∃ i : Fin 3, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  have hne_b : ∃ j : Fin 3, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (funext h)
  obtain ⟨i, hi⟩ := hne_a
  obtain ⟨j, hj⟩ := hne_b
  have hsingle : ∀ (w : Triads.WaveVec) (m : Fin 3),
      Triads.kDotReal w (Pi.single m (1 : ℝ)) = (w m : ℝ) := by
    intro w m
    unfold Triads.kDotReal
    rw [Finset.sum_eq_single m]
    · simp
    · intro x _ hxm; simp [Pi.single_eq_of_ne hxm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  by_cases hbi : b i ≠ 0
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · rw [hsingle]; exact Int.cast_ne_zero.mpr hi
    · rw [hsingle]; exact Int.cast_ne_zero.mpr hbi
  · push Not at hbi
    by_cases haj : a j ≠ 0
    · refine ⟨Pi.single j 1, ?_, ?_⟩
      · rw [hsingle]; exact Int.cast_ne_zero.mpr haj
      · rw [hsingle]; exact Int.cast_ne_zero.mpr hj
    · push Not at haj
      refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
      · rw [Triads.kDotReal_add_right, hsingle, hsingle, haj]
        simp [Int.cast_ne_zero.mpr hi]
      · rw [Triads.kDotReal_add_right, hsingle, hsingle, hbi]
        simp [Int.cast_ne_zero.mpr hj]

/-- Whenever `q ≠ p` and `q ≠ -p`, there exists a spatial shift `s ∈ ℝ³` separating
`cos (q · s)` from `cos (p · s)`. -/
theorem exists_shift_cos_ne {p q : Triads.WaveVec} (h1 : q ≠ p) (h2 : q ≠ -p) :
    ∃ s : Fin 3 → ℝ, Real.cos (Triads.kDotReal q s) ≠ Real.cos (Triads.kDotReal p s) := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr h1
  have hadd : q + p ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨s₀, hα, hβ⟩ := exists_shift_two_dots_ne_zero hsub hadd
  set α : ℝ := Triads.kDotReal (q - p) s₀
  set β : ℝ := Triads.kDotReal (q + p) s₀
  set t : ℝ := Real.pi / (2 * (|α| + |β| + 1))
  have hden_pos : 0 < 2 * (|α| + |β| + 1) := by positivity
  have ht_pos : 0 < t := div_pos Real.pi_pos hden_pos
  have hksmul : ∀ (w : Triads.WaveVec), Triads.kDotReal w (t • s₀) = t * Triads.kDotReal w s₀ := by
    intro w
    unfold Triads.kDotReal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨t • s₀, ?_⟩
  set x : ℝ := Triads.kDotReal q (t • s₀)
  set y : ℝ := Triads.kDotReal p (t • s₀)
  have hxy_sub : x - y = t * α := by
    change Triads.kDotReal q (t • s₀) - Triads.kDotReal p (t • s₀) = _
    rw [← Triads.kDotReal_sub, hksmul]
  have hxy_add : x + y = t * β := by
    change Triads.kDotReal q (t • s₀) + Triads.kDotReal p (t • s₀) = _
    rw [← Triads.kDotReal_add, hksmul]
  have hsin_nz : ∀ z : ℝ, z ≠ 0 → |z| < Real.pi → Real.sin z ≠ 0 := by
    intro z hz hlt
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hpos' : 0 < -z := neg_pos.mpr hneg
      have hlt' : -z < Real.pi := by rwa [abs_of_neg hneg] at hlt
      have hs : 0 < Real.sin (-z) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
      rw [Real.sin_neg] at hs
      linarith
    · have hlt' : z < Real.pi := by rwa [abs_of_pos hpos] at hlt
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt').ne'
  have hta_nz : (x - y) / 2 ≠ 0 := by
    rw [hxy_sub]
    exact div_ne_zero (mul_ne_zero ht_pos.ne' hα) two_ne_zero
  have htb_nz : (x + y) / 2 ≠ 0 := by
    rw [hxy_add]
    exact div_ne_zero (mul_ne_zero ht_pos.ne' hβ) two_ne_zero
  have hta_lt : |(x - y) / 2| < Real.pi := by
    rw [hxy_sub, abs_div, abs_mul, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : t * |α| < Real.pi := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith [Real.pi_pos, abs_nonneg β]
    linarith [Real.pi_pos]
  have htb_lt : |(x + y) / 2| < Real.pi := by
    rw [hxy_add, abs_div, abs_mul, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : t * |β| < Real.pi := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith [Real.pi_pos, abs_nonneg α]
    linarith [Real.pi_pos]
  intro heq
  have hzero : Real.cos x - Real.cos y = 0 := sub_eq_zero.mpr heq
  rw [Real.cos_sub_cos] at hzero
  have hprod : -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (hsin_nz _ htb_nz htb_lt)) (hsin_nz _ hta_nz hta_lt)
  exact hprod hzero

/-- **Wavevector-block preservation (`ℂ`-linear):** A translation-equivariant `ℂ`-linear
generator on `Triads.ModeField T` preserves each wavevector block individually:
for `q ≠ p`, a mode at `p` produces zero output at `q`. -/
theorem complex_linear_preserves_wavevector_block {T : Triads.Truncation}
    (L : Triads.ModeField T →ₗ[ℂ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L)
    (p q : T.K) (hpq : q ≠ p) (v : Triads.Vec3C) :
    L (Pi.single p v) q = 0 := by
  have hdiff : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Subtype.ext h))
  obtain ⟨s, hs⟩ := Triads.exists_shift_phaseFactor_eq_neg_one hdiff
  have hev := congrFun (heq s (Pi.single p v)) q
  rw [translate_single, map_smul] at hev
  change Triads.phaseFactor p.1 s • L (Pi.single p v) q =
    Triads.phaseFactor q.1 s • L (Pi.single p v) q at hev
  have hsub : Triads.phaseFactor q.1 s = -Triads.phaseFactor p.1 s := by
    have hmul : Triads.phaseFactor (q.1 - p.1) s * Triads.phaseFactor p.1 s =
        Triads.phaseFactor q.1 s := by
      rw [← Triads.phaseFactor_add, sub_add_cancel]
    rw [hs] at hmul
    linear_combination -hmul
  rw [hsub] at hev
  ext j
  have hj := congrFun hev j
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at hj
  have h2 : (2 : ℂ) * Triads.phaseFactor p.1 s * L (Pi.single p v) q j = 0 := by
    linear_combination hj
  have hnz : (2 : ℂ) * Triads.phaseFactor p.1 s ≠ 0 :=
    mul_ne_zero (by norm_num) (Triads.phaseFactor_ne_zero p.1 s)
  exact (mul_eq_zero.mp h2).resolve_left hnz

/-- **Conjugate-pair block preservation (`ℝ`-linear):** Even a merely `ℝ`-linear
translation-equivariant generator on `Triads.ModeField T` couples wavevector `p`
only into the conjugate pair `{p, -p}` (which lies in the same shell `|p|²`). -/
theorem real_linear_preserves_conjugate_pair_block {T : Triads.Truncation}
    (L : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L)
    (p q : T.K) (h1 : q.1 ≠ p.1) (h2 : q.1 ≠ -p.1) (v : Triads.Vec3C) :
    L (Pi.single p v) q = 0 := by
  obtain ⟨s, hs⟩ := exists_shift_cos_ne h1 h2
  have hsum :
      L (Triads.translate T s (Pi.single p v) + Triads.translate T (-s) (Pi.single p v)) q =
        (Triads.translate T s (L (Pi.single p v)) +
          Triads.translate T (-s) (L (Pi.single p v))) q := by
    rw [map_add, heq s, heq (-s)]
  rw [translate_add_neg_single, map_smul, translate_add_neg_apply] at hsum
  ext j
  have hj := congrFun hsum j
  simp only [Pi.smul_apply, Complex.real_smul] at hj
  have hdiff_c :
      (((2 * Real.cos (Triads.kDotReal p.1 s) -
          2 * Real.cos (Triads.kDotReal q.1 s) : ℝ) : ℂ)) * L (Pi.single p v) q j = 0 := by
    rw [Complex.ofReal_sub]
    linear_combination hj
  have hdiff_nz :
      (((2 * Real.cos (Triads.kDotReal p.1 s) -
          2 * Real.cos (Triads.kDotReal q.1 s) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast show (2 * Real.cos (Triads.kDotReal p.1 s) -
      2 * Real.cos (Triads.kDotReal q.1 s) : ℝ) ≠ 0 by
      intro h0
      exact hs (by linarith)
  exact (mul_eq_zero.mp hdiff_c).resolve_left hdiff_nz

/-- **Shell preservation (`ℝ`-linear):** Every translation-equivariant `ℝ`-linear
generator commutes with every spectral shell projection `shellProj T S`. -/
theorem real_linear_preserves_shell {T : Triads.Truncation}
    (L : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L) (S : ℤ) (u : Triads.ModeField T) :
    shellProj T S (L u) = L (shellProj T S u) := by
  classical
  have hcross : ∀ (p q : T.K) (v : Triads.Vec3C),
      Triads.waveNormSq p.1 ≠ Triads.waveNormSq q.1 → L (Pi.single p v) q = 0 := by
    intro p q v hne
    apply real_linear_preserves_conjugate_pair_block L heq p q
    · intro h; exact hne (by rw [h])
    · intro h; exact hne (by rw [h, Triads.waveNormSq_neg])
  ext q j
  have hu : u = ∑ p : T.K, Pi.single p (u p) := modeField_eq_sum_single T u
  have hproj : shellProj T S u =
      ∑ p ∈ Finset.univ.filter (fun k : T.K => Triads.waveNormSq k.1 = S),
        Pi.single p (u p) := shellProj_eq_sum_single T S u
  conv_lhs => rw [hu]
  rw [hproj, map_sum, map_sum]
  by_cases hq : Triads.waveNormSq q.1 = S
  · simp only [shellProj, hq, ↓reduceIte, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Triads.waveNormSq p.1 = S
    · simp [hp]
    · have hne : Triads.waveNormSq p.1 ≠ Triads.waveNormSq q.1 := by
        rw [hq]; exact hp
      simp [hp, hcross p q (u p) hne]
  · simp only [shellProj, hq, ↓reduceIte, Pi.zero_apply, Finset.sum_apply, Finset.sum_filter]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : Triads.waveNormSq p.1 = S
    · have hne : Triads.waveNormSq p.1 ≠ Triads.waveNormSq q.1 := by
        rw [hp]; exact fun h => hq h.symm
      simp [hp, hcross p q (u p) hne]
    · simp [hp]

/-- **Shell preservation (`ℂ`-linear):** Specialization of `real_linear_preserves_shell`
to `ℂ`-linear translation-equivariant generators. -/
theorem complex_linear_preserves_shell {T : Triads.Truncation}
    (L : Triads.ModeField T →ₗ[ℂ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L) (S : ℤ) (u : Triads.ModeField T) :
    shellProj T S (L u) = L (shellProj T S u) :=
  real_linear_preserves_shell (L.restrictScalars ℝ) heq S u

/-! ### Section 3: Shell Orthogonality and Per-Shell Energy Conservation -/

/-- A translation-invariant quadratic energy has zero cross-pairing between any two
modes `p, q` with `q ≠ ±p`. -/
theorem quadraticEnergy_orthogonal_of_ne_pm {T : Triads.Truncation}
    (E : QuadraticEnergy T) (p q : T.K) (h1 : q.1 ≠ p.1) (h2 : q.1 ≠ -p.1)
    (v w : Triads.Vec3C) :
    E.form (Pi.single p v) (Pi.single q w) = 0 := by
  obtain ⟨s, hs⟩ := exists_shift_cos_ne h1 h2
  have hpair_pos :
      E.form (Triads.translate T s (Pi.single p v)) (Pi.single q w) =
        E.form (Pi.single p v) (Triads.translate T (-s) (Pi.single q w)) := by
    have h := E.translate_inv (-s) (Triads.translate T s (Pi.single p v)) (Pi.single q w)
    rw [← Triads.translate_add, neg_add_cancel, Triads.translate_zero] at h
    exact h.symm
  have hpair_neg :
      E.form (Triads.translate T (-s) (Pi.single p v)) (Pi.single q w) =
        E.form (Pi.single p v) (Triads.translate T s (Pi.single q w)) := by
    have h := E.translate_inv s (Triads.translate T (-s) (Pi.single p v)) (Pi.single q w)
    rw [← Triads.translate_add, add_neg_cancel, Triads.translate_zero] at h
    exact h.symm
  have hsum :
      E.form (Triads.translate T s (Pi.single p v) + Triads.translate T (-s) (Pi.single p v))
          (Pi.single q w) =
        E.form (Pi.single p v)
          (Triads.translate T s (Pi.single q w) + Triads.translate T (-s) (Pi.single q w)) := by
    rw [map_add, LinearMap.add_apply, map_add, hpair_pos, hpair_neg, add_comm]
  rw [translate_add_neg_single, translate_add_neg_single, map_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul] at hsum
  have hdiff :
      (2 * Real.cos (Triads.kDotReal p.1 s) - 2 * Real.cos (Triads.kDotReal q.1 s)) *
        E.form (Pi.single p v) (Pi.single q w) = 0 := by
    linarith
  have hnz : 2 * Real.cos (Triads.kDotReal p.1 s) - 2 * Real.cos (Triads.kDotReal q.1 s) ≠ 0 := by
    intro h0
    exact hs (by linarith)
  exact (mul_eq_zero.mp hdiff).resolve_left hnz

/-- Every translation-invariant quadratic energy is orthogonal across distinct spectral
shells `S₁ ≠ S₂`. -/
theorem quadraticEnergy_shell_orthogonal {T : Triads.Truncation}
    (E : QuadraticEnergy T) {S₁ S₂ : ℤ} (hS : S₁ ≠ S₂) (u v : Triads.ModeField T) :
    E.form (shellProj T S₁ u) (shellProj T S₂ v) = 0 := by
  rw [shellProj_eq_sum_single T S₁ u, shellProj_eq_sum_single T S₂ v]
  rw [map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpS : Triads.waveNormSq p.1 = S₁ := (Finset.mem_filter.mp hp).2
  have hqS : Triads.waveNormSq q.1 = S₂ := (Finset.mem_filter.mp hq).2
  apply quadraticEnergy_orthogonal_of_ne_pm E p q
  · intro h; exact hS (by rw [← hpS, ← hqS, h])
  · intro h; exact hS (by rw [← hpS, ← hqS, h, Triads.waveNormSq_neg])

/-- Because `E` is shell-orthogonal, pairing `shellProj T S u` with `shellProj T S v`
equals pairing `shellProj T S u` with `v`. -/
theorem quadraticEnergy_form_shellProj_right {T : Triads.Truncation}
    (E : QuadraticEnergy T) (S : ℤ) (u v : Triads.ModeField T) :
    E.form (shellProj T S u) (shellProj T S v) = E.form (shellProj T S u) v := by
  classical
  have hsplit : v = shellProj T S v + (v - shellProj T S v) := (add_sub_cancel _ _).symm
  conv_rhs => rw [hsplit]
  rw [map_add]
  have hcomp : E.form (shellProj T S u) (v - shellProj T S v) = 0 := by
    have hdecomp : v - shellProj T S v =
        ∑ q ∈ Finset.univ.filter (fun k : T.K => Triads.waveNormSq k.1 ≠ S),
          Pi.single q (v q) := by
      ext k j
      simp only [Pi.sub_apply, shellProj, Finset.sum_apply, Finset.sum_filter]
      rw [Finset.sum_eq_single k]
      · split_ifs <;> simp_all
      · intro q _ hqk; split_ifs <;> simp [Pi.single_eq_of_ne hqk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [shellProj_eq_sum_single T S u, hdecomp, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpS : Triads.waveNormSq p.1 = S := (Finset.mem_filter.mp hp).2
    have hqS : Triads.waveNormSq q.1 ≠ S := (Finset.mem_filter.mp hq).2
    apply quadraticEnergy_orthogonal_of_ne_pm E p q
    · intro h; exact hqS (by rw [h, hpS])
    · intro h; exact hqS (by rw [h, Triads.waveNormSq_neg, hpS])
  rw [hcomp, add_zero]

/-- **Per-shell energy conservation (linear generators):** If a translation-equivariant
`ℝ`-linear generator `L` conserves a translation-invariant quadratic energy `E` globally,
it conserves each spectral shell's energy separately. -/
theorem linear_conserves_each_shell {T : Triads.Truncation}
    (E : QuadraticEnergy T) (L : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L)
    (hcons : ∀ u, E.rate L u = 0)
    (S : ℤ) (u : Triads.ModeField T) :
    E.shellRate S L u = 0 := by
  unfold QuadraticEnergy.shellRate
  rw [real_linear_preserves_shell L heq S u]
  exact hcons (shellProj T S u)

/-- **Per-shell energy conservation (`ℂ`-linear generators):** Specialization of
`linear_conserves_each_shell` to `ℂ`-linear translation-equivariant generators. -/
theorem complex_linear_conserves_each_shell {T : Triads.Truncation}
    (E : QuadraticEnergy T) (L : Triads.ModeField T →ₗ[ℂ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T L)
    (hcons : ∀ u, E.rate L u = 0)
    (S : ℤ) (u : Triads.ModeField T) :
    E.shellRate S L u = 0 :=
  linear_conserves_each_shell E (L.restrictScalars ℝ) heq hcons S u

/-! ### Section 4: Minimal Degree Two for Polynomial Generators -/

/-- A finite-degree polynomial generator on `Triads.ModeField T`, separated into its
constant (degree 0), linear (degree 1), and higher-order (degree `j + 2 ≥ 2`)
homogeneous components over `ℝ`. -/
structure PolyGenerator (T : Triads.Truncation) (maxHigher : ℕ) where
  /-- Constant (degree 0) component. -/
  const : Triads.ModeField T
  /-- Linear (degree 1) component. -/
  lin : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T
  /-- Higher-order components of homogeneous degree `j + 2` for `j : Fin maxHigher`. -/
  higher : Fin maxHigher → Triads.ModeField T → Triads.ModeField T
  /-- Homogeneity of each higher-order component. -/
  higher_homog : ∀ (j : Fin maxHigher) (r : ℝ) (u : Triads.ModeField T),
    higher j (r • u) = r ^ (j.1 + 2) • higher j u

/-- Evaluate a polynomial generator at a mode field `u`. -/
def PolyGenerator.eval {T : Triads.Truncation} {maxHigher : ℕ}
    (P : PolyGenerator T maxHigher) (u : Triads.ModeField T) : Triads.ModeField T :=
  P.const + P.lin u + ∑ j : Fin maxHigher, P.higher j u

/-- Any translation-equivariant affine generator `u ↦ c + L u` that globally conserves
a positive translation-invariant quadratic energy `E` has vanishing constant part
(`c = 0`) and conserves each shell's energy separately. -/
theorem affine_conserves_each_shell {T : Triads.Truncation}
    (E : QuadraticEnergy T) (c : Triads.ModeField T)
    (L : Triads.ModeField T →ₗ[ℝ] Triads.ModeField T)
    (heq : IsTranslationEquivariant T (fun u => c + L u))
    (hcons : ∀ u, E.rate (fun v => c + L v) u = 0) :
    c = 0 ∧ ∀ (S : ℤ) (u : Triads.ModeField T), E.shellRate S (fun v => c + L v) u = 0 := by
  have hc_inv : ∀ s : Fin 3 → ℝ, Triads.translate T s c = c := by
    intro s
    have h0 := heq s 0
    dsimp only at h0
    have htr0 : Triads.translate T s 0 = 0 := by
      ext k j; simp [Triads.translate]
    rw [htr0, map_zero, add_zero] at h0
    exact h0.symm
  have hL_eq : IsTranslationEquivariant T L := by
    intro s u
    have hu := heq s u
    have htr_add : Triads.translate T s (c + L u) =
        Triads.translate T s c + Triads.translate T s (L u) := by
      ext k j; simp [Triads.translate, mul_add]
    rw [htr_add, hc_inv s] at hu
    exact add_left_cancel hu
  have hsplit : ∀ u : Triads.ModeField T, E.form u c = 0 ∧ E.form u (L u) = 0 := by
    intro u
    have hp := hcons u
    have hm := hcons (-u)
    unfold QuadraticEnergy.rate at hp hm
    rw [map_add] at hp
    simp only [map_neg, map_add, LinearMap.neg_apply] at hm
    constructor <;> linarith
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hpos := E.pos c hc_ne
    have h0 := (hsplit c).1
    linarith
  have hL_cons : ∀ u, E.rate L u = 0 := by
    intro u
    unfold QuadraticEnergy.rate
    rw [(hsplit u).2, mul_zero]
  refine ⟨hc_zero, fun S u => ?_⟩
  subst hc_zero
  simpa only [zero_add] using linear_conserves_each_shell E L hL_eq hL_cons S u

/-- **Minimal Quadratic Order (F1):** On a finite Fourier cut `T`, any
translation-equivariant polynomial generator that globally conserves a positive,
translation-invariant quadratic energy `E` and transfers energy between shells
(`∃ S u, E.shellRate S P.eval u ≠ 0`) must have a nonzero term of degree `≥ 2`. -/
theorem poly_shell_transfer_requires_deg_ge_two {T : Triads.Truncation} {maxHigher : ℕ}
    (E : QuadraticEnergy T) (P : PolyGenerator T maxHigher)
    (heq : IsTranslationEquivariant T P.eval)
    (hcons : ∀ u, E.rate P.eval u = 0)
    (htransfer : ∃ (S : ℤ) (u : Triads.ModeField T), E.shellRate S P.eval u ≠ 0) :
    ∃ (j : Fin maxHigher) (u : Triads.ModeField T), P.higher j u ≠ 0 := by
  by_contra hno
  push Not at hno
  have heval : P.eval = fun u => P.const + P.lin u := by
    funext u
    unfold PolyGenerator.eval
    simp [hno]
  rw [heval] at heq hcons htransfer
  obtain ⟨S, u, hne⟩ := htransfer
  exact hne ((affine_conserves_each_shell E P.const P.lin heq hcons).2 S u)

/-! ### Section 5: Translation Equivariance Is Essential (Linear Skew Rotation) -/

/-- A `ℂ`-linear skew rotation coupling two wavevectors `k₁, k₂ : T.K`:
`(R u) k₁ = u k₂`, `(R u) k₂ = -u k₁`, and `0` elsewhere. -/
def skewRotation (T : Triads.Truncation) (k₁ k₂ : T.K) :
    Triads.ModeField T →ₗ[ℂ] Triads.ModeField T where
  toFun u k :=
    if k = k₁ then u k₂
    else if k = k₂ then -u k₁
    else 0
  map_add' u v := by
    ext k j
    simp only [Pi.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' α u := by
    ext k j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_neg]

/-- **Necessity of translation equivariance:** Whenever a Fourier cut `T` contains two
wavevectors `k₁, k₂` in distinct shells (`|k₁|² ≠ |k₂|²`), the linear skew rotation
`skewRotation T k₁ k₂` conserves the total quadratic kinetic energy globally while
transferring energy between the two shells linearly; hence it cannot be
translation-equivariant. -/
theorem skew_rotation_transfers_energy_linearly (T : Triads.Truncation)
    (k₁ k₂ : T.K) (hdiff : Triads.waveNormSq k₁.1 ≠ Triads.waveNormSq k₂.1) :
    (∀ u, (standardKineticEnergy T).rate (skewRotation T k₁ k₂) u = 0) ∧
    (∃ u, (standardKineticEnergy T).shellRate (Triads.waveNormSq k₁.1)
      (skewRotation T k₁ k₂) u ≠ 0) ∧
    ¬ IsTranslationEquivariant T (skewRotation T k₁ k₂) := by
  classical
  have hk_ne : k₁ ≠ k₂ := fun h => hdiff (by rw [h])
  have hcons : ∀ u, (standardKineticEnergy T).rate (skewRotation T k₁ k₂) u = 0 := by
    intro u
    unfold QuadraticEnergy.rate standardKineticEnergy skewRotation
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsum :
        (∑ k : T.K,
            (Triads.cDot (Triads.vecConj (u k))
              (if k = k₁ then u k₂ else if k = k₂ then -u k₁ else 0)).re) =
          (Triads.cDot (Triads.vecConj (u k₁)) (u k₂)).re +
            (Triads.cDot (Triads.vecConj (u k₂)) (-u k₁)).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k₂⟩)]
      have hrest :
          (∑ k ∈ (Finset.univ.erase k₁).erase k₂,
              (Triads.cDot (Triads.vecConj (u k))
                (if k = k₁ then u k₂ else if k = k₂ then -u k₁ else 0)).re) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
        have hne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hne1, hne2, Triads.cDot_zero_right]
      rw [hrest, add_zero, if_pos rfl, if_neg hk_ne.symm, if_pos rfl]
    rw [hsum]
    have hsym :
        (Triads.cDot (Triads.vecConj (u k₂)) (-u k₁)).re =
          -(Triads.cDot (Triads.vecConj (u k₁)) (u k₂)).re := by
      have hneg : Triads.cDot (Triads.vecConj (u k₂)) (-u k₁) =
          -Triads.cDot (Triads.vecConj (u k₂)) (u k₁) := by
        simp [Triads.cDot, Finset.sum_neg_distrib]
      have hconj :
          starRingEnd ℂ (Triads.cDot (Triads.vecConj (u k₁)) (u k₂)) =
            Triads.cDot (Triads.vecConj (u k₂)) (u k₁) := by
        rw [Triads.conj_cDot, Triads.vecConj_vecConj, Triads.cDot_comm]
      rw [hneg, Complex.neg_re, ← hconj, Complex.conj_re]
    rw [hsym]
    ring
  have htransfer :
      ∃ u, (standardKineticEnergy T).shellRate (Triads.waveNormSq k₁.1)
        (skewRotation T k₁ k₂) u ≠ 0 := by
    let e0 : Triads.Vec3C := ![1, 0, 0]
    let u0 : Triads.ModeField T := Pi.single k₁ e0 + Pi.single k₂ e0
    refine ⟨u0, ?_⟩
    have hu1 : u0 k₁ = e0 := by simp [u0, Pi.single_eq_of_ne hk_ne]
    have hu2 : u0 k₂ = e0 := by simp [u0, Pi.single_eq_of_ne hk_ne.symm]
    have hproj_u : shellProj T (Triads.waveNormSq k₁.1) u0 = Pi.single k₁ e0 := by
      ext k j
      by_cases h1 : k = k₁
      · subst h1; simp [shellProj, hu1]
      · by_cases h2 : k = k₂
        · subst h2; simp [shellProj, hdiff.symm, Pi.single_eq_of_ne h1]
        · simp [shellProj, u0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    have hproj_Ru :
        shellProj T (Triads.waveNormSq k₁.1) (skewRotation T k₁ k₂ u0) = Pi.single k₁ e0 := by
      ext k j
      by_cases h1 : k = k₁
      · subst h1; simp [shellProj, skewRotation, hu2]
      · by_cases h2 : k = k₂
        · subst h2; simp [shellProj, hdiff.symm, Pi.single_eq_of_ne h1]
        · simp [shellProj, skewRotation, h1, h2]
    unfold QuadraticEnergy.shellRate
    rw [hproj_u, hproj_Ru]
    have hform :
        (standardKineticEnergy T).form (Pi.single k₁ e0) (Pi.single k₁ e0) =
          (1 / 2 : ℝ) := by
      unfold standardKineticEnergy
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single k₁]
      · simp [e0, Triads.cDot, Triads.vecConj, Fin.sum_univ_three]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk, Triads.cDot_zero_right]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    rw [hform]
    norm_num
  have hnot_eq : ¬ IsTranslationEquivariant T (skewRotation T k₁ k₂) := by
    intro heq
    obtain ⟨u, hu⟩ := htransfer
    exact hu (complex_linear_conserves_each_shell (standardKineticEnergy T)
      (skewRotation T k₁ k₂) heq hcons (Triads.waveNormSq k₁.1) u)
  exact ⟨hcons, htransfer, hnot_eq⟩

end Unification.QuadraticMinimal

#print axioms Unification.QuadraticMinimal.standardKineticEnergy_eval_eq
#print axioms Unification.QuadraticMinimal.exists_shift_cos_ne
#print axioms Unification.QuadraticMinimal.complex_linear_preserves_wavevector_block
#print axioms Unification.QuadraticMinimal.real_linear_preserves_conjugate_pair_block
#print axioms Unification.QuadraticMinimal.real_linear_preserves_shell
#print axioms Unification.QuadraticMinimal.complex_linear_preserves_shell
#print axioms Unification.QuadraticMinimal.quadraticEnergy_orthogonal_of_ne_pm
#print axioms Unification.QuadraticMinimal.quadraticEnergy_shell_orthogonal
#print axioms Unification.QuadraticMinimal.quadraticEnergy_form_shellProj_right
#print axioms Unification.QuadraticMinimal.linear_conserves_each_shell
#print axioms Unification.QuadraticMinimal.complex_linear_conserves_each_shell
#print axioms Unification.QuadraticMinimal.affine_conserves_each_shell
#print axioms Unification.QuadraticMinimal.poly_shell_transfer_requires_deg_ge_two
#print axioms Unification.QuadraticMinimal.skew_rotation_transfers_energy_linearly
