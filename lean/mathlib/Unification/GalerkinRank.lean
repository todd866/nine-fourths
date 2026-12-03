import Unification.Triads
import Whole.ZeitlinHardness
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rank and the output cut of Fourier Galerkin advection

On the centred cube in three dimensions, the Galerkin law has no exponent excess over
its largest cut. At every cutoff its separated rank is bounded by a fixed multiple of
even the output cut. Here the law is the ordered bilinear advection `navierQuad` over
`ℂ`, with the zero mode retained. The finite-size statement is a constant-factor
bound; a strict finite-size rank gap is a separate question (cf. `TriadRank.lean`).
The same bounds apply to border rank and asymptotic rank by the usual comparison
with exact rank above and flattening rank below, using closedness of the rank
conditions on flattenings and multiplicativity of flattening rank under tensor powers.

The matrix-multiplication restrictions in `Whole.ZeitlinSide` and
`Whole.ZeitlinHardness` come from structure-preserving truncations with a matrix
commutator bracket. The library proves a strict finite-size border-rank gap for the
embedded matrix product (`InfiniteWhole.matMulLaw_borderRank_ge`). To obtain a strict
exponent excess for the Zeitlin family by this reduction would require a strict
matrix-multiplication exponent lower bound above 2. These results make no physical
selection between truncations.
-/

namespace Unification.Triads

open scoped BigOperators
open Finset

/-- The centred Fourier cutoff with coordinate bounds `-L ≤ kᵢ ≤ L`. -/
def cubeTruncation (L : ℕ) : Truncation where
  K := Fintype.piFinset fun _ : Fin 3 => Icc (-(L : ℤ)) (L : ℤ)
  neg_mem := by
    intro k hk
    simp only [Fintype.mem_piFinset, mem_Icc] at hk ⊢
    intro j
    simpa using And.intro (neg_le_neg (hk j).2) (neg_le_neg (hk j).1)

private theorem cube_bounds {L : ℕ} (k : (cubeTruncation L).K) (j : Fin 3) :
    -(L : ℤ) ≤ k.1 j ∧ k.1 j ≤ (L : ℤ) := by
  simpa only [cubeTruncation, Fintype.mem_piFinset, mem_Icc] using
    (Fintype.mem_piFinset.mp k.2 j)

theorem cubeTruncation_card (L : ℕ) : (cubeTruncation L).K.card = (2 * L + 1) ^ 3 := by
  have h : (2 * (L : ℤ) + 1).toNat = 2 * L + 1 := by omega
  simp [cubeTruncation, Fintype.card_piFinset, Int.card_Icc,
    show (L : ℤ) + 1 - -(L : ℤ) = 2 * (L : ℤ) + 1 by ring, h]

/-- With padding `m > 3L`, modular equality of retained triads is exact equality. -/
theorem galerkin_dealias {L m : ℕ} (hm : 3 * L < m)
    (p q r : (cubeTruncation L).K) :
    (∀ j, (m : ℤ) ∣ p.1 j + q.1 j - r.1 j) ↔ p.1 + q.1 = r.1 := by
  constructor
  · intro h
    funext j
    have hp := cube_bounds p j
    have hq := cube_bounds q j
    have hr := cube_bounds r j
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h j) (by simp; omega)
    change p.1 j + q.1 j = r.1 j
    omega
  · intro h j
    have hj : p.1 j + q.1 j = r.1 j := congrFun h j
    rw [hj, sub_self]
    exact dvd_zero _

private abbrev Grid (m : ℕ) := Fin 3 → Fin m

private noncomputable def character {m : ℕ} (ζ : ℂ) (x : Grid m) (k : WaveVec) : ℂ :=
  ∏ j, (ζ ^ k j) ^ (x j).val

private theorem character_add {m : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (x : Grid m) (p q : WaveVec) :
    character ζ x (p + q) = character ζ x p * character ζ x q := by
  simp [character, zpow_add₀ hζ, mul_pow, Finset.prod_mul_distrib]

private theorem sum_character_axis {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (d : ℤ) :
    (∑ t : Fin m, (ζ ^ d) ^ t.val) = if (m : ℤ) ∣ d then (m : ℂ) else 0 := by
  by_cases hd : (m : ℤ) ∣ d
  · simp [hd, (hζ.zpow_eq_one_iff_dvd d).mpr hd]
  · have hne : ζ ^ d ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd d).mp h)
    have hp : (ζ ^ d) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [ite_eq_right hd, Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hp, sub_self])).resolve_right (sub_ne_zero.mpr hne)

private theorem sum_character {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (k : WaveVec) :
    (∑ x : Grid m, character ζ x k) =
      if ∀ j, (m : ℤ) ∣ k j then (m : ℂ) ^ 3 else 0 := by
  classical
  unfold character
  rw [← Fintype.prod_sum (fun (j : Fin 3) (t : Fin m) => (ζ ^ k j) ^ t.val)]
  simp_rw [sum_character_axis hζ]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (mem_univ j) (ite_eq_right hj)

private noncomputable def readout {m : ℕ} (ζ : ℂ) (x : Grid m) (r : WaveVec) : ℂ :=
  ((m : ℂ) ^ 3)⁻¹ * character ζ x (-r)

private theorem padded_kernel {L m : ℕ} (hm : 3 * L < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hζ₀ : ζ ≠ 0) (p q r : (cubeTruncation L).K) :
    (∑ x : Grid m, character ζ x p.1 * character ζ x q.1 * readout ζ x r.1) =
      if p.1 + q.1 = r.1 then 1 else 0 := by
  have hm₀ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (x : Grid m) :
      character ζ x p.1 * character ζ x q.1 * readout ζ x r.1 =
        ((m : ℂ) ^ 3)⁻¹ * character ζ x (p.1 + q.1 + -r.1) := by
    simp only [readout, character_add hζ₀]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_character hζ]
  change ((m : ℂ) ^ 3)⁻¹ * (if ∀ j, (m : ℤ) ∣ p.1 j + q.1 j - r.1 j
    then (m : ℂ) ^ 3 else 0) = _
  by_cases h : p.1 + q.1 = r.1
  · simp [h, (galerkin_dealias hm p q r).mpr h, hm₀]
  · simp [h, mt (galerkin_dealias hm p q r).mp h]

private noncomputable def weightedEval (T : Truncation) (c : T.K → ℂ) (i : Fin 3) :
    ModeField T →ₗ[ℂ] ℂ :=
  ∑ k : T.K, c k • (LinearMap.proj i : Vec3C →ₗ[ℂ] ℂ).comp
    (LinearMap.proj k : ModeField T →ₗ[ℂ] Vec3C)

private theorem weightedEval_apply (T : Truncation) (c : T.K → ℂ) (i : Fin 3)
    (u : ModeField T) : weightedEval T c i u = ∑ k, c k * u k i := by
  simp [weightedEval, LinearMap.sum_apply]

private theorem advectRaw_grid {L m : ℕ} (hm : 3 * L < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hζ₀ : ζ ≠ 0)
    (u v : ModeField (cubeTruncation L)) (r : (cubeTruncation L).K) (i : Fin 3) :
    advectRaw (cubeTruncation L) u v r i =
      ∑ x : Grid m, ∑ j : Fin 3,
        (weightedEval _ (fun p => character ζ x p.1) j u *
          weightedEval _ (fun q => character ζ x q.1 * (Complex.I * (q.1 j : ℂ))) i v) *
            readout ζ x r.1 := by
  classical
  symm
  simp only [weightedEval_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 3, ∑ p : (cubeTruncation L).K, ∑ q : (cubeTruncation L).K,
          ∑ x : Grid m, (u p j * (Complex.I * (q.1 j : ℂ)) * v q i) *
            (character ζ x p.1 * character ζ x q.1 * readout ζ x r.1) := by
      symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm (s := (univ : Finset (Grid m)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm (s := (univ : Finset (Grid m)))]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = advectRaw (cubeTruncation L) u v r i := by
      simp_rw [← Finset.mul_sum, padded_kernel hm hζ hζ₀]
      rw [Finset.sum_comm]
      unfold advectRaw
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · simp [kDot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp

private theorem navierQuad_separated_grid {L m : ℕ} (hm : 3 * L < m) :
    Whole.Separated ℂ (navierQuad (cubeTruncation L)) (Grid m × Fin 3 × Fin 3) := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hζ₀ : ζ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun t => weightedEval _ (fun p => character ζ t.1 p.1) t.2.1,
    fun t => weightedEval _ (fun q => character ζ t.1 q.1 *
      (Complex.I * (q.1 t.2.1 : ℂ))) t.2.2,
    fun t r => leray r.1 (Pi.single t.2.2 (readout ζ t.1 r.1)), ?_⟩
  intro u v
  funext r
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, ← leray_smul, ← leray_sum]
  apply congrArg (leray r.1)
  funext i
  simpa [navierQuad, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, eq_comm] using advectRaw_grid hm hζ hζ₀ u v r i

/-- There are nine separated products per grid point at any padding size `m > 3L`. -/
theorem galerkin_rank_le {L m : ℕ} (hm : 3 * L < m) :
    Whole.Separated ℂ (navierQuad (cubeTruncation L)) (Fin (9 * m ^ 3)) := by
  classical
  have hcard : Fintype.card (Grid m × Fin 3 × Fin 3) = 9 * m ^ 3 := by
    simp [Fintype.card_prod]
    ring
  exact Whole.separated_reindex ℂ ((Fintype.equivFin _).trans (finCongr hcard))
    (navierQuad_separated_grid hm)

/-- The output flattening image, given by the span of the values on pure tensors. -/
noncomputable def galerkinOutputImage (T : Truncation) : Submodule ℂ (ModeField T) :=
  Submodule.span ℂ (Set.range fun uv : ModeField T × ModeField T => navierQuad T uv.1 uv.2)

private noncomputable def waveDot (k : WaveVec) : Vec3C →ₗ[ℂ] ℂ where
  toFun := kDot k
  map_add' := kDot_add_right k
  map_smul' := kDot_smul k

private theorem waveDot_finrank_ker (k : WaveVec) (hk : k ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (waveDot k)) = 2 := by
  let w : Vec3C := fun j => (k j : ℂ)
  have hw : kDot k w = (waveNormSq k : ℂ) := by simp [w, kDot, waveNormSq]
  have hs : Function.Surjective (waveDot k) := by
    intro z
    refine ⟨(z / (waveNormSq k : ℂ)) • w, ?_⟩
    change kDot k ((z / (waveNormSq k : ℂ)) • w) = z
    rw [kDot_smul, hw, div_mul_cancel₀ _ (waveNormSq_complex_ne_zero hk)]
  have h := LinearMap.finrank_range_add_finrank_ker (waveDot k)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at h
  omega

private theorem advectRaw_constant_single (T : Truncation)
    (z k : T.K) (hz : z.1 = 0) (a b : Vec3C) :
    advectRaw T (Pi.single z a) (Pi.single k b) =
      Pi.single k ((Complex.I * kDot k.1 a) • b) := by
  classical
  funext r
  unfold advectRaw
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, Pi.single_eq_same, hz, zero_add]
      by_cases hr : r = k
      · subst r
        simp
      · have hkr : k.1 ≠ r.1 := fun h => hr (Subtype.ext h.symm)
        simp [hkr, Pi.single_eq_of_ne hr]
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq]
      split <;> simp
    · simp
  · intro p _ hp
    simp [Pi.single_eq_of_ne hp, kDot_zero_right]
  · simp

private theorem single_mem_galerkinOutputImage (T : Truncation)
    (z k : T.K) (hz : z.1 = 0) (hk : k.1 ≠ 0) (b : LinearMap.ker (waveDot k.1)) :
    Pi.single k (b : Vec3C) ∈ galerkinOutputImage T := by
  let w : Vec3C := fun j => (k.1 j : ℂ)
  let a : Vec3C := (Complex.I * (waveNormSq k.1 : ℂ))⁻¹ • w
  have hw : kDot k.1 w = (waveNormSq k.1 : ℂ) := by simp [w, kDot, waveNormSq]
  have ha : Complex.I * kDot k.1 a = 1 := by
    rw [show a = (Complex.I * (waveNormSq k.1 : ℂ))⁻¹ • w from rfl, kDot_smul, hw]
    rw [mul_left_comm, inv_mul_cancel₀
      (mul_ne_zero Complex.I_ne_zero (waveNormSq_complex_ne_zero hk))]
  apply Submodule.subset_span
  refine ⟨(Pi.single z a, Pi.single k (b : Vec3C)), ?_⟩
  funext r
  change leray r.1 (advectRaw T (Pi.single z a) (Pi.single k (b : Vec3C)) r) =
    Pi.single (M := fun _ : T.K => Vec3C) k (b : Vec3C) r
  rw [advectRaw_constant_single T z k hz, ha, one_smul]
  by_cases hr : r = k
  · subst r
    have hb : kDot k.1 b.1 = 0 := b.2
    rw [Pi.single_eq_same]
    funext j
    simp [leray, hb]
  · simp [Pi.single_eq_of_ne hr, leray_zero]

private noncomputable def outputFibre (T : Truncation) (z k : T.K) : Submodule ℂ Vec3C :=
  if k = z then ⊥ else LinearMap.ker (waveDot k.1)

private theorem outputFibre_finrank (T : Truncation) (z : T.K) (hz : z.1 = 0) :
    Module.finrank ℂ (∀ k : T.K, outputFibre T z k) = 2 * (T.K.card - 1) := by
  classical
  rw [Module.finrank_pi_fintype]
  have hd (k : T.K) :
      Module.finrank ℂ (outputFibre T z k) = if k = z then 0 else 2 := by
    by_cases h : k = z
    · have he : outputFibre T z k = ⊥ := by simp [outputFibre, h]
      rw [he]
      simp [h]
    · have hk : k.1 ≠ 0 := fun h0 => h (Subtype.ext (h0.trans hz.symm))
      have he : outputFibre T z k = LinearMap.ker (waveDot k.1) := by simp [outputFibre, h]
      rw [he, waveDot_finrank_ker _ hk, ite_eq_right h]
  simp_rw [hd]
  rw [← Finset.sum_erase_add _ _ (mem_univ z)]
  have hne : ∀ k ∈ (univ : Finset T.K).erase z, k ≠ z := fun _ hk => (mem_erase.mp hk).1
  rw [Finset.sum_congr rfl (fun k hk => ite_eq_right (hne k hk))]
  simp [mul_comm]

/-- The output flattening contains the two-dimensional divergence-free fibre at
every nonzero retained mode. Each fibre is obtained by advection by a constant. -/
theorem galerkin_cut_ge (L : ℕ) :
    2 * ((cubeTruncation L).K.card - 1) ≤
      Module.finrank ℂ (galerkinOutputImage (cubeTruncation L)) := by
  classical
  let T := cubeTruncation L
  let z : T.K := ⟨0, by simp [T, cubeTruncation, Fintype.mem_piFinset]⟩
  let f : (∀ k : T.K, outputFibre T z k) →ₗ[ℂ] ModeField T :=
    LinearMap.pi fun k => (outputFibre T z k).subtype.comp (LinearMap.proj k)
  have hmem (x : ∀ k : T.K, outputFibre T z k) : f x ∈ galerkinOutputImage T := by
    rw [← Finset.univ_sum_single (f x)]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : k = z
    · subst k
      have hx : (x z : Vec3C) = 0 :=
        (Submodule.mem_bot ℂ).mp (by simpa [outputFibre] using (x z).2)
      change Pi.single (M := fun _ : T.K => Vec3C) z (x z : Vec3C) ∈ _
      simp [hx]
    · have h0 : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
      have hx : (x k : Vec3C) ∈ LinearMap.ker (waveDot k.1) := by
        simpa [outputFibre, hk] using (x k).2
      exact single_mem_galerkinOutputImage T z k rfl h0 ⟨_, hx⟩
  have hi : Function.Injective (f.codRestrict _ hmem) := by
    intro x y h
    funext k
    exact Subtype.ext (congrFun (congrArg Subtype.val h) k)
  simpa only [outputFibre_finrank T z rfl] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- Every separated decomposition has at least as many products as the output cut. -/
theorem galerkin_outputCut_le_of_separated {T : Truncation} {n : ℕ}
    (h : Whole.Separated ℂ (navierQuad T) (Fin n)) :
    Module.finrank ℂ (galerkinOutputImage T) ≤ n := by
  obtain ⟨u, v, w, hw⟩ := h
  have hspan : galerkinOutputImage T ≤ Submodule.span ℂ (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change navierQuad T a b ∈ Submodule.span ℂ (Set.range w)
    rw [hw]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono hspan).trans (by simpa [Set.finrank] using finrank_range_le_card (R := ℂ) w)

private theorem cube_padding_bound {L : ℕ} (hL : 0 < L) :
    9 * (3 * L + 1) ^ 3 ≤ 18 * (2 * ((cubeTruncation L).K.card - 1)) := by
  rw [cubeTruncation_card]
  have h : (3 * L + 1) ^ 3 + 4 ≤ 4 * (2 * L + 1) ^ 3 := by
    have h₁ : (1 : ℤ) ≤ L := by exact_mod_cast hL
    have hi : (3 * (L : ℤ) + 1) ^ 3 + 4 ≤ 4 * (2 * (L : ℤ) + 1) ^ 3 := by
      nlinarith only [h₁, sq_nonneg (L : ℤ), pow_nonneg (show (0 : ℤ) ≤ L by positivity) 3]
    exact_mod_cast hi
  omega

/-- At every cube cutoff the exact separated rank is at most 18 times the output cut,
and therefore at most 18 times the largest cut. The cutoff `L = 0` has zero advection. -/
theorem galerkin_no_excess (L : ℕ) :
    ∃ n ≤ 18 * Module.finrank ℂ (galerkinOutputImage (cubeTruncation L)),
      Whole.Separated ℂ (navierQuad (cubeTruncation L)) (Fin n) := by
  by_cases hL : 0 < L
  · exact ⟨9 * (3 * L + 1) ^ 3, (cube_padding_bound hL).trans
      (Nat.mul_le_mul_left _ (galerkin_cut_ge L)), galerkin_rank_le (by omega)⟩
  · have hL₀ : L = 0 := by omega
    subst L
    refine ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim, fun a b => ?_⟩
    have hzero (k : (cubeTruncation 0).K) : k.1 = 0 := by
      funext j
      have h := cube_bounds k j
      change k.1 j = 0
      omega
    funext r
    simp [navierQuad, advectRaw, hzero, kDot_zero_left, leray_zero]

open Filter Topology

/-- The exact rank has log-ratio exponent one against the output cut or any
intermediate cut size bounded above by exact rank, including the largest cut.
`rank L` is the least channel count in the existing `Whole.Separated` predicate. -/
theorem galerkin_log_rank_div_log_cut (rank cut : ℕ → ℕ)
    (hrank : ∀ L, IsLeast
      {n | Whole.Separated ℂ (navierQuad (cubeTruncation L)) (Fin n)} (rank L))
    (hcut : ∀ L, Module.finrank ℂ (galerkinOutputImage (cubeTruncation L)) ≤ cut L)
    (hcut' : ∀ L, cut L ≤ rank L) :
    Tendsto (fun L => Real.log (rank L : ℝ) / Real.log (cut L : ℝ)) atTop (𝓝 1) := by
  have hbound (L : ℕ) : rank L ≤ 18 * cut L := by
    obtain ⟨n, hn, hs⟩ := galerkin_no_excess L
    exact ((hrank L).2 hs).trans (hn.trans (Nat.mul_le_mul_left _ (hcut L)))
  have hsize (L : ℕ) : L ≤ cut L := by
    have h := (galerkin_cut_ge L).trans (hcut L)
    rw [cubeTruncation_card] at h
    have hp : 2 * L + 1 ≤ (2 * L + 1) ^ 3 := le_self_pow₀ (by omega) (by decide)
    omega
  have hlog : Tendsto (fun L => Real.log (cut L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp <|
      tendsto_atTop_mono (fun L => by exact_mod_cast hsize L) tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun L => 1 + Real.log 18 / Real.log (cut L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 18)).div_atTop hlog)
  have hpos : ∀ᶠ L in atTop, 0 < Real.log (cut L : ℝ) := hlog.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hpos] with L hL
    have hc := (Real.log_pos_iff (by positivity)).mp hL
    have hcr : (cut L : ℝ) ≤ rank L := by exact_mod_cast hcut' L
    exact (le_div_iff₀ hL).mpr (by simpa using Real.log_le_log (zero_lt_one.trans hc) hcr)
  · filter_upwards [hpos] with L hL
    have hc := (Real.log_pos_iff (by positivity)).mp hL
    have hcr : (0 : ℝ) < rank L := (zero_lt_one.trans hc).trans_le (by exact_mod_cast hcut' L)
    have hr : (rank L : ℝ) ≤ 18 * cut L := by exact_mod_cast hbound L
    have hh := Real.log_le_log hcr hr
    rw [Real.log_mul (by norm_num) (ne_of_gt (zero_lt_one.trans hc))] at hh
    apply (div_le_iff₀ hL).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne']
    linarith only [hh]

end Unification.Triads
