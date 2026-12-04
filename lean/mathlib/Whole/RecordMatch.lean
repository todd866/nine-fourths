import Whole.RecordFourier
import Whole.RecordRank

/-! The retained-plane diagonal embedding and inversion of the matrix rank exponent. -/

namespace Whole
open scoped BigOperators ComplexConjugate
open Finset Filter Topology

abbrev oddSides (h : Fin 3 → ℕ) (i : Fin 3) := 2*h i+1
abbrev SideRoom (h : Fin 3 → ℕ) (K : ℕ) := ∀ i, 2*h i + (if i = 0 then oddSides h 0 else 0) ≤ K

def maskOffset (m : ℕ) : Fin 3 → ℤ := ![0,m,-(m : ℤ)]
noncomputable def maskWeight (m : ℕ) : Fin 3 → ℂ :=
  ![1/(m : ℂ)^2, -(1/(2*(m : ℂ)^2)), -(1/(2*(m : ℂ)^2))]

/-- Both inputs and every output frequency of the three mask terms lie in the cutoff. -/
theorem packet_bandwidth {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (p q : RectGrid (oddSides h)) (t : Fin 3) :
    let x := centeredWave p
    let y := shiftWave (centeredWave q) (maskOffset (oddSides h 0) t)
    x ∈ Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ)) ∧
    y ∈ Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ)) ∧
    x+y ∈ Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ)) := by
  have bound (a : RectGrid (oddSides h)) (i) : -(h i : ℤ) ≤ centeredWave a i ∧ centeredWave a i ≤ h i := by
    obtain ⟨hl,hr⟩ := (a i).valMinAbs_mem_Ioc
    change -((2*h i+1 : ℕ) : ℤ) < (a i).valMinAbs*2 at hl
    change (a i).valMinAbs*2 ≤ ((2*h i+1 : ℕ) : ℤ) at hr
    dsimp [centeredWave]
    omega
  intro x y
  have offset : -(oddSides h 0 : ℤ) ≤ maskOffset (oddSides h 0) t ∧
      maskOffset (oddSides h 0) t ≤ oddSides h 0 := by
    fin_cases t <;> simp [maskOffset] <;> omega
  simp only [Finset.mem_Icc, Pi.le_def]
  repeat' constructor
  all_goals
    intro i
    have r := room i
    have bp := bound p i
    have bq := bound q i
    fin_cases i <;> simp [x, y, shiftWave, oddSides, Matrix.vecHead, Matrix.vecTail] at * <;> omega

def baseMode {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) (p : RectGrid (oddSides h)) : CubeMode K :=
  ⟨centeredWave p, (packet_bandwidth h room p p 0).1⟩

def maskedMode {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) (p : RectGrid (oddSides h))
    (t : Fin 3) : CubeMode K :=
  ⟨shiftWave (centeredWave p) (maskOffset (oddSides h 0) t), (packet_bandwidth h room p p t).2.1⟩

/-- Fourier polarizations of (f,0,−∂₁∂₃⁻¹f) and (0,g,−∂₂∂₃⁻¹g). -/
noncomputable def horizontalU (k : Wave) (z : ℂ) : FourierVector :=
  ![z,0,-(k 0 : ℂ)/(k 2 : ℂ)*z]
noncomputable def horizontalV (k : Wave) (z : ℂ) : FourierVector :=
  ![0,z,-(k 1 : ℂ)/(k 2 : ℂ)*z]

noncomputable def retainedSpectrum (h : Fin 3 → ℕ) :=
  (interpolateGrid (oddSides h)).comp (fillPlane (oddSides h))

/-- Assemble the left spectrum from retained-site data. -/
noncomputable def velocityEncoder {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) :
    (RetainedSite (oddSides h) → ℝ) →ₗ[ℝ] FourierTable K :=
  let A : (RectGrid (oddSides h) → ℂ) →ₗ[ℂ] FourierTable K := ∑ p,
    (LinearMap.proj p).smulRight (Pi.single (baseMode h room p) (horizontalU (centeredWave p) 1))
  (A.restrictScalars ℝ).comp (retainedSpectrum h)

/-- Multiply the second spectrum by (1−cos(m₁x₁))/m₁² before inserting it. -/
noncomputable def maskedEncoder {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) :
    (RetainedSite (oddSides h) → ℝ) →ₗ[ℝ] FourierTable K :=
  let A : (RectGrid (oddSides h) → ℂ) →ₗ[ℂ] FourierTable K := ∑ q, ∑ t : Fin 3,
    (LinearMap.proj q).smulRight (Pi.single (maskedMode h room q t)
      (maskWeight (oddSides h 0) t • horizontalV (centeredWave q) 1))
  (A.restrictScalars ℝ).comp (retainedSpectrum h)

theorem velocityEncoder_apply {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) (a) :
    velocityEncoder h room a = ∑ p, Pi.single (baseMode h room p)
      (horizontalU (centeredWave p) (retainedSpectrum h a p)) := by
  simp only [velocityEncoder, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, ← Pi.single_smul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  funext i
  fin_cases i <;> simp [horizontalU]
  ring

theorem maskedEncoder_apply {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K) (b) :
    maskedEncoder h room b = ∑ q, ∑ t, Pi.single (maskedMode h room q t)
      (maskWeight (oddSides h 0) t • horizontalV (centeredWave q) (retainedSpectrum h b q)) := by
  simp only [maskedEncoder, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, ← Pi.single_smul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  funext i
  fin_cases i <;> simp [horizontalV] <;> ring

theorem curlSymbol_smul (k : Wave) (u v : FourierVector) (c : ℂ) :
    curlSymbol k u (c • v) = c * curlSymbol k u v := by
  simp [curlSymbol, Fin.sum_univ_three]
  ring

/-- Three shifted interactions on one input pair recover its horizontal product. -/
theorem masked_pair_readout {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (s p q : RectGrid (oddSides h)) (z w : ℂ) :
    (∑ t, curlSample (oddSides h) s (equalTimeVertex
      (Pi.single (baseMode h room p) (horizontalU (centeredWave p) z))
      (Pi.single (maskedMode h room q t) (maskWeight (oddSides h 0) t • horizontalV (centeredWave q) w)))) =
    (z * gridPhase (oddSides h) s (centeredWave p)) * (w * gridPhase (oddSides h) s (centeredWave q)) := by
  let k := centeredWave p + centeredWave q
  let u := horizontalU (centeredWave p) z
  let v := horizontalV (centeredWave q) w
  let m := oddSides h 0
  have atom (t) := curl_atom (oddSides h) s (baseMode h room p) (maskedMode h room q t)
    ⟨_,(packet_bandwidth h room p q t).2.2⟩ rfl u (maskWeight m t • v)
  have wave (t) : (baseMode h room p).val + (maskedMode h room q t).val =
      shiftWave k (maskOffset m t) := (add_assoc ..).symm
  change (∑ t, curlSample _ s (equalTimeVertex (Pi.single (baseMode h room p) u)
    (Pi.single (maskedMode h room q t) (maskWeight m t • v)))) = _
  have term (t : Fin 3) : curlSample (oddSides h) s (equalTimeVertex (Pi.single (baseMode h room p) u)
      (Pi.single (maskedMode h room q t) (maskWeight m t • v))) =
      gridPhase (oddSides h) s (shiftWave k (maskOffset m t)) *
        (maskWeight m t * curlSymbol (shiftWave k (maskOffset m t)) u v) := by
    rw [atom]
    change gridPhase _ s ((baseMode h room p).val + (maskedMode h room q t).val) *
      curlSymbol ((baseMode h room p).val + (maskedMode h room q t).val) u (maskWeight m t • v) = _
    rw [wave, curlSymbol_smul]
  simp only [term, Fin.sum_univ_three]
  have zero : shiftWave k 0 = k := by ext i; fin_cases i <;> simp [shiftWave]
  have pair := curl_symbol_second_difference k m (NeZero.ne _) u v rfl rfl
  have period := gridPhase_shift_period (oddSides h) s k
  let phase := gridPhase (oddSides h) s
  change phase (shiftWave k 0) * (1/(m:ℂ)^2 * curlSymbol (shiftWave k 0) u v) +
    phase (shiftWave k m) * (-(1/(2*(m:ℂ)^2)) * curlSymbol (shiftWave k m) u v) +
    phase (shiftWave k (-m)) * (-(1/(2*(m:ℂ)^2)) * curlSymbol (shiftWave k (-m)) u v) = _
  rw [zero, show phase (shiftWave k m) = phase k from period.1,
    show phase (shiftWave k (-m)) = phase k from period.2]
  change _ = (u 0 * _) * (v 1 * _)
  rw [← mul_mul_mul_comm, ← gridPhase_add, ← pair]
  change _ = _ * gridPhase (oddSides h) s k
  ring

/-- Explicit diagonal embedding; the output map reads the third curl at each retained site. -/
theorem vertex_diagonal_lower {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (a b : RetainedSite (oddSides h) → ℝ) (s : RetainedSite (oddSides h)) :
    (curlSample (oddSides h) s.val (equalTimeVertex (velocityEncoder h room a)
      (maskedEncoder h room b))).re = a s * b s := by
  rw [velocityEncoder_apply, maskedEncoder_apply, equalTime_sum_left, map_sum]
  simp only [equalTime_sum_right, map_sum]
  simp_rw [masked_pair_readout]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  change ((∑ p, interpolateGrid _ (fillPlane _ a) p * _) *
    (∑ q, interpolateGrid _ (fillPlane _ b) q * _) : ℂ).re = _
  rw [interpolateGrid_at_site, interpolateGrid_at_site]
  simp [fillPlane, s.property]

/-- The omitted-plane fill removes every mode with zero vertical frequency. -/
theorem retainedSpectrum_zero_vertical (h : Fin 3 → ℕ) (a : RetainedSite (oddSides h) → ℝ)
    (p : RectGrid (oddSides h)) (hp : p 2 = 0) : retainedSpectrum h a p = 0 := by
  classical
  let n := oddSides h
  let e := Equiv.piSplitAt (2 : Fin 3) (fun i => ZMod (n i))
  change (gridVolume n)⁻¹ * (∑ s, (fillPlane n a s : ℂ) * gridPhase n s (-centeredWave p)) = 0
  suffices zero : (∑ s, (fillPlane n a s : ℂ) * gridPhase n s (-centeredWave p)) = 0 by simp [zero]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  let s := e.symm (0,u)
  have upd (t : ZMod (n 2)) : e.symm (t,u) = Function.update s 2 t := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [e, Equiv.piSplitAt]
    · simp [e, s, Equiv.piSplitAt, hi]
  have phase (t : ZMod (n 2)) :
      gridPhase n (Function.update s 2 t) (-centeredWave p) = gridPhase n s (-centeredWave p) := by
    simp [gridPhase, Fin.prod_univ_three, centeredWave, hp, Function.update_of_ne,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  simp_rw [upd, phase, ← Finset.sum_mul, ← Complex.ofReal_sum, fillPlane_line_sum, Complex.ofReal_zero,
    zero_mul]

/-- A real field has conjugate Fourier samples at opposite frequencies. -/
theorem gridPhase_conjugate (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n) (k : Wave) :
    gridPhase n s (-k) = (starRingEnd ℂ) (gridPhase n s k) := by
  simp only [gridPhase, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, Circle.coe_inv]

theorem odd_centered_neg (h : Fin 3 → ℕ) (p : RectGrid (oddSides h)) :
    centeredWave (-p) = -centeredWave p := by
  funext i
  apply ZMod.valMinAbs_neg_of_ne_half
  dsimp [oddSides]
  omega

theorem retainedSpectrum_conjugate (h : Fin 3 → ℕ) (a : RetainedSite (oddSides h) → ℝ)
    (p : RectGrid (oddSides h)) : retainedSpectrum h a (-p) = (starRingEnd ℂ) (retainedSpectrum h a p) := by
  change (gridVolume _)⁻¹ * ∑ t, _ * gridPhase _ t (-centeredWave (-p)) = _
  change _ = (starRingEnd ℂ) ((gridVolume _)⁻¹ * ∑ t, (fillPlane _ a t : ℂ) * gridPhase _ t (-centeredWave p))
  simp only [odd_centered_neg, neg_neg, map_mul, map_inv₀, map_sum, gridVolume, map_prod,
    map_natCast, Complex.conj_ofReal, gridPhase_conjugate, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- Fourier divergence without its common factor i. -/
noncomputable def modeDivergence {K : ℕ} (k : CubeMode K) : FourierTable K →ₗ[ℂ] ℂ :=
  ∑ i, (k.val i : ℂ) • ((LinearMap.proj i : FourierVector →ₗ[ℂ] ℂ).comp
    (LinearMap.proj k : FourierTable K →ₗ[ℂ] FourierVector))

theorem encoded_velocities_solenoidal {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (a b : RetainedSite (oddSides h) → ℝ) (k : CubeMode K) :
    modeDivergence k (velocityEncoder h room a) = 0 ∧ modeDivergence k (maskedEncoder h room b) = 0 := by
  have atom (p : CubeMode K) (v : FourierVector) (hv : ∑ i, (p.val i : ℂ) * v i = 0) :
      modeDivergence k (Pi.single p v) = 0 := by
    by_cases eq : k = p
    · subst p; simpa [modeDivergence] using hv
    · simp [modeDivergence, Pi.single_eq_of_ne eq]
  have hz (q : RectGrid (oddSides h)) (c) (bad : (centeredWave q 2 : ℂ) = 0) :
      retainedSpectrum h c q = 0 := by
    have iq : centeredWave q 2 = 0 := by exact_mod_cast bad
    have cast := (q 2).coe_valMinAbs
    change ((centeredWave q 2 : ℤ) : ZMod _) = q 2 at cast
    exact retainedSpectrum_zero_vertical h c q (by simpa [iq] using cast.symm)
  rw [velocityEncoder_apply, maskedEncoder_apply, map_sum, map_sum]
  constructor
  · apply Finset.sum_eq_zero
    intro p _
    apply atom
    by_cases z : (centeredWave p 2 : ℂ) = 0
    · simp [baseMode, horizontalU, hz p a z, Fin.sum_univ_three]
    · simp [baseMode, horizontalU, Fin.sum_univ_three]; field_simp; ring
  · apply Finset.sum_eq_zero
    intro q _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro t _
    apply atom
    by_cases z : (centeredWave q 2 : ℂ) = 0
    · simp [horizontalV, hz q b z, Fin.sum_univ_three]
    · simp [maskedMode, shiftWave, horizontalV, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
      field_simp
      ring

/-- Fourier reality is conjugate symmetry across opposite frequencies. -/
def HermitianTable {K : ℕ} (u : FourierTable K) : Prop :=
  ∀ p q : CubeMode K, q.val = -p.val → ∀ j, u q j = (starRingEnd ℂ) (u p j)

theorem hermitian_packets {K : ℕ} {T : Type*} [Fintype T] (e : T ≃ T)
    (k : T → CubeMode K) (v : T → FourierVector)
    (freq : ∀ t, (k (e t)).val = -(k t).val)
    (amp : ∀ t j, v (e t) j = (starRingEnd ℂ) (v t j)) :
    HermitianTable (∑ t, Pi.single (k t) (v t)) := by
  classical
  intro p q opp j
  simp only [Finset.sum_apply, map_sum]
  rw [← e.sum_comp (fun t => (Pi.single (k t) (v t) : FourierTable K) q j)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases eq : p = k t
  · subst p
    have other : q = k (e t) := Subtype.ext (opp.trans (freq t).symm)
    simp [other, amp]
  · have other : q ≠ k (e t) := by
      intro x
      exact eq (Subtype.ext (neg_injective (opp.symm.trans ((congrArg Subtype.val x).trans (freq t)))))
    simp [Pi.single_eq_of_ne eq, Pi.single_eq_of_ne other]

theorem encoded_velocities_hermitian {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (a b : RetainedSite (oddSides h) → ℝ) :
    HermitianTable (velocityEncoder h room a) ∧ HermitianTable (maskedEncoder h room b) := by
  rw [velocityEncoder_apply, maskedEncoder_apply]
  constructor
  · apply hermitian_packets (Equiv.neg _)
    · intro p; exact odd_centered_neg h p
    · intro p j
      fin_cases j <;> simp [horizontalU, odd_centered_neg, retainedSpectrum_conjugate, div_neg, neg_div]
  · let flip := Equiv.swap (1 : Fin 3) 2
    let m := oddSides h 0
    have offset t : maskOffset m (flip t) = -maskOffset m t := by
      fin_cases t <;> simp [flip, maskOffset, Equiv.swap_apply_def]
    have weight t : maskWeight m (flip t) = (starRingEnd ℂ) (maskWeight m t) := by
      have two : (starRingEnd ℂ) 2 = 2 := map_natCast _ 2
      fin_cases t <;> simp [flip, maskWeight, Equiv.swap_apply_def, two]
    rw [← Fintype.sum_prod_type' (f := fun q t => (Pi.single (maskedMode h room q t)
      (maskWeight m t • horizontalV (centeredWave q) (retainedSpectrum h b q)) : FourierTable K))]
    apply hermitian_packets ((Equiv.neg _).prodCongr flip)
    · intro ⟨q,t⟩
      change shiftWave (centeredWave (-q)) (maskOffset m (flip t)) = -shiftWave _ _
      rw [odd_centered_neg, offset]
      funext j
      fin_cases j <;> simp [shiftWave, Matrix.vecHead, Matrix.vecTail, m, add_comm]
    · intro ⟨q,t⟩ j
      change (maskWeight m (flip t) • horizontalV (centeredWave (-q)) (retainedSpectrum h b (-q))) j = _
      rw [weight, odd_centered_neg, retainedSpectrum_conjugate]
      fin_cases j <;> simp [horizontalV, div_neg, neg_div]

def reverseMode (K : ℕ) : CubeMode K ≃ CubeMode K :=
  let neg (p : CubeMode K) : CubeMode K := ⟨-p.val, Finset.mem_Icc.mpr ⟨
    fun i => by simpa using neg_le_neg ((Finset.mem_Icc.mp p.property).2 i),
    fun i => by simpa using neg_le_neg ((Finset.mem_Icc.mp p.property).1 i)⟩⟩
  ⟨neg,neg,fun p => Subtype.ext (neg_neg p.val),fun p => Subtype.ext (neg_neg p.val)⟩

theorem hermitian_sample_real {K : ℕ} (u : FourierTable K) (hu : HermitianTable u)
    (s : RectGrid (quadSide K)) (j : Fin 3) : ((fourierSample u s j).re : ℂ) = fourierSample u s j := by
  apply Complex.conj_eq_iff_re.mp
  unfold fourierSample
  rw [map_sum]
  symm
  rw [← (reverseMode K).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  change u (reverseMode K p) j * gridPhase _ s (-p.val) = _
  rw [hu _ _ rfl, gridPhase_conjugate, map_mul]

/-- The finite real velocity space at the cutoff, in Fourier coordinates. -/
noncomputable def resolvedVelocities (K : ℕ) : Submodule ℝ (FourierTable K) where
  carrier := {u | HermitianTable u ∧ ∀ k, modeDivergence k u = 0}
  zero_mem' := ⟨by intro p q eq j; simp, by simp⟩
  add_mem' := by
    rintro u v ⟨hu,du⟩ ⟨hv,dv⟩
    exact ⟨fun p q eq j => by simp [hu p q eq, hv p q eq], fun k => by rw [map_add, du, dv, add_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu,du⟩
    exact ⟨fun p q eq j => by simp [Complex.real_smul, hu p q eq],
      fun k => by rw [LinearMap.map_smul_of_tower, du, smul_zero]⟩

theorem encoders_resolved {K : ℕ} (h : Fin 3 → ℕ) (room : SideRoom h K)
    (a b : RetainedSite (oddSides h) → ℝ) :
    velocityEncoder h room a ∈ resolvedVelocities K ∧ maskedEncoder h room b ∈ resolvedVelocities K :=
  ⟨⟨(encoded_velocities_hermitian h room a b).1,fun k => (encoded_velocities_solenoidal h room a b k).1⟩,
   ⟨(encoded_velocities_hermitian h room a b).2,fun k => (encoded_velocities_solenoidal h room a b k).2⟩⟩


/-- The modewise pressure projection has zero divergence, including at k=0. -/
theorem leray_solenoidal (k : Wave) (a : FourierVector) : ∑ i, (k i:ℂ)*lerayMode k a i = 0 := by
  let D : ℂ := ∑ i, (k i:ℂ)^2
  by_cases h : D = 0
  · have realzero : ∑ i, (k i:ℝ)^2 = 0 := by dsimp [D] at h; exact_mod_cast h
    have z (i : Fin 3) : k i = 0 := by
      have zz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (k i : ℝ))).mp realzero i (Finset.mem_univ i)
      exact_mod_cast (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp zz
    simp [z]
  · let d : ℂ := ∑ i, (k i:ℂ)*a i
    have term i : (k i:ℂ)*lerayMode k a i = (k i:ℂ)*a i - (k i:ℂ)^2*(d/D) := by
      dsimp [lerayMode,D,d]; ring
    simp only [term,Finset.sum_sub_distrib,← Finset.sum_mul]
    change d-D*(d/D) = 0
    field_simp; ring

theorem leray_conjugate (k : Wave) (a : FourierVector) (j : Fin 3) :
    lerayMode (-k) (fun i => conj (a i)) j = conj (lerayMode k a j) := by
  simp [lerayMode,Finset.sum_neg_distrib]

/-- Any real product channels decode to a real, divergence-free velocity. -/
theorem record_decoder_resolved {K : ℕ} (z : RectGrid (quadSide K) × Fin 6 → ℝ) :
    recordDecoder K z ∈ resolvedVelocities K := by
  constructor
  · intro p q reversed j
    let f (k : Wave) (j : Fin 3) := Complex.I * ∑ i, (k i : ℂ) *
      ((∑ s, gridPhase (quadSide K) s (-k) * (unpackFlux (fun c => z (s,c)) i j : ℝ)) /
        ((3*K+1 : ℕ) : ℂ)^3)
    have realFlux : f (-p.val) = fun i => conj (f p.val i) := by
      funext i
      simp [f,gridPhase_conjugate,Finset.sum_neg_distrib,map_ofNat]
    change lerayMode q.val (f q.val) j = conj (lerayMode p.val (f p.val) j)
    rw [reversed,realFlux,leray_conjugate]
  · intro k
    have hdec : recordDecoder K z k =
        lerayMode k.val (fun j => Complex.I * ∑ i, (k.val i : ℂ) *
          ((∑ s, gridPhase (quadSide K) s (-k.val) * (unpackFlux (fun c => z (s,c)) i j : ℝ)) /
            ((3*K+1 : ℕ) : ℂ)^3)) := rfl
    simp only [modeDivergence, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, hdec]
    exact leray_solenoidal k.val _

/-- The physical vertex maps the resolved velocity space into itself. -/
noncomputable def resolvedVertex (K : ℕ) (u v : resolvedVelocities K) : resolvedVelocities K :=
  ⟨equalTimeVertex u.val v.val,by
    rw [vertex_diagonal_upper K u.val v.val (hermitian_sample_real _ u.property.1)
      (hermitian_sample_real _ v.property.1)]
    exact record_decoder_resolved _⟩

/-- The exact two-sided sandwich on the real divergence-free subspace. -/
theorem record_finite_bounds (K : ℕ) :
    RecordRestriction (channelProduct (Fin (retainedCount K))) (resolvedVertex K) ∧
    RecordRestriction (resolvedVertex K) (channelProduct (Fin (6*(3*K+1)^3))) := by
  constructor
  · by_cases edge : K = 0
    · subst K
      refine ⟨0,0,0,fun a b => ?_⟩
      funext i
      exact Fin.elim0 i
    let h := recordWidths K
    have room : SideRoom h K := by
      intro i
      fin_cases i <;> simp [h,recordWidths,oddSides] <;> omega
    have count : Fintype.card (RetainedSite (oddSides h)) = retainedCount K := by
      rw [retained_site_count]
      simp [h,recordWidths,oddSides,retainedCount]
    apply record_restriction_trans (record_reindex (Fintype.equivFinOfCardEq count).symm)
    let output : FourierTable K →ₗ[ℝ] (RetainedSite (oddSides h) → ℝ) := LinearMap.pi fun s =>
      Complex.reLm.comp ((curlSample (oddSides h) s.val).restrictScalars ℝ)
    exact ⟨(velocityEncoder h room).codRestrict _ (fun a => (encoders_resolved h room a 0).1),
      (maskedEncoder h room).codRestrict _ (fun b => (encoders_resolved h room 0 b).2),
      output.comp (resolvedVelocities K).subtype,fun a b => funext (fun s => (vertex_diagonal_lower h room a b s).symm)⟩
  · apply record_restriction_trans _ (record_reindex (Fintype.equivFinOfCardEq (upper_channel_count K)))
    exact ⟨(recordEncoder K).comp (resolvedVelocities K).subtype,
      (recordEncoder K).comp (resolvedVelocities K).subtype,(recordDecoder K).codRestrict _ record_decoder_resolved,
      fun u v => Subtype.ext (vertex_diagonal_upper K u.val v.val (hermitian_sample_real _ u.property.1)
        (hermitian_sample_real _ v.property.1))⟩

theorem vertex_separated_lower {K d : ℕ}
    (h : RecordRestriction (resolvedVertex K) (channelProduct (Fin d))) : retainedCount K ≤ d :=
  diagonal_record_lower (record_restriction_trans (record_finite_bounds K).1 h)

noncomputable def maximalRecordSide (K : ℕ) : ℕ :=
  sSup {n | RecordRestriction (recordMatMul n) (resolvedVertex K)}

theorem maximalRecordSide_greatest (K : ℕ) :
    IsGreatest {n | RecordRestriction (recordMatMul n) (resolvedVertex K)} (maximalRecordSide K) := by
  apply Set.Nonempty.isGreatest_csSup
  · refine ⟨0,0,0,0,fun A B => ?_⟩
    ext i
    exact Fin.elim0 i
  · apply (Set.finite_Iic (6*(3*K+1)^3)).subset
    intro n fits
    exact (matrix_side_le_rank n).trans ((record_rank_le_iff n _).mpr
      (record_restriction_trans fits (record_finite_bounds K).2))

theorem record_rank_sandwich (K : ℕ) :
    recordMatrixRank (maximalRecordSide K) ≤ 6*(3*K+1)^3 ∧
      retainedCount K < recordMatrixRank (maximalRecordSide K+1) := by
  have max := maximalRecordSide_greatest K
  obtain ⟨low,hi⟩ := record_finite_bounds K
  refine ⟨(record_rank_le_iff _ _).mpr (record_restriction_trans max.1 hi),?_⟩
  by_contra! le
  have bad := max.2 (record_restriction_trans ((record_rank_le_iff _ _).mp le) low)
  omega

/-- K41 resolution and the defining real matrix-rank limit give the largest
embedded side exponent. No numerical value of ω is used in the proof. -/
theorem k41_maximal_record_side (c ω : ℝ) (hc : 0 < c) (hω : 0 < ω)
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 ω)) :
    Tendsto (fun R => Real.log (maximalRecordSide (k41Cutoff c R)) / Real.log R)
      atTop (𝓝 ((9/4 : ℝ)/ω)) := by
  let cut := k41Cutoff c
  have cutInf : Tendsto cut atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).const_mul_atTop hc)
  have qInf : Tendsto (fun R => retainedCount (cut R)) atTop atTop := by
    change Tendsto (retainedCount ∘ cut) atTop atTop
    refine Filter.Tendsto.comp (g := retainedCount) ?_ cutInf
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop 2] with K hk
    change K ≤ (2*((K-1)/4)+1)*(2*(K/2)+1)*(2*(K/2))
    calc
      K ≤ 2*(K/2)+1 := by omega
      _ ≤ (2*((K-1)/4)+1)*(2*(K/2)+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have sideInf : Tendsto (fun R => maximalRecordSide (cut R)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [qInf.eventually_ge_atTop (recordMatrixRank n)] with R fits
    exact (maximalRecordSide_greatest _).2
      (record_restriction_trans ((record_rank_le_iff _ _).mp fits) (record_finite_bounds _).1)
  obtain ⟨qexp,Mexp⟩ := k41_channel_exponents c hc
  apply record_side_exponent (fun n => (recordMatrixRank n : ℝ)) _ _ _ _ _ hω exponent qexp Mexp sideInf
  · filter_upwards [qInf.eventually_gt_atTop 0,sideInf.eventually_gt_atTop 0] with R hq hn
    exact ⟨by exact_mod_cast hq, by exact_mod_cast hn.trans_le (matrix_side_le_rank _)⟩
  · apply Filter.Eventually.of_forall
    intro R
    obtain ⟨hi,lo⟩ := record_rank_sandwich (cut R)
    exact ⟨by exact_mod_cast hi, by exact_mod_cast lo.le⟩

theorem record_side_nine_fourths (c : ℝ) (hc : 0 < c)
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 (9/4 : ℝ))) :
    Tendsto (fun R => Real.log (maximalRecordSide (k41Cutoff c R)) / Real.log R) atTop (𝓝 1) := by
  convert k41_maximal_record_side c (9/4) hc (by norm_num) exponent using 2
  norm_num

end Whole
