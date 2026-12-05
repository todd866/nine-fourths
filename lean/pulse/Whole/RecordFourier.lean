import Whole.RecordGrid

/-! The finite Leray-projected vertex, its quadrature and single-mode curl. -/

namespace Whole
open scoped BigOperators ComplexConjugate
open Finset Filter Topology

/-- Three waves in the cutoff cube cannot alias a nonzero multiple of 3K+1. -/
theorem cube_quadrature (K : ℕ) (p q k : CubeMode K) :
    (∑ s : RectGrid (quadSide K), gridPhase (quadSide K) s (p.val + q.val - k.val)) =
      if p.val + q.val = k.val then ((3*K+1 : ℕ) : ℂ)^3 else 0 := by
  rw [gridPhase_orthogonality]
  have test : (∀ i, ((p.val+q.val-k.val) i : ZMod (quadSide K i)) = 0) ↔ p.val+q.val = k.val := by
    constructor
    · intro h
      funext i
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp p.property
      obtain ⟨c,d⟩ := Finset.mem_Icc.mp q.property
      obtain ⟨e,f⟩ := Finset.mem_Icc.mp k.property
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h i)
      have lo : -(3*(K:ℤ)+1) < p.val i + q.val i - k.val i := by linarith [a i,c i,f i]
      have hi : p.val i + q.val i - k.val i < 3*(K:ℤ)+1 := by linarith [b i,d i,e i]
      change ((3*K+1 : ℕ) : ℤ) ∣ p.val i + q.val i - k.val i at div
      push_cast at div
      have abslt : |p.val i + q.val i - k.val i| < 3*(K:ℤ)+1 := abs_lt.mpr ⟨lo,hi⟩
      have zero := Int.eq_zero_of_abs_lt_dvd div abslt
      exact sub_eq_zero.mp zero
    · rintro h i
      simp [h]
  simp only [test]
  simp [quadSide]

/-- Real sample values are sufficient for a *real* diagonal restriction. -/
noncomputable def fourierSample {K : ℕ} (u : FourierTable K) (s : RectGrid (quadSide K)) (b : Fin 3) : ℂ :=
  ∑ p, u p b * gridPhase (quadSide K) s p.val

/-- Six linear probes for the symmetric velocity flux. -/
def fluxProbes {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 6 → R :=
  ![v 0,v 1,v 2,v 0+v 1,v 0+v 2,v 1+v 2]

def unpackFlux {R : Type*} [CommRing R] (z : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![2*z 0, z 3-z 0-z 1, z 4-z 0-z 2;
     z 3-z 0-z 1, 2*z 1, z 5-z 1-z 2;
     z 4-z 0-z 2, z 5-z 1-z 2, 2*z 2]

theorem six_flux_products {R : Type*} [CommRing R] (u v : Fin 3 → R) (i j : Fin 3) :
    unpackFlux (fluxProbes u * fluxProbes v) i j = u i * v j + u j * v i := by
  fin_cases i <;> fin_cases j <;> simp [unpackFlux, fluxProbes] <;> ring

/-- Fourier symbol of the Leray projection onto k-perpendicular velocities. -/
noncomputable def lerayMode (k : Wave) (a : FourierVector) : FourierVector := fun j =>
  a j - (k j : ℂ) * (∑ i, (k i : ℂ)*a i) / ∑ i, (k i : ℂ)^2

/-- The truncated Fourier convolution of the two velocity components. -/
noncomputable def cubeFlux {K : ℕ} (u v : FourierTable K) (k : CubeMode K) (i j : Fin 3) : ℂ :=
  ∑ p, ∑ q, if p.val + q.val = k.val then u p i * v q j else 0

/-- Projected divergence of the symmetric flux, with independently variable inputs. -/
noncomputable def equalTimeVertex {K : ℕ} (u v : FourierTable K) : FourierTable K := fun k =>
  lerayMode k.val fun j => Complex.I * ∑ i, (k.val i : ℂ) * (cubeFlux u v k i j + cubeFlux u v k j i)

/-- Exact quadrature of one product against the negative output frequency. -/
theorem cube_flux_sample {K : ℕ} (u v : FourierTable K) (k : CubeMode K) (i j : Fin 3) :
    (∑ s, gridPhase (quadSide K) s (-k.val) * (fourierSample u s i * fourierSample v s j)) =
      ((3*K+1 : ℕ) : ℂ)^3 * cubeFlux u v k i j := by
  classical
  have term s (p q : CubeMode K) :
      gridPhase (quadSide K) s (-k.val) * ((u p i * gridPhase (quadSide K) s p.val) *
        (v q j * gridPhase (quadSide K) s q.val)) =
      (u p i * v q j) * gridPhase (quadSide K) s (p.val + q.val - k.val) := by
    rw [sub_eq_add_neg, gridPhase_add, gridPhase_add]
    ring
  simp only [fourierSample, Finset.sum_mul, Finset.mul_sum, term]
  rw [Finset.sum_comm]
  conv_rhs => rw [cubeFlux, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum, cube_quadrature]
  split_ifs <;> ring

/-- The dealiased real-product channels, including the two mixed sums containing each velocity. -/
noncomputable def recordEncoder (K : ℕ) :
    FourierTable K →ₗ[ℝ] ((RectGrid (quadSide K) × Fin 6) → ℝ) where
  toFun u z := fluxProbes (fun i => (fourierSample u z.1 i).re) z.2
  map_add' u v := by
    funext ⟨s,b⟩
    fin_cases b <;> simp [fluxProbes, fourierSample, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c u := by
    funext ⟨s,b⟩
    fin_cases b <;> simp [fluxProbes, fourierSample, Algebra.smul_def, mul_assoc, ← Finset.mul_sum,
      Complex.mul_re] <;> ring

/-- Fourier analysis, divergence, and pressure projection after the real scalar products. -/
noncomputable def recordDecoder (K : ℕ) :
    ((RectGrid (quadSide K) × Fin 6) → ℝ) →ₗ[ℝ] FourierTable K where
  toFun z k := lerayMode k.val fun j => Complex.I * ∑ i, (k.val i : ℂ) *
    ((∑ s, gridPhase (quadSide K) s (-k.val) * (unpackFlux (fun c => z (s,c)) i j : ℝ)) /
      ((3*K+1 : ℕ) : ℂ)^3)
  map_add' u v := by
    have unpack (i j s) : unpackFlux (fun c => (u+v) (s,c)) i j =
        unpackFlux (fun c => u (s,c)) i j + unpackFlux (fun c => v (s,c)) i j := by
      fin_cases i <;> fin_cases j <;> simp [unpackFlux] <;> ring
    funext k j
    change ∀ i j s, unpackFlux (fun b => u (s,b) + v (s,b)) i j = _ at unpack
    simp only [unpack, Complex.ofReal_add, mul_add, Finset.sum_add_distrib, add_div, lerayMode,
      Pi.add_apply]
    ring
  map_smul' c u := by
    have unpack (i j s) : unpackFlux (fun b => (c • u) (s,b)) i j =
        c * unpackFlux (fun b => u (s,b)) i j := by
      fin_cases i <;> fin_cases j <;> simp [unpackFlux] <;> ring
    funext k j
    change ∀ i j s, unpackFlux (fun b => c * u (s,b)) i j = _ at unpack
    simp only [lerayMode, RingHom.id_apply, Pi.smul_apply,
      Complex.real_smul]
    simp only [smul_eq_mul, unpack, Complex.ofReal_mul,
      mul_left_comm _ (c : ℂ), ← Finset.mul_sum, mul_div_assoc]
    ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
theorem vertex_diagonal_upper (K : ℕ) (u v : FourierTable K)
    (hu : ∀ s i, ((fourierSample u s i).re : ℂ) = fourierSample u s i)
    (hv : ∀ s i, ((fourierSample v s i).re : ℂ) = fourierSample v s i) :
    equalTimeVertex u v = recordDecoder K (recordEncoder K u * recordEncoder K v) := by
  have site s i j : ((unpackFlux (fun c => (recordEncoder K u * recordEncoder K v) (s,c)) i j : ℝ) : ℂ) =
      fourierSample u s i * fourierSample v s j + fourierSample u s j * fourierSample v s i := by
    have henc (w : FourierTable K) (c : Fin 6) :
        recordEncoder K w (s, c) = fluxProbes (fun b => (fourierSample w s b).re) c := rfl
    have hmul : (fun c => (recordEncoder K u * recordEncoder K v) (s, c)) =
        fluxProbes (fun b => (fourierSample u s b).re) *
          fluxProbes (fun b => (fourierSample v s b).re) := by
      funext c
      rw [Pi.mul_apply, henc u c, henc v c, ← Pi.mul_apply]
    rw [hmul, six_flux_products, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      hu s i, hv s j, hu s j, hv s i]
  funext k
  have hdec : recordDecoder K (recordEncoder K u * recordEncoder K v) k =
      lerayMode k.val fun j => Complex.I * ∑ i, (k.val i : ℂ) *
        ((∑ s, gridPhase (quadSide K) s (-k.val) *
            ((unpackFlux (fun c => (recordEncoder K u * recordEncoder K v) (s, c)) i j : ℝ) : ℂ)) /
          ((3 * K + 1 : ℕ) : ℂ) ^ 3) := rfl
  rw [equalTimeVertex, hdec]
  refine congrArg (lerayMode k.val) ?_
  funext j
  refine congrArg (fun t => Complex.I * t) ?_
  apply Finset.sum_congr rfl
  intro i _
  have nz : ((3 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (∑ s, gridPhase (quadSide K) s (-k.val) *
      ((unpackFlux (fun c => (recordEncoder K u * recordEncoder K v) (s, c)) i j : ℝ) : ℂ)) =
      ((3 * K + 1 : ℕ) : ℂ) ^ 3 * (cubeFlux u v k i j + cubeFlux u v k j i) by
    simp only [site, mul_add, Finset.sum_add_distrib, cube_flux_sample]]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 nz)]

theorem upper_channel_count (K : ℕ) :
    Fintype.card (RectGrid (quadSide K) × Fin 6) = 6*(3*K+1)^3 := by
  simp [RectGrid, quadSide, ZMod.card, mul_comm]

/-- Third curl component, before the factor i from differentiation. -/
def crossThird (k : Wave) (u : FourierVector) : ℂ := k 0 * u 1 - k 1 * u 0

theorem pressure_curl_cancel (k : Wave) (u : FourierVector) :
    crossThird k (lerayMode k u) = crossThird k u := by
  simp only [crossThird, lerayMode, div_eq_mul_inv]
  ring

noncomputable def curlSample {K : ℕ} (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n) :
    FourierTable K →ₗ[ℂ] ℂ where
  toFun u := ∑ k, gridPhase n s k.val * Complex.I * crossThird k.val (u k)
  map_add' u v := by simp [crossThird, mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  map_smul' c u := by
    simp only [crossThird, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sub,
      ← Finset.mul_sum, RingHom.id_apply]

/-- Symbol for the curl of the symmetrized advection on one interacting pair. -/
noncomputable def curlSymbol (k : Wave) (u v : FourierVector) : ℂ :=
  -(k 0 : ℂ)*(∑ i, (k i : ℂ)*(u i*v 1 + u 1*v i)) +
    (k 1 : ℂ)*(∑ i, (k i : ℂ)*(u i*v 0 + u 0*v i))

theorem cubeFlux_atom {K : ℕ} (p q k : CubeMode K) (u v : FourierVector) (i j : Fin 3) :
    cubeFlux (Pi.single p u) (Pi.single q v) k i j =
      if p.val+q.val = k.val then u i*v j else 0 := by
  classical
  unfold cubeFlux
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht]
  · simp
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht]
  · simp

theorem curl_atom {K : ℕ} (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n)
    (p q k : CubeMode K) (sumMode : p.val+q.val = k.val) (u v : FourierVector) :
    curlSample n s (equalTimeVertex (Pi.single p u) (Pi.single q v)) =
      gridPhase n s k.val * curlSymbol k.val u v := by
  classical
  change (∑ t : CubeMode K, _ * Complex.I * crossThird _ (lerayMode _ _)) = _
  simp_rw [pressure_curl_cancel]
  rw [Finset.sum_eq_single k]
  · simp only [cubeFlux_atom, sumMode, ite_true, crossThird, curlSymbol]
    linear_combination (gridPhase n s k.val * ((k.val 0 : ℂ) *
      (∑ i, (k.val i : ℂ)*(u i*v 1+u 1*v i)) - (k.val 1 : ℂ) *
      (∑ i, (k.val i : ℂ)*(u i*v 0+u 0*v i)))) * Complex.I_mul_I
  · intro t _ ht
    have ne : p.val + q.val ≠ t.val := fun eq => ht (Subtype.ext (eq.symm.trans sumMode))
    simp [crossThird, cubeFlux_atom, ne]
  · simp

theorem equalTime_add_left {K : ℕ} (u u' v : FourierTable K) :
    equalTimeVertex (u+u') v = equalTimeVertex u v + equalTimeVertex u' v := by
  have add (k : CubeMode K) i j : cubeFlux (u+u') v k i j = cubeFlux u v k i j + cubeFlux u' v k i j := by
    simp [cubeFlux, add_mul, ← Finset.sum_add_distrib, ← ite_add_zero]
  funext k j
  simp only [equalTimeVertex, lerayMode, add, Pi.add_apply]
  simp only [add_add_add_comm (cubeFlux u v _ _ _), mul_add, Finset.sum_add_distrib, add_div]
  ring

theorem equalTime_add_right {K : ℕ} (u v v' : FourierTable K) :
    equalTimeVertex u (v+v') = equalTimeVertex u v + equalTimeVertex u v' := by
  have add (k : CubeMode K) i j : cubeFlux u (v+v') k i j = cubeFlux u v k i j + cubeFlux u v' k i j := by
    simp [cubeFlux, mul_add, ← Finset.sum_add_distrib, ← ite_add_zero]
  funext k j
  simp only [equalTimeVertex, lerayMode, add, Pi.add_apply]
  simp only [add_add_add_comm (cubeFlux u v _ _ _), mul_add, Finset.sum_add_distrib, add_div]
  ring

theorem equalTime_sum_left {K : ℕ} {T : Type*} (s : Finset T) (u : T → FourierTable K) (v : FourierTable K) :
    equalTimeVertex (∑ p ∈ s, u p) v = ∑ p ∈ s, equalTimeVertex (u p) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have eq := equalTime_add_left (0 : FourierTable K) 0 v
    simpa using (add_eq_left.mp (by simpa only [zero_add] using eq.symm))
  | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, equalTime_add_left, ih]

theorem equalTime_sum_right {K : ℕ} {T : Type*} (s : Finset T) (u : FourierTable K) (v : T → FourierTable K) :
    equalTimeVertex u (∑ t ∈ s, v t) = ∑ t ∈ s, equalTimeVertex u (v t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have eq := equalTime_add_right u (0 : FourierTable K) 0
    simpa using (add_eq_left.mp (by simpa only [zero_add] using eq.symm))
  | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, equalTime_add_right, ih]

/-- A shift in the first frequency coordinate. -/
def shiftWave (k : Wave) (m : ℤ) : Wave := k + ![m,0,0]

/-- The second difference of the quadratic curl symbol picks out the product
of the first horizontal velocity and the second horizontal velocity. -/
theorem curl_symbol_second_difference (k : Wave) (m : ℕ) (hm : m ≠ 0) (u v : FourierVector)
    (u₂ : u 1 = 0) (v₁ : v 0 = 0) :
    curlSymbol k u v / (m : ℂ)^2 -
      (curlSymbol (shiftWave k m) u v + curlSymbol (shiftWave k (-m)) u v) / (2*(m : ℂ)^2) =
        u 0 * v 1 := by
  simp [curlSymbol, shiftWave, Fin.sum_univ_three, u₂, v₁]
  field_simp
  ring

theorem gridPhase_shift_period (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n) (k : Wave) :
    gridPhase n s (shiftWave k (n 0)) = gridPhase n s k ∧
    gridPhase n s (shiftWave k (-(n 0 : ℤ))) = gridPhase n s k := by
  simp [gridPhase, shiftWave, Fin.prod_univ_three]

end Whole
