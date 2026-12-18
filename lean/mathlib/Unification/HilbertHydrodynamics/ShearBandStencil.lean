import Unification.HilbertHydrodynamics.ShearPickup

/-!
# The bilateral shear band in every finite Galerkin mask

The positive branch has wave (0, 1, 2j) for every integer j. Its conjugate
has second coordinate -1. In particular, j = -1 and j = 1 belong to the
same branch and are different from one another's conjugates. The finite
mask sets absent neighbors to zero. No summability assumption on the
coefficient function is needed for these finite identities.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector
open scoped ComplexConjugate

def R (j : ℤ) : Wave := ![0, 1, 2 * j]

def bandPlus (x : ℤ → ℝ) : Wave → ℝ := Function.extend R x (fun _ => 0)

def S (x : ℤ → ℝ) (k : Wave) : ℂ := ↑(bandPlus x k + bandPlus x (-k))

def W (b : ℝ) (x : ℤ → ℝ) (k : Wave) : Vec3C := ![S x k, shear b k, 0]

def bandField (T : Truncation) (b : ℝ) (x : ℤ → ℝ) : ModeField T :=
  fun k => W b x k.val

theorem band_injective : Function.Injective R := by
  intro j l e
  have h : 2 * j = 2 * l := congrFun e 2
  omega

theorem band_separated (j : ℤ) : -R j ∉ Set.range R := by
  rintro ⟨l, h⟩
  have e : (1 : ℤ) = -1 := congrFun h 1
  norm_num at e

theorem band_plus_off (x : ℤ → ℝ) {k : Wave} (h : k ∉ Set.range R) :
    bandPlus x k = 0 := Function.extend_apply' _ _ _ h

theorem band_signal (x : ℤ → ℝ) (j : ℤ) : S x (R j) = x j := by
  have h : bandPlus x (R j) = x j := band_injective.extend_apply _ _ _
  simp [S, h, band_plus_off x (band_separated j)]

theorem band_signal_neg (x : ℤ → ℝ) (k : Wave) : S x (-k) = S x k := by
  simp [S, add_comm]

theorem band_signal_off (x : ℤ → ℝ) {k : Wave} (hp : k ∉ Set.range R)
    (hn : -k ∉ Set.range R) : S x k = 0 := by
  simp [S, band_plus_off x hp, band_plus_off x hn]

theorem band_first_off (x : ℤ → ℝ) {k : Wave} (h : k 0 ≠ 0) : S x k = 0 := by
  apply band_signal_off
  · rintro ⟨j,rfl⟩
    exact h rfl
  · rintro ⟨j,hj⟩
    have he : (0 : ℤ) = -k 0 := congrFun hj 0
    omega

theorem band_velocity (b : ℝ) (x : ℤ → ℝ) (j : ℤ) : W b x (R j) = ![(x j : ℂ),0,0] := by
  have h : shear b (R j) = 0 := shear_off b (Or.inr (by simp [R]))
  simp [W, h, band_signal]

theorem band_real (T : Truncation) (b : ℝ) (x : ℤ → ℝ) : IsReal T (bandField T b x) := by
  intro p
  have h : shear b (-p.val) = conj (shear b p.val) := by
    simp only [shear, neg_eq_iff_eq_neg, neg_neg, map_sub, apply_ite (conj : ℂ → ℂ),
      map_mul, Complex.conj_I, Complex.conj_ofReal, map_zero]
    split_ifs <;> ring
  funext i
  fin_cases i <;> simp [bandField, W, vecConj, h, S, add_comm]

theorem band_solenoidal (T : Truncation) (b : ℝ) (x : ℤ → ℝ) : IsIncomp T (bandField T b x) := by
  intro p
  have hx : (p.val 0 : ℂ) * S x p.val = 0 := by
    by_cases h : p.val 0 = 0
    · simp [h]
    · simp [band_first_off x h]
  have hb : (p.val 1 : ℂ) * shear b p.val = 0 := by
    by_cases h : p.val 1 = 0
    · simp [h]
    · simp [shear_off b (Or.inr h)]
  simp [bandField, W, kDot, Fin.sum_univ_succ, hx, hb]

def bandMove (b : ℝ) (x : ℤ → ℝ) (q : Wave) : Vec3C :=
  ![(q 1 : ℂ) * b * S x q, 0, 0]

theorem band_interaction (b : ℝ) (x : ℤ → ℝ) (p q : Wave) :
    (Complex.I * kDot q (W b x p)) • W b x q =
    (if p = -carrier then bandMove b x q else 0) -
    (if p = carrier then bandMove b x q else 0) := by
  by_cases h : q 0 = 0
  · by_cases j : q 1 = 0
    · simp [kDot, Fin.sum_univ_succ, W, h, j, bandMove, show (0 : Vec3C) = ![0,0,0] by
        funext i; fin_cases i <;> rfl]
    funext i
    fin_cases i <;> simp [kDot, Fin.sum_univ_succ, W, h, bandMove, shear,
      show q ≠ carrier by rintro rfl; exact j rfl,
      show q ≠ -carrier by rintro rfl; exact j rfl] <;>
      split_ifs <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · have a := shear_off b (p := q) (Or.inl h)
    have hz : W b x q = 0 := by
      funext i; fin_cases i <;> simp [W, a, band_first_off x h]
    have hm : bandMove b x q = 0 := by
      funext i; fin_cases i <;> simp [bandMove, band_first_off x h]
    simp [hz, hm]

theorem band_raw (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : ℤ → ℝ) (k : T.K) :
    advectRaw T (bandField T b x) (bandField T b x) k =
      retained T (bandMove b x) (k.val + carrier) - retained T (bandMove b x) (k.val - carrier) := by
  unfold advectRaw bandField
  have dist (P : Prop) [Decidable P] (u v : Vec3C) :
      (if P then u - v else 0) = (if P then u else 0) - (if P then v else 0) := by
    split <;> simp
  simp_rw [band_interaction, dist, Finset.sum_sub_distrib]
  rw [sift T (T.neg_mem hc), sift T hc, sub_neg_eq_add]

/-- The Leray projection does not change the transfer, even away from the band. -/
theorem band_projected (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : ℤ → ℝ) (k : T.K) :
    navierQuad T (bandField T b x) (bandField T b x) k =
      retained T (bandMove b x) (k.val + carrier) -
      retained T (bandMove b x) (k.val - carrier) := by
  unfold navierQuad
  rw [band_raw T hc]
  by_cases h : k.val 0 = 0
  · have z (q : Wave) (i : Fin 3) (hi : i ≠ 0) : retained T (bandMove b x) q i = 0 := by
      unfold retained
      split
      · fin_cases i <;> simp_all [bandMove]
      · rfl
    funext i
    simp [leray, kDot, Fin.sum_univ_succ, h, z _ 1 (by decide), z _ 2 (by decide)]
  · have z (q : Wave) (hq : q 0 ≠ 0) : retained T (bandMove b x) q = 0 := by
      unfold retained
      split
      · funext i
        fin_cases i <;> simp [bandMove, band_first_off x hq]
      · rfl
    rw [z _ (by simp [carrier, h]), z _ (by simp [carrier, h])]
    funext i
    simp [leray, kDot]

theorem band_forward (j : ℤ) : R j + carrier = R (j+1) := by
  funext i
  fin_cases i <;> simp [R, carrier]
  ring

theorem band_backward (j : ℤ) : R j - carrier = R (j-1) := by
  funext i
  fin_cases i <;> simp [R, carrier]
  ring

def bandMask (T : Truncation) (x : ℤ → ℝ) (j : ℤ) := if R j ∈ T.K then x j else 0

def bandDiff (T : Truncation) (b : ℝ) (x : ℤ → ℝ) (j : ℤ) :=
  b * (bandMask T x (j+1) - bandMask T x (j-1))

theorem band_move_at (T : Truncation) (b : ℝ) (x : ℤ → ℝ) (j : ℤ) :
    retained T (bandMove b x) (R j) = ![(b : ℂ) * bandMask T x j, 0, 0] := by
  have h : R j 1 = 1 := rfl
  funext i
  by_cases hj : R j ∈ T.K <;> fin_cases i <;> simp [retained, bandMove, bandMask, h, hj, band_signal]

theorem band_vector (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : ℤ → ℝ)
    (j : ℤ) (hj : R j ∈ T.K) :
    navierQuad T (bandField T b x) (bandField T b x) ⟨R j,hj⟩ =
      ![(bandDiff T b x j : ℂ), 0, 0] := by
  rw [band_projected T hc]
  simp only [band_forward, band_backward, band_move_at]
  funext i
  fin_cases i <;> simp [bandDiff, mul_sub]

theorem band_stencil (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : ℤ → ℝ)
    (j : ℤ) (hj : R j ∈ T.K) (hm : R (j-1) ∈ T.K) (hp : R (j+1) ∈ T.K) :
    navierQuad T (bandField T b x) (bandField T b x) ⟨R j,hj⟩ 0 =
      (b : ℂ) * ((x (j+1) : ℂ) - (x (j-1) : ℂ)) := by
  rw [band_vector T hc]
  simp [bandDiff, bandMask, hm, hp]

/-- On every wave outside both branches the projected quadratic term vanishes.
On each branch it is the signed difference with the actual finite mask. -/
theorem band_closure (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : ℤ → ℝ) :
    navierQuad T (bandField T b x) (bandField T b x) = bandField T 0 (bandDiff T b x) := by
  have pos (j : ℤ) (h : R j ∈ T.K) :
      navierQuad T (bandField T b x) (bandField T b x) ⟨R j,h⟩ =
        bandField T 0 (bandDiff T b x) ⟨R j,h⟩ := by
    rw [band_vector T hc]
    exact (band_velocity 0 _ j).symm
  funext k
  by_cases hp : k.val ∈ Set.range R
  · obtain ⟨j,hj⟩ := hp
    have hm : R j ∈ T.K := by rw [hj]; exact k.property
    rw [show k = ⟨R j, hm⟩ from Subtype.ext hj.symm]
    exact pos j hm
  by_cases hn : -k.val ∈ Set.range R
  · obtain ⟨j,hj⟩ := hn
    have hm : R j ∈ T.K := by rw [hj]; exact T.neg_mem k.property
    have he : k = T.neg ⟨R j, hm⟩ := by
      apply Subtype.ext
      change k.val = -R j
      rw [hj, neg_neg]
    have hr := band_real T b x
    rw [he, navierQuad_preserves_real T hr hr, band_real T 0, pos]
  have fwd (p : Wave) (h : p ∉ Set.range R) : p + carrier ∉ Set.range R := by
    rintro ⟨j,hj⟩
    exact h ⟨j-1, by rw [← band_backward, hj, add_sub_cancel_right]⟩
  have back (p : Wave) (h : p ∉ Set.range R) : p - carrier ∉ Set.range R := by
    rintro ⟨j,hj⟩
    exact h ⟨j+1, by rw [← band_forward, hj, sub_add_cancel]⟩
  have z (p : Wave) (h : p ∉ Set.range R) (h' : -p ∉ Set.range R) :
      retained T (bandMove b x) p = 0 := by
    unfold retained
    split
    · funext i
      fin_cases i <;> simp [bandMove, band_signal_off x h h']
    · rfl
  rw [band_projected T hc, z _ (fwd _ hp) (by rw [neg_add, ← sub_eq_add_neg]; exact back _ hn),
      z _ (back _ hp) (by rw [sub_eq_add_neg, neg_add, neg_neg]; exact fwd _ hn)]
  funext i
  fin_cases i <;> simp [bandField, W, band_signal_off _ hp hn, shear]

theorem band_signal_zero (k : Wave) : S (fun _ => 0) k = 0 := by
  have zero (p : Wave) : bandPlus (fun _ => 0) p = 0 := by
    by_cases h : p ∈ Set.range R
    · obtain ⟨j,rfl⟩ := h
      exact band_injective.extend_apply _ _ j
    exact band_plus_off _ h
  simp [S, zero]

theorem band_pickup (T : Truncation) :
    bandField T 0 (fun j => if j = 1 then 1 else 0) = pickup T := by
  have delta (k : Wave) :
      bandPlus (fun j => if j = 1 then 1 else 0) k = if k = ray 2 then 1 else 0 := by
    rw [show ray 2 = R 1 by rfl]
    by_cases h : k ∈ Set.range R
    · obtain ⟨j,rfl⟩ := h
      simp only [band_injective.eq_iff]
      exact band_injective.extend_apply _ _ j
    have hn : k ≠ R 1 := by rintro rfl; exact h ⟨1,rfl⟩
    rw [band_plus_off _ h, ite_eq_right hn]
  funext k
  rw [pickup_coeff]
  simp only [bandField, W, S, delta, neg_eq_iff_eq_neg, shear]
  split_ifs <;> simp

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.band_injective
#print axioms HilbertSpine.ShearSector.band_separated
#print axioms HilbertSpine.ShearSector.band_plus_off
#print axioms HilbertSpine.ShearSector.band_signal
#print axioms HilbertSpine.ShearSector.band_signal_neg
#print axioms HilbertSpine.ShearSector.band_signal_off
#print axioms HilbertSpine.ShearSector.band_first_off
#print axioms HilbertSpine.ShearSector.band_velocity
#print axioms HilbertSpine.ShearSector.band_real
#print axioms HilbertSpine.ShearSector.band_solenoidal
#print axioms HilbertSpine.ShearSector.band_interaction
#print axioms HilbertSpine.ShearSector.band_raw
#print axioms HilbertSpine.ShearSector.band_projected
#print axioms HilbertSpine.ShearSector.band_forward
#print axioms HilbertSpine.ShearSector.band_backward
#print axioms HilbertSpine.ShearSector.band_move_at
#print axioms HilbertSpine.ShearSector.band_vector
#print axioms HilbertSpine.ShearSector.band_stencil
#print axioms HilbertSpine.ShearSector.band_closure
#print axioms HilbertSpine.ShearSector.band_signal_zero
#print axioms HilbertSpine.ShearSector.band_pickup
