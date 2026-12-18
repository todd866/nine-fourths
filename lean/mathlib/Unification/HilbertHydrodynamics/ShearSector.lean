import Unification.HilbertHydrodynamics.OrbitSector

/-!
# A real shear couples the arithmetic Fourier rays

The first component is the entire ray state from OrbitSector. The second
adds one conjugate pair of shear waves. The calculation is valid on every
symmetric truncation retaining that pair. Absent neighbors contribute zero.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector
open scoped ComplexConjugate

def carrier : Wave := ![0, 0, 2]

theorem closes : carrier + ray 2 + -ray 4 = 0 := by
  funext j
  fin_cases j <;> norm_num [carrier, ray]

theorem tuned : PrimeFlow.rate carrier + PrimeFlow.rate (ray 2) + PrimeFlow.rate (-ray 4) = 0 :=
  (PrimeFlow.resonance closes (n := 2) (m := 2) rfl rfl le_rfl le_rfl).mpr ⟨rfl, rfl⟩

def shear (b : ℝ) (p : Wave) : ℂ :=
  (if p = carrier then Complex.I * b else 0) -
  (if p = -carrier then Complex.I * b else 0)

def velocity (b : ℝ) (x : State) (p : Wave) : Vec3C :=
  ![signal x p, shear b p, 0]

def field (T : Truncation) (b : ℝ) (x : State) : ModeField T :=
  fun p => velocity b x p.val

theorem same_reading (b : ℝ) (x : State) (n : ℕ) :
    velocity b x (ray n) 0 = x n := signal_at x n

theorem shear_off (b : ℝ) {p : Wave} (h : p 0 ≠ 0 ∨ p 1 ≠ 0) : shear b p = 0 := by
  have a : p ≠ carrier := by rintro rfl; simp [carrier] at h
  have c : p ≠ -carrier := by rintro rfl; simp [carrier] at h
  simp [shear, a, c]

theorem first_off (x : State) {p : Wave} (h : p 0 ≠ 0) : signal x p = 0 :=
  congrFun (transverse_off x h) 0

theorem solenoidal (T : Truncation) (b : ℝ) (x : State) : IsIncomp T (field T b x) := by
  intro p
  have hx : (p.val 0 : ℂ) * signal x p.val = 0 := by
    by_cases h : p.val 0 = 0
    · simp [h]
    · simp [first_off x h]
  have hb : (p.val 1 : ℂ) * shear b p.val = 0 := by
    by_cases h : p.val 1 = 0
    · simp [h]
    · simp [shear_off b (Or.inr h)]
  simp [field, velocity, kDot, Fin.sum_univ_succ, hx, hb]

theorem real_field (T : Truncation) (b : ℝ) (x : State) : IsReal T (field T b x) := by
  intro p
  have h : shear b (-p.val) = conj (shear b p.val) := by
    simp only [shear, neg_eq_iff_eq_neg, neg_neg, map_sub, apply_ite (conj : ℂ → ℂ),
      map_mul, Complex.conj_I, Complex.conj_ofReal, map_zero]
    split_ifs <;> ring
  funext j
  fin_cases j <;> simp [field, velocity, signal, vecConj, h, add_comm]

theorem conserved (T : Truncation) (b : ℝ) (x : State) :
    triForm T (field T b x) (field T b x) (field T b x) = 0 :=
  energy_conservation T (solenoidal T b x) (solenoidal T b x) (real_field T b x)

def move (b : ℝ) (x : State) (q : Wave) : Vec3C :=
  ![(q 1 : ℂ) * b * signal x q, 0, 0]

theorem interaction (b : ℝ) (x : State) (p q : Wave) :
    (Complex.I * kDot q (velocity b x p)) • velocity b x q =
    (if p = -carrier then move b x q else 0) -
    (if p = carrier then move b x q else 0) := by
  by_cases h : q 0 = 0
  · by_cases j : q 1 = 0
    · simp [kDot, Fin.sum_univ_succ, velocity, h, j, move, show (0 : Vec3C) = ![0,0,0] by
        funext i; fin_cases i <;> rfl]
    funext i
    fin_cases i <;> simp [kDot, Fin.sum_univ_succ, velocity, h, move, shear,
      show q ≠ carrier by rintro rfl; exact j rfl,
      show q ≠ -carrier by rintro rfl; exact j rfl] <;>
      split_ifs <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · have a := shear_off b (p := q) (Or.inl h)
    have hz : velocity b x q = 0 := by
      funext i; fin_cases i <;> simp [velocity, a, first_off x h]
    have hm : move b x q = 0 := by
      funext i; fin_cases i <;> simp [move, first_off x h]
    simp [hz, hm]

def retained (T : Truncation) (f : Wave → Vec3C) (q : Wave) :=
  if q ∈ T.K then f q else 0

theorem sift (T : Truncation) {d : Wave} (hd : d ∈ T.K) (v : Wave → Vec3C) (k : T.K) :
    (∑ p : T.K, ∑ q : T.K, if p.val + q.val = k.val then
      (if p.val = d then v q.val else 0) else 0) = retained T v (k.val - d) := by
  rw [Fintype.sum_eq_single (⟨d, hd⟩ : T.K)]
  · simp only [↓reduceIte, ← eq_sub_iff_add_eq', retained]
    split
    next h =>
      rw [Fintype.sum_eq_single (⟨k.val - d, h⟩ : T.K)]
      · simp
      · intro q hq
        exact ite_eq_right (fun e => hq (Subtype.ext e))
    next h =>
      refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
      exact fun e => h (e ▸ q.property)
  · intro p hp
    have hn : p.val ≠ d := fun e => hp (Subtype.ext e)
    simp [hn]

theorem raw (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : State) (k : T.K) :
    advectRaw T (field T b x) (field T b x) k =
      retained T (move b x) (k.val + carrier) - retained T (move b x) (k.val - carrier) := by
  unfold advectRaw field
  have dist (P : Prop) [Decidable P] (u v : Vec3C) :
      (if P then u - v else 0) = (if P then u else 0) - (if P then v else 0) := by
    split <;> simp
  simp_rw [interaction, dist, Finset.sum_sub_distrib]
  rw [sift T (T.neg_mem hc), sift T hc, sub_neg_eq_add]

/-- The Leray projection leaves both terms unchanged in this plane. -/
theorem projected (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : State) (k : T.K)
    (h : k.val 0 = 0) :
    navierQuad T (field T b x) (field T b x) k =
      retained T (move b x) (k.val + carrier) - retained T (move b x) (k.val - carrier) := by
  have z (q : Wave) (i : Fin 3) (hi : i ≠ 0) : retained T (move b x) q i = 0 := by
    unfold retained
    split
    · fin_cases i <;> simp_all [move]
    · rfl
  unfold navierQuad
  rw [raw T hc]
  funext i
  simp [leray, kDot, Fin.sum_univ_succ, h, z _ 1 (by decide), z _ 2 (by decide)]

def along (T : Truncation) (b : ℝ) (x : State) (m : ℕ) : Vec3C :=
  if ray m ∈ T.K then ![(b : ℂ) * x m, 0, 0] else 0

theorem move_ray (T : Truncation) (b : ℝ) (x : State) (m : ℕ) :
    retained T (move b x) (ray m) = along T b x m := by
  have h : ray m 1 = 1 := rfl
  simp [retained, move, along, h, signal_at]

/-- On the ray the full quadratic term reduces to an exact difference
of neighbors, including the boundary convention of the actual mask. -/
theorem ray_equation (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (x : State)
    (n : ℕ) (h : ray (n+2) ∈ T.K) :
    navierQuad T (field T b x) (field T b x) ⟨ray (n+2), h⟩ =
      along T b x (n+4) - along T b x n := by
  have h₁ : ray (n+2) + carrier = ray (n+4) := by
    funext i
    fin_cases i <;> simp [ray, carrier]
    omega
  have h₂ : ray (n+2) - carrier = ray n := by
    funext i
    fin_cases i <;> simp [ray, carrier]
  rw [projected T hc b x _ rfl]
  simp only [h₁, h₂, move_ray]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.closes
#print axioms HilbertSpine.ShearSector.tuned
#print axioms HilbertSpine.ShearSector.same_reading
#print axioms HilbertSpine.ShearSector.shear_off
#print axioms HilbertSpine.ShearSector.first_off
#print axioms HilbertSpine.ShearSector.solenoidal
#print axioms HilbertSpine.ShearSector.real_field
#print axioms HilbertSpine.ShearSector.conserved
#print axioms HilbertSpine.ShearSector.interaction
#print axioms HilbertSpine.ShearSector.sift
#print axioms HilbertSpine.ShearSector.raw
#print axioms HilbertSpine.ShearSector.projected
#print axioms HilbertSpine.ShearSector.move_ray
#print axioms HilbertSpine.ShearSector.ray_equation
