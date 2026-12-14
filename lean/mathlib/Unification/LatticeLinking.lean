import Unification.CodimTwo
import Mathlib.Tactic.DeriveFintype

/-!
# Winding and linking in a finite cubic box

Signed phase winding around a primal loop equals the intersection of the loop with
any dual surface spanning the defect. Filling the other cycle gives the same integer.

The primal complex is the full box `[0,n]³`. Dual cells are indexed by the complementary
primal cells they cross. The dual complex is relative to the outside of the box, so closure
checks flux at every cube, allowing strands to exit through the boundary. In particular the
results apply to closed interior defect lines. There are no periodic identifications.
Summing along coordinate lines constructs fillings and proves that two dual surfaces
with the same boundary differ by a 3-boundary.

`winding_eq_linking` applies to any real edge field with the specified plaquette
circulations. Every closed defect admits such a field. For a vertex phase field,
`wrappedField_hasDefect` identifies the defect as the boundary of the integer jumps.
The chain convention counts a reversed edge with the opposite sign. The path convention
in `CodimTwo` wraps both directions separately, adding one turn for each reversed step
at the cut.
-/

namespace Unification.LatticeLinking

open Finset

noncomputable section

abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)
abbrev Cube (n : ℕ) := Fin n × Fin n × Fin n

/-- Positively oriented unit edges, indexed by their lower endpoints. -/
inductive Edge (n : ℕ)
  | x : Fin n → Fin (n+1) → Fin (n+1) → Edge n
  | y : Fin (n+1) → Fin n → Fin (n+1) → Edge n
  | z : Fin (n+1) → Fin (n+1) → Fin n → Edge n
  deriving DecidableEq, Fintype

/-- Unit squares oriented by the indicated ordered pair of axes. -/
inductive Face (n : ℕ)
  | xy : Fin n → Fin n → Fin (n+1) → Face n
  | xz : Fin n → Fin (n+1) → Fin n → Face n
  | yz : Fin (n+1) → Fin n → Fin n → Face n
  deriving DecidableEq, Fintype

abbrev Primal1 (n : ℕ) := Edge n → ℤ
abbrev Primal2 (n : ℕ) := Face n → ℤ
abbrev Dual1 (n : ℕ) := Face n → ℤ
abbrev Dual2 (n : ℕ) := Edge n → ℤ
abbrev Dual3 (n : ℕ) := Vertex n → ℤ

variable {n : ℕ}

def tail : Edge n → Vertex n
  | .x i j k => (i.castSucc, j, k)
  | .y i j k => (i, j.castSucc, k)
  | .z i j k => (i, j, k.castSucc)

def head : Edge n → Vertex n
  | .x i j k => (i.succ, j, k)
  | .y i j k => (i, j.succ, k)
  | .z i j k => (i, j, k.succ)

/-- Dual 3-boundary, with the sign convention of the primal coboundary. -/
def dualBoundary3 : Dual3 n →+ Dual2 n where
  toFun f e := f (head e) - f (tail e)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

/-- Signed circulation of edge values around each primal square. -/
def curl {R : Type} [AddCommGroup R] : (Edge n → R) →+ (Face n → R) where
  toFun S
    | .xy i j k => S (.y i.succ j k) - S (.y i.castSucc j k) -
        (S (.x i j.succ k) - S (.x i j.castSucc k))
    | .xz i j k => S (.z i.succ j k) - S (.z i.castSucc j k) -
        (S (.x i j k.succ) - S (.x i j k.castSucc))
    | .yz i j k => S (.z i j.succ k) - S (.z i j.castSucc k) -
        (S (.y i j k.succ) - S (.y i j k.castSucc))
  map_zero' := by funext p; cases p <;> simp
  map_add' := by intros; funext p; cases p <;> simp <;> abel

/-- The dual 2-boundary is the integral curl. -/
abbrev dualBoundary2 : Dual2 n →+ Dual1 n := curl

/-- Dual 1-boundary, the signed sum on the six faces of a primal cube. -/
def dualBoundary1 (D : Dual1 n) : Cube n → ℤ
  | (i, j, k) => D (.yz i.succ j k) - D (.yz i.castSucc j k) -
      (D (.xz i j.succ k) - D (.xz i j.castSucc k)) +
      (D (.xy i j k.succ) - D (.xy i j k.castSucc))

theorem dualBoundary2_boundary3 (f : Dual3 n) : dualBoundary2 (dualBoundary3 f) = 0 := by
  funext p
  cases p <;> simp [curl, dualBoundary3, head, tail] <;> abel

theorem dualBoundary1_boundary2 (S : Dual2 n) : dualBoundary1 (dualBoundary2 S) = 0 := by
  funext ⟨i,j,k⟩
  simp [dualBoundary1, curl]
  abel

/-! ### A contraction along coordinate lines -/

/-- Sum the first `t` steps of an axis. -/
private def along (a : Fin n → ℤ) (t : Fin (n+1)) : ℤ :=
  Fin.induction (motive := fun _ => ℤ) 0 (fun i s => s + a i) t

@[simp] private lemma along_zero (a : Fin n → ℤ) : along a 0 = 0 := rfl

@[simp] private lemma along_succ (a : Fin n → ℤ) (i : Fin n) :
    along a i.succ = along a i.castSucc + a i := rfl

private lemma along_add (a b : Fin n → ℤ) (t : Fin (n+1)) :
    along (fun i => a i + b i) t = along a t + along b t := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih => rw [along_succ, ih, along_succ, along_succ]; abel

/-- Integrate from the origin in the order z, y, x. -/
def potential (S : Dual2 n) : Dual3 n
  | (i, j, k) => along (fun l => S (.z 0 0 l)) k + along (fun l => S (.y 0 l k)) j +
      along (fun l => S (.x l j k)) i

/-- A dual surface obtained by summing first on the x = 0 plane, then along x.
Its boundary is `D` whenever `D` is closed. -/
def surface : Dual1 n →+ Dual2 n where
  toFun D
    | .x _ _ _ => 0
    | .y i j k => along (fun l => D (.xy l j k)) i
    | .z i j k => along (fun l => D (.yz 0 l k)) j + along (fun l => D (.xz l j k)) i
  map_zero' := by
    have hz (t : Fin (n+1)) : along (fun _ : Fin n => 0) t = 0 := by
      induction t using Fin.induction <;> simp_all
    funext e
    cases e <;> simp [hz]
  map_add' := by
    intros
    funext e
    cases e <;> simp [along_add]
    abel

/-- Every closed dual line in the box has a spanning surface. -/
theorem surface_boundary {D : Dual1 n} (hD : dualBoundary1 D = 0) :
    dualBoundary2 (surface D) = D := by
  funext p
  cases p with
  | xy i j k => simp [curl, surface]
  | xz i j k => simp [curl, surface]
  | yz i j k =>
    induction i using Fin.induction with
    | zero => simp [curl, surface]
    | succ i ih =>
      have h := congrFun hD (i,j,k)
      simp [dualBoundary1] at h
      simp [curl, surface] at ih ⊢
      linarith only [ih, h]

/-- Splitting an arbitrary surface into a filling of its boundary and a 3-boundary. -/
theorem decompose (S : Dual2 n) :
    S = surface (dualBoundary2 S) + dualBoundary3 (potential S) := by
  funext e
  cases e with
  | x i j k => simp [surface, dualBoundary3, potential, head, tail]
  | y i j k =>
    induction i using Fin.induction with
    | zero => simp [surface, dualBoundary3, potential, head, tail]
    | succ i ih =>
      simp [surface, dualBoundary3, potential, head, tail, curl] at ih ⊢
      linarith only [ih]
  | z i j k =>
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => simp [surface, dualBoundary3, potential, head, tail]
      | succ j ih =>
        simp [surface, dualBoundary3, potential, head, tail, curl] at ih ⊢
        linarith only [ih]
    | succ i ih =>
      simp [surface, dualBoundary3, potential, head, tail, curl] at ih ⊢
      linarith only [ih]

/-- Two surfaces spanning the same line differ by the boundary of an explicit 3-chain. -/
theorem difference_bounds {S T : Dual2 n} (h : dualBoundary2 S = dualBoundary2 T) :
    S - T = dualBoundary3 (potential (S - T)) := by
  simpa only [map_sub, h, sub_self, map_zero, zero_add] using decompose (S - T)

/-! ### Intersection and primal boundaries -/

/-- Each primal cell meets its complementary dual cell once with positive sign.
Coefficients include orientation and multiplicity. -/
def intersection {ι : Type} [Fintype ι] (c s : ι → ℤ) : ℤ := ∑ i, c i * s i

section Pairing

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Transpose an additive map by testing on individual cells. -/
def transpose (T : (ι → ℤ) →+ (κ → ℤ)) (c : κ → ℤ) (i : ι) : ℤ :=
  intersection c (T (Pi.single i 1))

lemma intersection_transpose (T : (ι → ℤ) →+ (κ → ℤ)) (c : κ → ℤ) (s : ι → ℤ) :
    intersection (transpose T c) s = intersection c (T s) := by
  have expand : ∑ i, s i • (Pi.single i 1 : ι → ℤ) = s := by
    funext j
    simp [Pi.single_apply, zsmul_eq_mul]
  conv_rhs => arg 2; rw [← expand]
  rw [map_sum]
  simp only [map_zsmul, intersection, transpose, sum_mul, Finset.sum_apply, Pi.smul_apply, mul_sum]
  simp only [zsmul_eq_mul, Int.cast_id]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma intersection_single (c : ι → ℤ) (i : ι) :
    intersection c (Pi.single i 1) = c i := by
  simp [intersection, Pi.single_apply]

end Pairing

/-- Primal edge boundary, with one positive head and one negative tail per edge. -/
def boundary1 (L : Primal1 n) : Vertex n → ℤ := transpose dualBoundary3 L

/-- Primal square boundary, with signs given by the oriented circulation. -/
def boundary2 (A : Primal2 n) : Primal1 n := transpose dualBoundary2 A

theorem boundary1_boundary2 (A : Primal2 n) : boundary1 (boundary2 A) = 0 := by
  funext v
  change intersection (transpose dualBoundary2 A) (dualBoundary3 (Pi.single v 1)) = 0
  rw [intersection_transpose, dualBoundary2_boundary3]
  simp [intersection]

/-- A closed primal 1-chain has zero algebraic intersection with every dual 3-boundary. -/
theorem intersection_boundary {L : Primal1 n} (hL : boundary1 L = 0) (f : Dual3 n) :
    intersection L (dualBoundary3 f) = 0 := by
  rw [← intersection_transpose, ← boundary1, hL]
  simp [intersection]

/-- The intersection with a loop is the same for any two surfaces of equal boundary. -/
theorem surface_independent {L : Primal1 n} (hL : boundary1 L = 0)
    {S T : Dual2 n} (h : dualBoundary2 S = dualBoundary2 T) :
    intersection L S = intersection L T := by
  apply sub_eq_zero.mp
  have hzero := intersection_boundary hL (potential (S - T))
  rw [← difference_bounds h] at hzero
  simpa [intersection, mul_sub, sum_sub_distrib] using hzero

/-- The intersection with the coordinate filling. For cycles this is the linking number. -/
def linking (L : Primal1 n) (D : Dual1 n) : ℤ := intersection L (surface D)

/-- Any dual spanning surface computes the same linking number. -/
theorem linking_eq_intersection {L : Primal1 n} (hL : boundary1 L = 0)
    {S : Dual2 n} {D : Dual1 n} (hS : dualBoundary2 S = D) :
    linking L D = intersection L S := by
  subst D
  exact surface_independent hL (surface_boundary (dualBoundary1_boundary2 S))

/-- Transposing the coordinate filling gives a primal filling for every primal loop. -/
def primalSurface (L : Primal1 n) : Primal2 n := transpose surface L

theorem primalSurface_boundary {L : Primal1 n} (hL : boundary1 L = 0) :
    boundary2 (primalSurface L) = L := by
  funext e
  change intersection (transpose surface L) (dualBoundary2 (Pi.single e 1)) = L e
  rw [intersection_transpose]
  exact (linking_eq_intersection hL rfl).trans (intersection_single L e)

/-- Symmetry under exchanging primal and dual. Intersecting the primal loop with any
dual filling equals intersecting the dual line with any primal filling. -/
theorem linking_symmetric (A : Primal2 n) (S : Dual2 n) :
    intersection (boundary2 A) S = intersection (dualBoundary2 S) A := by
  rw [boundary2, intersection_transpose]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The linking number can equally be computed by filling the primal loop. -/
theorem linking_eq_primal_intersection {L : Primal1 n} {D : Dual1 n}
    (hD : dualBoundary1 D = 0) {A : Primal2 n} (hA : boundary2 A = L) :
    linking L D = intersection D A := by
  rw [linking, ← hA, linking_symmetric, surface_boundary hD]

/-- A single oriented plaquette loop reads the multiplicity of its transverse dual edge. -/
theorem linking_plaquette {D : Dual1 n} (hD : dualBoundary1 D = 0) (p : Face n) :
    linking (boundary2 (Pi.single p 1)) D = D p := by
  rw [linking_eq_primal_intersection hD rfl, intersection_single]

/-- Two interior unit squares in the box of side three link once. The lower x-edge of
the primal xy-square pierces the dual square in the positive direction. -/
theorem linked_squares :
    linking (boundary2 (Pi.single (.xy 1 1 1 : Face 3) 1))
      (dualBoundary2 (Pi.single (.x 1 1 1 : Edge 3) 1)) = 1 := by
  rw [linking_plaquette (dualBoundary1_boundary2 _)]
  norm_num [curl, Pi.single_apply, Fin.ext_iff]

/-! ### Real edge fields and phase winding -/

/-- The field is in radians. Its circulation around each face is `2π` times the
multiplicity of the dual line through that face. -/
def HasDefect (F : Edge n → ℝ) (D : Dual1 n) : Prop :=
  ∀ p, curl F p = (D p : ℝ) * (2 * Real.pi)

/-- Signed circulation in turns, counting each positive edge with its chain coefficient. -/
def winding (L : Primal1 n) (F : Edge n → ℝ) : ℝ :=
  (∑ e, (L e : ℝ) * F e) / (2 * Real.pi)

/-- An integral sheet gives a field in radians, with no restriction on step size. -/
def sheetField (S : Dual2 n) (e : Edge n) : ℝ := (S e : ℝ) * (2 * Real.pi)

theorem sheetField_hasDefect (S : Dual2 n) : HasDefect (sheetField S) (dualBoundary2 S) := by
  intro p
  cases p <;> simp [curl, sheetField, sub_mul]

/-- Every closed line has a real edge field with the prescribed circulation. -/
theorem exists_field {D : Dual1 n} (hD : dualBoundary1 D = 0) :
    ∃ F, HasDefect F D := by
  refine ⟨sheetField (surface D), ?_⟩
  simpa only [surface_boundary hD] using sheetField_hasDefect (surface D)

/-- Discrete Stokes for an arbitrary integral primal 2-chain and real edge field. -/
theorem stokes (A : Primal2 n) (F : Edge n → ℝ) :
    ∑ e, (boundary2 A e : ℝ) * F e = ∑ p, (A p : ℝ) * curl F p := by
  simp only [boundary2, transpose, intersection, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  cases p <;> simp [curl, Pi.single_apply, mul_sub, sub_mul, sum_sub_distrib]

/-- On a closed loop, local circulation determines winding through the linking number. -/
theorem winding_eq_linking {L : Primal1 n} (hL : boundary1 L = 0)
    {D : Dual1 n} (hD : dualBoundary1 D = 0) {F : Edge n → ℝ} (hF : HasDefect F D) :
    winding L F = (linking L D : ℝ) := by
  rw [linking_eq_primal_intersection hD (primalSurface_boundary hL), winding]
  conv_lhs => rw [← primalSurface_boundary hL, stokes]
  unfold HasDefect at hF
  simp_rw [hF, ← mul_assoc _ _ (2 * Real.pi)]
  rw [← sum_mul, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  simp [intersection, mul_comm]

/-- Any spanning surface computes the winding of any field with that defect. -/
theorem winding_eq_intersection {L : Primal1 n} (hL : boundary1 L = 0)
    {D : Dual1 n} {F : Edge n → ℝ} (hF : HasDefect F D)
    {S : Dual2 n} (hS : dualBoundary2 S = D) :
    winding L F = (intersection L S : ℝ) := by
  subst D
  rw [winding_eq_linking hL (dualBoundary1_boundary2 S) hF, linking_eq_intersection hL rfl]

/-- Original phase difference on a positively oriented edge. -/
def step (φ : Vertex n → ℝ) (e : Edge n) : ℝ := φ (head e) - φ (tail e)

/-- Principal steps in `(-π,π]` on positive edges. -/
def wrappedField (φ : Vertex n → ℝ) (e : Edge n) : ℝ := CodimTwo.wrap (step φ e)

/-- Signed number of full turns added to each step by wrapping. -/
def jumpSheet (φ : Vertex n → ℝ) (e : Edge n) : ℤ :=
  -toIocDiv Real.two_pi_pos (-Real.pi) (step φ e)

/-- The line carried by the plaquette vorticities of the phase field. -/
def defect (φ : Vertex n → ℝ) : Dual1 n := dualBoundary2 (jumpSheet φ)

theorem defect_closed (φ : Vertex n → ℝ) : dualBoundary1 (defect φ) = 0 :=
  dualBoundary1_boundary2 _

/-- The integer boundary of the jumps is exactly the signed wrapped circulation in turns. -/
theorem wrappedField_hasDefect (φ : Vertex n → ℝ) : HasDefect (wrappedField φ) (defect φ) := by
  have split : wrappedField φ = step φ + sheetField (jumpSheet φ) := by
    funext e
    simp [wrappedField, CodimTwo.wrap_eq_sub_mul, sheetField, jumpSheet, sub_eq_add_neg]
  have flat : curl (step φ) = 0 := by
    funext p
    cases p <;> simp [curl, step, head, tail] <;> abel
  rw [split]
  intro p
  rw [map_add, flat, zero_add]
  exact sheetField_hasDefect _ p

/-- Signed wrapped winding of a phase field equals linking with its closed defect line. -/
theorem phase_winding_eq_linking {L : Primal1 n} (hL : boundary1 L = 0) (φ : Vertex n → ℝ) :
    winding L (wrappedField φ) = (linking L (defect φ) : ℝ) :=
  winding_eq_linking hL (defect_closed φ) (wrappedField_hasDefect φ)

/-! ### Comparison with paths that wrap each traversal separately -/

/-- A nearest-neighbour walk of `m` steps. Each step names a positive lattice edge
and records whether the walk traverses it backwards. -/
structure Walk (n m : ℕ) where
  vertex : Fin (m+1) → Vertex n
  edge : Fin m → Edge n
  backward : Fin m → Bool
  start (i : Fin m) : vertex i.castSucc = if backward i then head (edge i) else tail (edge i)
  finish (i : Fin m) : vertex i.succ = if backward i then tail (edge i) else head (edge i)

namespace Walk

variable {m : ℕ} (w : Walk n m)

/-- Net traversal counts, including repeated edges and cancellations. -/
def chain (e : Edge n) : ℤ :=
  ∑ i, if w.edge i = e then (if w.backward i then -1 else 1) else 0

private lemma sum_chain {R : Type} [Ring R] (a : Edge n → R) :
    ∑ e, (w.chain e : R) * a e =
      ∑ i, if w.backward i then -a (w.edge i) else a (w.edge i) := by
  simp only [chain, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (w.edge i)]
  · cases w.backward i <;> simp
  · intro e he
    simp [Ne.symm he]

/-- The chain of a walk with equal endpoints is a cycle. -/
theorem chain_closed (hc : w.vertex (Fin.last m) = w.vertex 0) : boundary1 w.chain = 0 := by
  funext v
  let f : Vertex n → ℤ := Pi.single v 1
  let g := f ∘ w.vertex
  have h := w.sum_chain (dualBoundary3 f)
  simp only [Int.cast_id] at h
  change ∑ e, w.chain e * dualBoundary3 f e = 0
  rw [h]
  have diff (i : Fin m) :
      (if w.backward i then -dualBoundary3 f (w.edge i) else dualBoundary3 f (w.edge i)) =
        g i.succ - g i.castSucc := by
    simp only [g, Function.comp_apply, w.start, w.finish]
    cases hrev : w.backward i <;> simp [dualBoundary3]
  simp_rw [diff]
  have ht := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  rw [show g (Fin.last m) = g 0 by simp [g, hc]] at ht
  rw [sum_sub_distrib]
  omega

/-- Each backwards crossing whose positive step wraps to π contributes one extra turn
to the path convention relative to signed chain winding. -/
def reverseCuts (φ : Vertex n → ℝ) : ℝ :=
  ∑ i, if w.backward i then CodimTwo.branchCut (step φ (w.edge i)) else 0

/-- Exact comparison with the path convention, including all branch-cut traversals. -/
theorem codimTwo_winding (φ : Vertex n → ℝ) :
    CodimTwo.winding (φ ∘ w.vertex) = winding w.chain (wrappedField φ) + w.reverseCuts φ := by
  have diff (i : Fin m) :
      CodimTwo.wrap (φ (w.vertex i.succ) - φ (w.vertex i.castSucc)) =
        (if w.backward i then -wrappedField φ (w.edge i) else wrappedField φ (w.edge i)) +
        (2 * Real.pi) * (if w.backward i then CodimTwo.branchCut (step φ (w.edge i)) else 0) := by
    rw [w.start, w.finish]
    cases h : w.backward i with
    | false => simp [wrappedField, step]
    | true =>
      have hcut := CodimTwo.wrap_add_wrap_neg (step φ (w.edge i))
      simp [wrappedField, step] at hcut ⊢
      linarith only [hcut]
  simp only [CodimTwo.winding, Function.comp_apply, diff, sum_add_distrib, ← mul_sum, add_div,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne', winding, w.sum_chain, reverseCuts]

/-- For every closed walk, path winding is linking plus the reverse-cut count. -/
theorem codimTwo_winding_eq_linking_add_reverseCuts (φ : Vertex n → ℝ)
    (hc : w.vertex (Fin.last m) = w.vertex 0) :
    CodimTwo.winding (φ ∘ w.vertex) = (linking w.chain (defect φ) : ℝ) + w.reverseCuts φ := by
  rw [w.codimTwo_winding, phase_winding_eq_linking (w.chain_closed hc)]

/-- On a closed walk with no backwards traversal at the cut, the original
`CodimTwo.winding` equals the integer linking number of the walk and the defect. -/
theorem codimTwo_winding_eq_linking (φ : Vertex n → ℝ)
    (hc : w.vertex (Fin.last m) = w.vertex 0)
    (hcut : ∀ i, w.backward i = true → wrappedField φ (w.edge i) ≠ Real.pi) :
    CodimTwo.winding (φ ∘ w.vertex) = (linking w.chain (defect φ) : ℝ) := by
  rw [w.codimTwo_winding_eq_linking_add_reverseCuts φ hc, add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  split
  · next h => exact ite_eq_right (hcut i h)
  · rfl

end Walk

#print axioms dualBoundary2_boundary3
#print axioms dualBoundary1_boundary2
#print axioms surface_boundary
#print axioms difference_bounds
#print axioms boundary1_boundary2
#print axioms intersection_boundary
#print axioms surface_independent
#print axioms linking_eq_intersection
#print axioms primalSurface_boundary
#print axioms linking_symmetric
#print axioms linking_eq_primal_intersection
#print axioms linked_squares
#print axioms exists_field
#print axioms stokes
#print axioms winding_eq_linking
#print axioms winding_eq_intersection
#print axioms defect_closed
#print axioms wrappedField_hasDefect
#print axioms phase_winding_eq_linking
#print axioms Walk.chain_closed
#print axioms Walk.codimTwo_winding_eq_linking_add_reverseCuts
#print axioms Walk.codimTwo_winding_eq_linking

end

end Unification.LatticeLinking
