import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Unification.RecordDimension.Fat
import Unification.RecordDimension.Packing

namespace Unification.RecordDimension.Blind

open Finset Filter Topology
open Unification.RecordDimension.Fat
open Unification.RecordDimension.Packing
open Unification.RegistrationCore.HorizonCollapse

noncomputable section
attribute [local instance 10] Classical.propDecidable

section Core
variable {D : ℕ}

theorem self_mem_ballFinset (x₀ : Fin D → ℤ) (r : ℕ) : x₀ ∈ ballFinset x₀ r := by
  rw [mem_ballFinset_iff]; intro j; simp [abs_le]

/-- Exact rational fatness of `Q ⊆ ℤ^D`. -/
def IsFatRat (β : ℚ) (Q : Finset (Fin D → ℤ)) (x₀ : Fin D → ℤ) (r : ℕ) : Prop :=
  ballFinset x₀ r ⊆ Q ∧ (Q.card : ℚ) ≤ β * ((2 * r + 1 : ℕ) : ℚ) ^ D

theorem IsFatRat.toIsFat {β : ℚ} {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r : ℕ}
    (h : IsFatRat β Q x₀ r) : IsFat (β : ℝ) Q x₀ r := by
  refine ⟨h.1, ?_⟩
  have := h.2
  exact_mod_cast this
/-- Sign flip of coordinates selected by `ε : Fin D → Bool` about centre `c`. -/
def signFlip (c : Fin D → ℤ) (ε : Fin D → Bool) (x : Fin D → ℤ) : Fin D → ℤ :=
  fun j => if ε j then 2 * c j - x j else x j

/-- Coordinate permutation `π ∈ S_D` about centre `c`. -/
def permCoord (c : Fin D → ℤ) (π : Equiv.Perm (Fin D)) (x : Fin D → ℤ) : Fin D → ℤ :=
  fun j => c j + (x (π j) - c (π j))

/-- Full hyperoctahedral action `(π, ε) ∈ B_D` about centre `c`. -/
def hyperoctAction (c : Fin D → ℤ) (π : Equiv.Perm (Fin D)) (ε : Fin D → Bool)
    (x : Fin D → ℤ) : Fin D → ℤ :=
  signFlip c ε (permCoord c π x)

/-- Invariance of `Q` under all coordinate sign flips `(ℤ/2ℤ)^D` about `c`. -/
def SignFlipSymm (Q : Finset (Fin D → ℤ)) (c : Fin D → ℤ) : Prop :=
  ∀ (ε : Fin D → Bool) (x : Fin D → ℤ), x ∈ Q → signFlip c ε x ∈ Q

/-- Invariance of `Q` under all coordinate permutations `S_D` about `c`. -/
def PermSymm (Q : Finset (Fin D → ℤ)) (c : Fin D → ℤ) : Prop :=
  ∀ (π : Equiv.Perm (Fin D)) (x : Fin D → ℤ), x ∈ Q → permCoord c π x ∈ Q

/-- Invariance of `Q` under the full hyperoctahedral group `B_D` about `c`. -/
def HyperoctahedralSymm (Q : Finset (Fin D → ℤ)) (c : Fin D → ℤ) : Prop :=
  ∀ (π : Equiv.Perm (Fin D)) (ε : Fin D → Bool) (x : Fin D → ℤ),
    x ∈ Q → hyperoctAction c π ε x ∈ Q

theorem signFlip_false (c x : Fin D → ℤ) : signFlip c (fun _ => false) x = x := by
  funext j; simp [signFlip]

theorem permCoord_one (c x : Fin D → ℤ) : permCoord c 1 x = x := by
  funext j; simp [permCoord]

theorem hyperoctahedralSymm_iff (Q : Finset (Fin D → ℤ)) (c : Fin D → ℤ) :
    HyperoctahedralSymm Q c ↔ PermSymm Q c ∧ SignFlipSymm Q c := by
  constructor
  · intro h
    refine ⟨fun π x hx => ?_, fun ε x hx => ?_⟩
    · simpa [hyperoctAction, signFlip_false] using h π (fun _ => false) x hx
    · simpa [hyperoctAction, permCoord_one] using h 1 ε x hx
  · rintro ⟨hp, hs⟩ π ε x hx
    exact hs ε _ (hp π x hx)

theorem HyperoctahedralSymm.permSymm {Q : Finset (Fin D → ℤ)} {c : Fin D → ℤ}
    (h : HyperoctahedralSymm Q c) : PermSymm Q c :=
  ((hyperoctahedralSymm_iff Q c).mp h).1

theorem HyperoctahedralSymm.signFlipSymm {Q : Finset (Fin D → ℤ)} {c : Fin D → ℤ}
    (h : HyperoctahedralSymm Q c) : SignFlipSymm Q c :=
  ((hyperoctahedralSymm_iff Q c).mp h).2

/-! ### Coordinate extents and bounded aspect ratio -/

/-- Maximum coordinate value of `Q` in direction `j`. -/
def coordMax (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) : ℤ :=
  (Q.image fun x => x j).max' (hQ.image _)

/-- Minimum coordinate value of `Q` in direction `j`. -/
def coordMin (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) : ℤ :=
  (Q.image fun x => x j).min' (hQ.image _)

/-- Extent (max minus min) of `Q` in coordinate direction `j`. -/
def coordExtent (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) : ℕ :=
  (coordMax Q hQ j - coordMin Q hQ j).toNat

/-- Coordinate extents are within a constant factor `K` of one another. -/
def BalancedExtents (K : ℚ) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) : Prop :=
  ∀ i j : Fin D, (coordExtent Q hQ i : ℚ) ≤ K * (coordExtent Q hQ j : ℚ)

theorem le_coordMax {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {x : Fin D → ℤ} (hx : x ∈ Q)
    (j : Fin D) : x j ≤ coordMax Q hQ j := by
  unfold coordMax
  exact Finset.le_max' (Q.image fun y => y j) (x j) (Finset.mem_image_of_mem _ hx)

theorem coordMin_le {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {x : Fin D → ℤ} (hx : x ∈ Q)
    (j : Fin D) : coordMin Q hQ j ≤ x j := by
  unfold coordMin
  exact Finset.min'_le (Q.image fun y => y j) (x j) (Finset.mem_image_of_mem _ hx)

theorem exists_mem_coordMax (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) :
    ∃ x ∈ Q, x j = coordMax Q hQ j := by
  have hm := Finset.max'_mem (Q.image fun x => x j) (hQ.image _)
  simpa [coordMax] using hm

theorem exists_mem_coordMin (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) :
    ∃ x ∈ Q, x j = coordMin Q hQ j := by
  have hm := Finset.min'_mem (Q.image fun x => x j) (hQ.image _)
  simpa [coordMin] using hm

theorem coordMin_le_coordMax (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) :
    coordMin Q hQ j ≤ coordMax Q hQ j := by
  have ⟨x, hx⟩ := hQ
  exact (coordMin_le hQ hx j).trans (le_coordMax hQ hx j)

theorem coordExtent_cast (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (j : Fin D) :
    (coordExtent Q hQ j : ℤ) = coordMax Q hQ j - coordMin Q hQ j := by
  unfold coordExtent
  have := coordMin_le_coordMax Q hQ j
  omega

/-- Coordinate-permutation symmetry forces all coordinate extents to be equal (`K = 1`). -/
theorem permSymm_coordExtent_eq {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hp : PermSymm Q c) (i j : Fin D) :
    coordExtent Q hQ i = coordExtent Q hQ j := by
  have hle : ∀ a b : Fin D, coordMax Q hQ a - coordMin Q hQ a ≤
      coordMax Q hQ b - coordMin Q hQ b := by
    intro a b
    obtain ⟨x, hx, hxmax⟩ := exists_mem_coordMax Q hQ a
    obtain ⟨y, hy, hymin⟩ := exists_mem_coordMin Q hQ a
    let π := Equiv.swap a b
    have hx' : permCoord c π x ∈ Q := hp π x hx
    have hy' : permCoord c π y ∈ Q := hp π y hy
    have h1 : permCoord c π x b ≤ coordMax Q hQ b := le_coordMax hQ hx' b
    have h2 : coordMin Q hQ b ≤ permCoord c π y b := coordMin_le hQ hy' b
    simp only [permCoord, π, Equiv.swap_apply_right] at h1 h2
    linarith
  have heq : coordMax Q hQ i - coordMin Q hQ i = coordMax Q hQ j - coordMin Q hQ j :=
    le_antisymm (hle i j) (hle j i)
  unfold coordExtent
  rw [heq]

theorem permSymm_balancedExtents_one {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hp : PermSymm Q c) : BalancedExtents 1 Q hQ := by
  intro i j
  rw [permSymm_coordExtent_eq hQ hp i j, one_mul]

/-! ### Lattice convexity (`ℚ` and `ℝ`) and star-shapedness -/

/-- Canonical embedding `ℤ^D → ℚ^D`. -/
def toRat (x : Fin D → ℤ) : Fin D → ℚ := fun j => (x j : ℚ)

/-- Canonical embedding `ℤ^D → ℝ^D`. -/
def toReal (x : Fin D → ℤ) : Fin D → ℝ := fun j => (x j : ℝ)

/-- Lattice convexity over `ℚ`: every integer point in the rational convex hull of `Q` lies in `Q`. -/
def LatticeConvex (Q : Finset (Fin D → ℤ)) : Prop :=
  ∀ z : Fin D → ℤ, toRat z ∈ convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) → z ∈ Q

/-- Lattice convexity over `ℝ`: every integer point in the real convex hull of `Q` lies in `Q`. -/
def RealLatticeConvex (Q : Finset (Fin D → ℤ)) : Prop :=
  ∀ z : Fin D → ℤ, toReal z ∈ convexHull ℝ (toReal '' (Q : Set (Fin D → ℤ))) → z ∈ Q

/-- Real lattice convexity implies rational lattice convexity. -/
theorem RealLatticeConvex.toLatticeConvex {Q : Finset (Fin D → ℤ)} (h : RealLatticeConvex Q) :
    LatticeConvex Q := by
  intro z hz
  apply h z
  let φ : (Fin D → ℚ) → (Fin D → ℝ) := fun v j => (v j : ℝ)
  let T : Set (Fin D → ℚ) := {v | φ v ∈ convexHull ℝ (toReal '' (Q : Set (Fin D → ℤ)))}
  have hsub : convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) ⊆ T := by
    apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      exact subset_convexHull ℝ _ ⟨x, hx, by funext j; simp [φ, toRat, toReal]⟩
    · intro u hu v hv a b ha hb hab
      change φ (a • u + b • v) ∈ convexHull ℝ _
      have hφ : φ (a • u + b • v) = (a : ℝ) • φ u + (b : ℝ) • φ v := by
        funext j; simp [φ]
      rw [hφ]
      exact (convex_convexHull ℝ _) hu hv (by exact_mod_cast ha) (by exact_mod_cast hb)
        (by exact_mod_cast hab)
  have hzT : toRat z ∈ T := hsub hz
  have hφz : φ (toRat z) = toReal z := by funext j; simp [φ, toRat, toReal]
  exact hφz ▸ hzT

/-- Discrete coordinate-box star-shapedness about `c`: for every `x ∈ Q`, the entire axis-aligned
box between `c` and `x` lies in `Q`. -/
def BoxStarShaped (Q : Finset (Fin D → ℤ)) (c : Fin D → ℤ) : Prop :=
  ∀ x ∈ Q, ∀ y : Fin D → ℤ,
    (∀ j, min (c j) (x j) ≤ y j ∧ y j ≤ max (c j) (x j)) → y ∈ Q

/-- Union of closed unit cubes `x + [-1/2, 1/2]^D` centred at the lattice sites of `Q`. -/
def unitCubeUnion (Q : Finset (Fin D → ℤ)) : Set (Fin D → ℝ) :=
  ⋃ x ∈ (Q : Set (Fin D → ℤ)), {p : Fin D → ℝ | ∀ j, |p j - (x j : ℝ)| ≤ (1 : ℝ) / 2}


/-! ## §2. Positive theorems: symmetry + convexity ⇒ `IsFat` / `UniformlyFat` ⇒ `d = 3` -/


variable {D : ℕ}

/-- Radius of `Q` from centre `c` along coordinate `j` (for sign-flip symmetric sets). -/
def coordRadius (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (c : Fin D → ℤ) (j : Fin D) : ℕ :=
  (coordMax Q hQ j - c j).toNat

theorem signFlip_coordMax_ge_center {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (j : Fin D) : c j ≤ coordMax Q hQ j := by
  have ⟨x, hx⟩ := hQ
  have h1 : x j ≤ coordMax Q hQ j := le_coordMax hQ hx j
  have h2 : (signFlip c (fun _ => true) x) j ≤ coordMax Q hQ j :=
    le_coordMax hQ (hs (fun _ => true) x hx) j
  simp only [signFlip, ↓reduceIte] at h2
  linarith

theorem signFlip_coordMin_eq {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (j : Fin D) :
    coordMin Q hQ j = 2 * c j - coordMax Q hQ j := by
  apply le_antisymm
  · obtain ⟨x, hx, hxmax⟩ := exists_mem_coordMax Q hQ j
    have hx' := hs (fun _ => true) x hx
    have hle := coordMin_le hQ hx' j
    simp only [signFlip, ↓reduceIte] at hle
    linarith
  · obtain ⟨y, hy, hymin⟩ := exists_mem_coordMin Q hQ j
    have hy' := hs (fun _ => true) y hy
    have hle := le_coordMax hQ hy' j
    simp only [signFlip, ↓reduceIte] at hle
    linarith

theorem signFlip_coordRadius_cast {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (j : Fin D) :
    (coordRadius Q hQ c j : ℤ) = coordMax Q hQ j - c j := by
  unfold coordRadius
  have := signFlip_coordMax_ge_center hQ hs j
  omega

theorem signFlip_coordExtent_eq {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (j : Fin D) :
    coordExtent Q hQ j = 2 * coordRadius Q hQ c j := by
  have h1 := coordExtent_cast Q hQ j
  have h2 := signFlip_coordMin_eq hQ hs j
  have h3 := signFlip_coordRadius_cast hQ hs j
  omega

theorem signFlip_abs_sub_le_coordRadius {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) {x : Fin D → ℤ} (hx : x ∈ Q) (j : Fin D) :
    |x j - c j| ≤ (coordRadius Q hQ c j : ℤ) := by
  rw [signFlip_coordRadius_cast hQ hs j, abs_le]
  have hmax := le_coordMax hQ hx j
  have hmin := coordMin_le hQ hx j
  rw [signFlip_coordMin_eq hQ hs j] at hmin
  constructor <;> linarith

/-- Key midpoint lemma: if `Q` is sign-flip symmetric about `c` and lattice-convex, then for every
coordinate `j`, both axis endpoints `c ± M_j e_j` and the centre `c` belong to `Q`. -/
theorem axis_endpoints_mem {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (hconv : LatticeConvex Q) (j : Fin D) :
    Function.update c j (c j + (coordRadius Q hQ c j : ℤ)) ∈ Q ∧
      Function.update c j (c j - (coordRadius Q hQ c j : ℤ)) ∈ Q ∧
      c ∈ Q := by
  obtain ⟨p, hp, hpmax⟩ := exists_mem_coordMax Q hQ j
  let p' : Fin D → ℤ := signFlip c (fun k => decide (k ≠ j)) p
  have hp' : p' ∈ Q := hs _ p hp
  have hrad := signFlip_coordRadius_cast hQ hs j
  let ePlus : Fin D → ℤ := Function.update c j (c j + (coordRadius Q hQ c j : ℤ))
  have hePlus_mid : toRat ePlus = ((1 : ℚ) / 2) • toRat p + ((1 : ℚ) / 2) • toRat p' := by
    funext k
    simp only [toRat, ePlus, p', signFlip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hInt : c k + (coordRadius Q hQ c k : ℤ) = p k := by linarith
      rw [hInt]; ring
    · simp only [Function.update_of_ne hk, ne_eq, hk, not_false_eq_true, decide_true, ↓reduceIte]
      push_cast; ring
  have hePlus : ePlus ∈ Q := by
    apply hconv
    rw [hePlus_mid]
    exact (convex_convexHull ℚ _)
      (subset_convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) ⟨p, hp, rfl⟩)
      (subset_convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) ⟨p', hp', rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  let eMinus : Fin D → ℤ := Function.update c j (c j - (coordRadius Q hQ c j : ℤ))
  have heMinus_eq : eMinus = signFlip c (fun _ => true) ePlus := by
    funext k
    simp only [eMinus, ePlus, signFlip, ↓reduceIte]
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [Function.update_of_ne hk]; ring
  have heMinus : eMinus ∈ Q := heMinus_eq ▸ hs (fun _ => true) ePlus hePlus
  have hc_mid : toRat c = ((1 : ℚ) / 2) • toRat ePlus + ((1 : ℚ) / 2) • toRat eMinus := by
    funext k
    simp only [toRat, ePlus, eMinus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [Function.update_of_ne hk]; ring
  have hc : c ∈ Q := by
    apply hconv
    rw [hc_mid]
    exact (convex_convexHull ℚ _)
      (subset_convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) ⟨ePlus, hePlus, rfl⟩)
      (subset_convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) ⟨eMinus, heMinus, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hePlus, heMinus, hc⟩

/-- Minimum coordinate radius `min_j M_j` across all `D > 0` coordinate directions. -/
def minCoordRadius (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (c : Fin D → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin D)).inf' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (coordRadius Q hQ c)

/-- Maximum coordinate radius `max_j M_j` across all `D > 0` coordinate directions. -/
def maxCoordRadius (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty) (c : Fin D → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin D)).sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (coordRadius Q hQ c)

theorem minCoordRadius_le (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty)
    (c : Fin D → ℤ) (j : Fin D) :
    minCoordRadius hD Q hQ c ≤ coordRadius Q hQ c j :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem exists_minCoordRadius (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty)
    (c : Fin D → ℤ) :
    ∃ j : Fin D, coordRadius Q hQ c j = minCoordRadius hD Q hQ c := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (coordRadius Q hQ c)
  exact ⟨j, hj.symm⟩

theorem le_maxCoordRadius (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty)
    (c : Fin D → ℤ) (j : Fin D) :
    coordRadius Q hQ c j ≤ maxCoordRadius hD Q hQ c :=
  Finset.le_sup' _ (Finset.mem_univ j)

theorem exists_maxCoordRadius (hD : 0 < D) (Q : Finset (Fin D → ℤ)) (hQ : Q.Nonempty)
    (c : Fin D → ℤ) :
    ∃ j : Fin D, coordRadius Q hQ c j = maxCoordRadius hD Q hQ c := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (coordRadius Q hQ c)
  exact ⟨j, hj.symm⟩

/-- Every `z ∈ ℤ^D` in the `ℓ_1`-cross-polytope of radius `minCoordRadius` around `c`
belongs to `Q` whenever `Q` is sign-flip symmetric about `c` and lattice-convex. -/
theorem crossPolytope_subset_of_signFlip_convex (hD : 0 < D) {Q : Finset (Fin D → ℤ)}
    (hQ : Q.Nonempty) {c : Fin D → ℤ} (hs : SignFlipSymm Q c) (hconv : LatticeConvex Q)
    {z : Fin D → ℤ} (hz : ∑ j : Fin D, |z j - c j| ≤ (minCoordRadius hD Q hQ c : ℤ)) :
    z ∈ Q := by
  have hc : c ∈ Q := (axis_endpoints_mem hQ hs hconv ⟨0, hD⟩).2.2
  by_cases hM0 : minCoordRadius hD Q hQ c = 0
  · rw [hM0, Nat.cast_zero] at hz
    have hzeq : z = c := by
      funext j
      have h0 : |z j - c j| ≤ 0 := by
        have hle := Finset.single_le_sum (f := fun k : Fin D => |z k - c k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have : z j - c j = 0 := abs_nonpos_iff.mp h0
      omega
    exact hzeq ▸ hc
  have hMpos : 0 < minCoordRadius hD Q hQ c := Nat.pos_of_ne_zero hM0
  let M : Fin D → ℕ := coordRadius Q hQ c
  have hMj_pos : ∀ j : Fin D, (0 : ℚ) < (M j : ℚ) := fun j => by
    exact_mod_cast lt_of_lt_of_le hMpos (minCoordRadius_le hD Q hQ c j)
  let w : Fin D → ℚ := fun j => (|z j - c j| : ℚ) / (M j : ℚ)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => div_nonneg (by positivity) (hMj_pos j).le
  have hw_sum_le : ∑ j : Fin D, w j ≤ 1 := by
    have hMmin_pos : (0 : ℚ) < (minCoordRadius hD Q hQ c : ℚ) := by exact_mod_cast hMpos
    calc ∑ j : Fin D, w j
        ≤ ∑ j : Fin D, (|z j - c j| : ℚ) / (minCoordRadius hD Q hQ c : ℚ) := by
          apply Finset.sum_le_sum
          intro j _
          exact div_le_div_of_nonneg_left (by positivity) hMmin_pos
            (by exact_mod_cast minCoordRadius_le hD Q hQ c j)
      _ = (∑ j : Fin D, (|z j - c j| : ℚ)) / (minCoordRadius hD Q hQ c : ℚ) := by
          rw [Finset.sum_div]
      _ ≤ (minCoordRadius hD Q hQ c : ℚ) / (minCoordRadius hD Q hQ c : ℚ) := by
          apply div_le_div_of_nonneg_right _ hMmin_pos.le
          exact_mod_cast hz
      _ = 1 := div_self hMmin_pos.ne'
  let s : Fin D → Fin D → ℤ := fun j =>
    if c j ≤ z j then Function.update c j (c j + (M j : ℤ))
    else Function.update c j (c j - (M j : ℤ))
  have hs_mem : ∀ j, s j ∈ Q := fun j => by
    have ha := axis_endpoints_mem hQ hs hconv j
    dsimp only [s, M]
    split_ifs
    · exact ha.1
    · exact ha.2.1
  let W : Option (Fin D) → ℚ := Option.elim' (1 - ∑ j : Fin D, w j) w
  let P : Option (Fin D) → Fin D → ℚ := Option.elim' (toRat c) (fun j => toRat (s j))
  have hW_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin D))), 0 ≤ W o := by
    intro o _
    cases o with
    | none => simp only [W, Option.elim'_none]; linarith
    | some j => exact hw_nonneg j
  have hW_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin D))), W o = 1 := by
    rw [Fintype.sum_option]
    simp [W]
  have hP_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin D))),
      P o ∈ convexHull ℚ (toRat '' (Q : Set (Fin D → ℤ))) := by
    intro o _
    cases o with
    | none => exact subset_convexHull ℚ _ ⟨c, hc, rfl⟩
    | some j => exact subset_convexHull ℚ _ ⟨s j, hs_mem j, rfl⟩
  have hcomb : ∑ o ∈ (Finset.univ : Finset (Option (Fin D))), W o • P o = toRat z := by
    funext k
    rw [Finset.sum_apply, Fintype.sum_option]
    simp only [W, P, Option.elim'_none, Option.elim'_some, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ j : Fin D, w j * toRat (s j) k =
        (∑ j : Fin D, w j) * toRat c k + ∑ j : Fin D, w j * (toRat (s j) k - toRat c k) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hdiag : ∑ j : Fin D, w j * (toRat (s j) k - toRat c k) = toRat z k - toRat c k := by
      rw [Finset.sum_eq_single k]
      · dsimp only [w, s, toRat]
        have hMk : (M k : ℚ) ≠ 0 := (hMj_pos k).ne'
        split_ifs with hcz
        · simp only [Function.update_self, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
          have hczQ : (c k : ℚ) ≤ (z k : ℚ) := by exact_mod_cast hcz
          have habs : |(z k : ℚ) - (c k : ℚ)| = (z k : ℚ) - (c k : ℚ) :=
            abs_of_nonneg (sub_nonneg.mpr hczQ)
          rw [habs, div_mul_cancel₀ _ hMk]
        · simp only [Function.update_self, Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left]
          have hczQ : (z k : ℚ) < (c k : ℚ) := by
            have : z k < c k := by omega
            exact_mod_cast this
          have habs : |(z k : ℚ) - (c k : ℚ)| = -((z k : ℚ) - (c k : ℚ)) :=
            abs_of_neg (sub_neg.mpr hczQ)
          rw [habs]
          field_simp [hMk]
      · intro j _ hjk
        dsimp only [s, toRat]
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hdiag]; ring
  apply hconv
  rw [← hcomb]
  exact (convex_convexHull ℚ _).sum_mem hW_nonneg hW_sum hP_mem

/-- Inscribed `ℓ_∞`-ball of radius `minCoordRadius / D` inside any sign-flip symmetric,
lattice-convex region `Q ⊆ ℤ^D` (`D ≥ 1`). -/
theorem ballFinset_subset_of_signFlip_convex (hD : 0 < D) {Q : Finset (Fin D → ℤ)}
    (hQ : Q.Nonempty) {c : Fin D → ℤ} (hs : SignFlipSymm Q c) (hconv : LatticeConvex Q) :
    ballFinset c (minCoordRadius hD Q hQ c / D) ⊆ Q := by
  intro z hz
  rw [mem_ballFinset_iff] at hz
  apply crossPolytope_subset_of_signFlip_convex hD hQ hs hconv
  calc ∑ j : Fin D, |z j - c j|
      ≤ ∑ _j : Fin D, ((minCoordRadius hD Q hQ c / D : ℕ) : ℤ) :=
        Finset.sum_le_sum fun j _ => hz j
    _ = (D : ℤ) * ((minCoordRadius hD Q hQ c / D : ℕ) : ℤ) := by simp
    _ ≤ (minCoordRadius hD Q hQ c : ℤ) := by
        exact_mod_cast Nat.mul_div_le (minCoordRadius hD Q hQ c) D

/-- Outer bounding cube `Q ⊆ ballFinset c (maxCoordRadius)` for sign-flip symmetric `Q`. -/
theorem subset_ballFinset_maxCoordRadius (hD : 0 < D) {Q : Finset (Fin D → ℤ)}
    (hQ : Q.Nonempty) {c : Fin D → ℤ} (hs : SignFlipSymm Q c) :
    Q ⊆ ballFinset c (maxCoordRadius hD Q hQ c) := by
  intro x hx
  rw [mem_ballFinset_iff]
  intro j
  exact (signFlip_abs_sub_le_coordRadius hQ hs hx j).trans
    (by exact_mod_cast le_maxCoordRadius hD Q hQ c j)

/-- **THEOREM 1 (Exact rational fatness from sign-flip symmetry + bounded extent ratio + lattice
convexity):** with `r = minCoordRadius / D` and `1 ≤ K`,
`ballFinset c r ⊆ Q` and `|Q| ≤ (2 K D - 1)^D · (2 r + 1)^D` in `ℚ` (and `IsFat` in `ℝ`). -/
theorem signFlip_balancedExtents_convex_isFatRat (hD : 0 < D) {K : ℚ} (hK : 1 ≤ K)
    {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (hbal : BalancedExtents K Q hQ) (hconv : LatticeConvex Q) :
    IsFatRat ((2 * K * (D : ℚ) - 1) ^ D) Q c (minCoordRadius hD Q hQ c / D) := by
  refine ⟨ballFinset_subset_of_signFlip_convex hD hQ hs hconv, ?_⟩
  set Mmin := minCoordRadius hD Q hQ c
  set Mmax := maxCoordRadius hD Q hQ c
  set r := Mmin / D
  have hcard : Q.card ≤ (2 * Mmax + 1) ^ D := by
    rw [← card_ballFinset c Mmax]
    exact Finset.card_le_card (subset_ballFinset_maxCoordRadius hD hQ hs)
  obtain ⟨i, hi⟩ := exists_maxCoordRadius hD Q hQ c
  obtain ⟨j, hj⟩ := exists_minCoordRadius hD Q hQ c
  have hratio : (Mmax : ℚ) ≤ K * (Mmin : ℚ) := by
    have hb := hbal i j
    rw [signFlip_coordExtent_eq hQ hs i, signFlip_coordExtent_eq hQ hs j, hi, hj] at hb
    push_cast at hb
    linarith
  have hdiv : Mmin ≤ D * r + (D - 1) := by
    have hrem : Mmin % D ≤ D - 1 := by have := Nat.mod_lt Mmin hD; omega
    have hdm := Nat.div_add_mod Mmin D
    dsimp only [r]
    omega
  have hdivQ : (Mmin : ℚ) ≤ (D : ℚ) * (r : ℚ) + ((D : ℚ) - 1) := by
    have h1 : (Mmin : ℚ) ≤ ((D * r + (D - 1) : ℕ) : ℚ) := by exact_mod_cast hdiv
    have hD1 : (1 : ℕ) ≤ D := hD
    have hsub : ((D - 1 : ℕ) : ℚ) = (D : ℚ) - 1 := Nat.cast_sub hD1
    push_cast at h1
    linarith
  have hDge1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hrnn : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  have hside : (2 * (Mmax : ℚ) + 1) ≤ (2 * K * (D : ℚ) - 1) * (2 * (r : ℚ) + 1) := by
    have h1 : 2 * (Mmax : ℚ) + 1 ≤ 2 * K * ((D : ℚ) * (r : ℚ) + (D : ℚ) - 1) + 1 := by
      nlinarith
    have hKD : 0 ≤ K * (D : ℚ) - 1 := by nlinarith
    nlinarith
  calc (Q.card : ℚ)
      ≤ ((2 * Mmax + 1 : ℕ) : ℚ) ^ D := by exact_mod_cast hcard
    _ = (2 * (Mmax : ℚ) + 1) ^ D := by push_cast; rfl
    _ ≤ ((2 * K * (D : ℚ) - 1) * (2 * (r : ℚ) + 1)) ^ D :=
        pow_le_pow_left₀ (by positivity) hside D
    _ = (2 * K * (D : ℚ) - 1) ^ D * ((2 * r + 1 : ℕ) : ℚ) ^ D := by
        rw [mul_pow]; push_cast; rfl

theorem signFlip_balancedExtents_convex_isFat (hD : 0 < D) {K : ℚ} (hK : 1 ≤ K)
    {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ}
    (hs : SignFlipSymm Q c) (hbal : BalancedExtents K Q hQ) (hconv : LatticeConvex Q) :
    IsFat (((2 * K * (D : ℚ) - 1) ^ D : ℚ) : ℝ) Q c (minCoordRadius hD Q hQ c / D) :=
  (signFlip_balancedExtents_convex_isFatRat hD hK hQ hs hbal hconv).toIsFat
/-- **THEOREM 2 (Exact `ℕ` fatness from hyperoctahedral symmetry `B_D` + lattice convexity):**
for every nonempty `Q ⊆ ℤ^D` (`D ≥ 1`) invariant under `B_D` about `c` and lattice-convex,
with `r = minCoordRadius / D`:
`ballFinset c r ⊆ Q` and `Q.card ≤ (2 * D - 1)^D * (2 * r + 1)^D` in `ℕ`. -/
theorem hyperoctahedral_convex_isFatNat (hD : 0 < D) {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty)
    {c : Fin D → ℤ} (hsym : HyperoctahedralSymm Q c) (hconv : LatticeConvex Q) :
    ballFinset c (minCoordRadius hD Q hQ c / D) ⊆ Q ∧
      Q.card ≤ (2 * D - 1) ^ D * (2 * (minCoordRadius hD Q hQ c / D) + 1) ^ D := by
  have hrat := signFlip_balancedExtents_convex_isFatRat hD (le_rfl : (1 : ℚ) ≤ 1) hQ
    hsym.signFlipSymm (permSymm_balancedExtents_one hQ hsym.permSymm) hconv
  refine ⟨hrat.1, ?_⟩
  have hq := hrat.2
  have hcast : ((2 * (1 : ℚ) * (D : ℚ) - 1) ^ D : ℚ) = (((2 * D - 1 : ℕ) ^ D : ℕ) : ℚ) := by
    have h1 : 1 ≤ 2 * D := by omega
    rw [Nat.cast_pow, Nat.cast_sub h1]
    push_cast; ring
  rw [hcast] at hq
  exact_mod_cast hq

theorem hyperoctahedral_convex_isFat (hD : 0 < D) {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty)
    {c : Fin D → ℤ} (hsym : HyperoctahedralSymm Q c) (hconv : LatticeConvex Q) :
    IsFat (((2 * D - 1 : ℕ) ^ D : ℕ) : ℝ) Q c (minCoordRadius hD Q hQ c / D) := by
  have hnat := hyperoctahedral_convex_isFatNat hD hQ hsym hconv
  exact ⟨hnat.1, by exact_mod_cast hnat.2⟩

/-- **Family theorem (sign-flip + balanced extents + lattice convexity ⇒ `UniformlyFat`):** -/
theorem signFlip_balancedExtents_convex_uniformlyFat (hD : 0 < D) {K : ℚ} (hK : 1 ≤ K)
    {Q : ℕ → Finset (Fin D → ℤ)} {c : ℕ → Fin D → ℤ}
    (h : ∀ᶠ n in atTop, ∃ hQ : (Q n).Nonempty,
      SignFlipSymm (Q n) (c n) ∧ BalancedExtents K (Q n) hQ ∧ LatticeConvex (Q n)) :
    ∃ r : ℕ → ℕ, UniformlyFat (((2 * K * (D : ℚ) - 1) ^ D : ℚ) : ℝ) Q c r := by
  let r : ℕ → ℕ := fun n =>
    if hQ : (Q n).Nonempty then minCoordRadius hD (Q n) hQ (c n) / D else 0
  refine ⟨r, ?_⟩
  filter_upwards [h] with n ⟨hQ, hs, hbal, hconv⟩
  simp only [r, hQ, ↓reduceDIte]
  exact signFlip_balancedExtents_convex_isFat hD hK hQ hs hbal hconv

/-- **Family theorem (`B_D`-symmetry + lattice convexity ⇒ `UniformlyFat ((2 * D - 1)^D)`):** -/
theorem hyperoctahedral_convex_uniformlyFat (hD : 0 < D)
    {Q : ℕ → Finset (Fin D → ℤ)} {c : ℕ → Fin D → ℤ}
    (h : ∀ᶠ n in atTop, (Q n).Nonempty ∧ HyperoctahedralSymm (Q n) (c n) ∧ LatticeConvex (Q n)) :
    ∃ r : ℕ → ℕ, UniformlyFat (((2 * D - 1 : ℕ) ^ D : ℕ) : ℝ) Q c r := by
  let r : ℕ → ℕ := fun n =>
    if hQ : (Q n).Nonempty then minCoordRadius hD (Q n) hQ (c n) / D else 0
  refine ⟨r, ?_⟩
  filter_upwards [h] with n ⟨hQ, hsym, hconv⟩
  simp only [r, hQ, ↓reduceDIte]
  exact hyperoctahedral_convex_isFat hD hQ hsym hconv

/-! ### Direct link to `Fat.lean` evacuation and `d = 3` -/

private theorem local_symm {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) : Local σ.symm := by
  intro x j
  have h := hσ (σ.symm x) j
  rw [Equiv.apply_symm_apply, ← abs_neg, neg_sub] at h
  exact h

private theorem local_iterate_displacement_le {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    (x : Fin D → ℤ) (t : ℕ) (j : Fin D) : |(σ^[t] x) j - x j| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hσ (σ^[t] x) j
    rcases abs_le.mp ih with ⟨hli, hri⟩
    rcases abs_le.mp hstep with ⟨hls, hrs⟩
    rw [abs_le]
    constructor <;> push_cast <;> linarith

private theorem perm_iterate_apply_symm {ι : Type*} (σ : Equiv.Perm ι) (t r : ℕ) (x : ι) :
    σ^[t] (σ.symm^[r] x) =
      if t ≤ r then σ.symm^[r - t] x else σ^[t - r] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h3
    · have hsub : r - t = (r - (t + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', Equiv.apply_symm_apply]
    · have hteq : t = r := by omega
      subst hteq; simp
    · omega
    · have hsub : t + 1 - r = (t - r) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']

/-- Back-and-forth lower bound (as in `Fat.lean`): evacuating a region containing `ballFinset x₀ r`
under `Local σ` takes at least `2 * r + 1` steps. -/
theorem local_evacuate_ball_time_ge {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r T : ℕ}
    (hball : ballFinset x₀ r ⊆ Q) (hevac : Evacuates σ Q T) :
    2 * r + 1 ≤ T := by
  let y : Fin D → ℤ := σ.symm^[r] x₀
  have hyBall : y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    exact fun j => local_iterate_displacement_le (local_symm hσ) x₀ r j
  obtain ⟨t, ht1, htT, hout⟩ := hevac y (hball hyBall)
  by_contra hlt
  have ht2r : t ≤ 2 * r := by omega
  have hstay : σ^[t] y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    dsimp only [y]
    rw [perm_iterate_apply_symm]
    split_ifs with htr
    · exact (local_iterate_displacement_le (local_symm hσ) x₀ (r - t) j).trans
        (by exact_mod_cast (by omega : r - t ≤ r))
    · exact (local_iterate_displacement_le hσ x₀ (t - r) j).trans
        (by exact_mod_cast (by omega : t - r ≤ r))
  exact hout (hball hstay)

/-- Exact single-scale volume-time bound in `ℕ` from `B_D`-symmetry + lattice convexity alone
(no cube, no `IsFat` assumption). -/
theorem blind_local_card_le_time_pow (hD : 0 < D) {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    {Q : Finset (Fin D → ℤ)} (hQ : Q.Nonempty) {c : Fin D → ℤ} {T : ℕ}
    (hevac : Evacuates σ Q T) (hsym : HyperoctahedralSymm Q c) (hconv : LatticeConvex Q) :
    Q.card ≤ (2 * D - 1) ^ D * T ^ D := by
  obtain ⟨hball, hcard⟩ := hyperoctahedral_convex_isFatNat hD hQ hsym hconv
  have hT := local_evacuate_ball_time_ge hσ hball hevac
  exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT D))

private lemma tendsto_const_div_log_nat (a : ℝ) :
    Tendsto (fun n : ℕ => a / Real.log (n : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := a)).mul
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- **End-to-end `3 ≤ d` with `UniformlyFat` replaced by `HyperoctahedralSymm ∧ LatticeConvex`:**
any family of local exchanges evacuating `B_{d+1}`-symmetric, lattice-convex regions `Q_n ⊆ ℤ^(d+1)`
with thrift `V_n * T_n = |Q_n|`, `|Q_n| ≍ n^3`, `V_n ≍ n^(9/4)` forces `3 ≤ d`. -/
theorem nine_fourths_hyperoctahedral_convex_dim_ge_three {d : ℕ} {cW CW cV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {c : ℕ → Fin (d + 1) → ℤ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hblind : ∀ᶠ n in atTop,
      (Q n).Nonempty ∧ HyperoctahedralSymm (Q n) (c n) ∧ LatticeConvex (Q n))
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ)) :
    3 ≤ d := by
  let β : ℝ := (((2 * (d + 1) - 1 : ℕ) ^ (d + 1) : ℕ) : ℝ)
  have hβpos : 0 < β := by
    have : 1 ≤ (2 * (d + 1) - 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp only [β]
    exact_mod_cast (by omega : 0 < (2 * (d + 1) - 1) ^ (d + 1))
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hEv : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
        (3 : ℝ) / 4 + Real.log (CW / cV) / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hloc, hevac, hblind, hthrift, hW, hV] with
      n hn hln hen ⟨hQn, hsym, hconv⟩ hth hWn hVn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hcardNat := blind_local_card_le_time_pow (Nat.succ_pos d) hln hQn hen hsym hconv
    have hcardR : ((Q n).card : ℝ) ≤ β * (T n : ℝ) ^ (d + 1) := by
      dsimp only [β]
      have : ((Q n).card : ℝ) ≤ ((((2 * (d + 1) - 1) ^ (d + 1) * T n ^ (d + 1) : ℕ)) : ℝ) := by
        exact_mod_cast hcardNat
      rw [Nat.cast_mul, Nat.cast_pow (T n)] at this
      exact this
    have hVpos : (0 : ℝ) < (V n : ℝ) :=
      lt_of_lt_of_le (mul_pos hcV (Real.rpow_pos_of_pos hn0 ((9 : ℝ) / 4))) hVn
    have hTpos : (0 : ℝ) < (T n : ℝ) := by
      have hQpos : (0 : ℝ) < ((Q n).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hcW (Real.rpow_pos_of_pos hn0 3)) hWn.1
      have hmul : (V n : ℝ) * (T n : ℝ) = ((Q n).card : ℝ) := by exact_mod_cast hth
      nlinarith
    -- Lower bound on log T_n / log n
    have hlo : (3 : ℝ) / ((d : ℝ) + 1) +
        (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
        Real.log (T n : ℝ) / Real.log (n : ℝ) := by
      have hvol : cW * (n : ℝ) ^ (3 : ℝ) ≤ β * (T n : ℝ) ^ (d + 1) := hWn.1.trans hcardR
      have hlog := Real.log_le_log (mul_pos hcW (Real.rpow_pos_of_pos hn0 3)) hvol
      rw [Real.log_mul hcW.ne' (Real.rpow_pos_of_pos hn0 3).ne', Real.log_rpow hn0,
        Real.log_mul hβpos.ne' (pow_pos hTpos (d + 1)).ne', Real.log_pow] at hlog
      push_cast at hlog
      rw [show (3 : ℝ) / ((d : ℝ) + 1) +
            (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
          (Real.log cW - Real.log β + 3 * Real.log (n : ℝ)) / (((d : ℝ) + 1) * Real.log (n : ℝ))
          by field_simp [hd1pos.ne', hlogn.ne']; ring,
        div_le_div_iff₀ (mul_pos hd1pos hlogn) hlogn]
      nlinarith
    -- Upper bound on log T_n / log n from thrift
    have hhi : Real.log (T n : ℝ) / Real.log (n : ℝ) ≤
        (3 : ℝ) / 4 + Real.log (CW / cV) / Real.log (n : ℝ) := by
      have hTle : (T n : ℝ) ≤ (CW / cV) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        have hmul : (V n : ℝ) * (T n : ℝ) = ((Q n).card : ℝ) := by exact_mod_cast hth
        rw [show (T n : ℝ) = ((Q n).card : ℝ) / (V n : ℝ) from
          (eq_div_iff hVpos.ne').mpr (by linarith)]
        have hpow : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [div_le_iff₀ hVpos]
        calc ((Q n).card : ℝ)
            ≤ CW * (n : ℝ) ^ (3 : ℝ) := hWn.2
          _ = (CW / cV) * (n : ℝ) ^ ((3 : ℝ) / 4) * (cV * (n : ℝ) ^ ((9 : ℝ) / 4)) := by
              rw [hpow]; field_simp [hcV.ne']
          _ ≤ (CW / cV) * (n : ℝ) ^ ((3 : ℝ) / 4) * (V n : ℝ) := by gcongr
      have hlog := Real.log_le_log hTpos hTle
      rw [Real.log_mul (div_pos hCW hcV).ne' (Real.rpow_pos_of_pos hn0 ((3 : ℝ) / 4)).ne',
        Real.log_rpow hn0] at hlog
      rw [show (3 : ℝ) / 4 + Real.log (CW / cV) / Real.log (n : ℝ) =
            (Real.log (CW / cV) + (3 : ℝ) / 4 * Real.log (n : ℝ)) / Real.log (n : ℝ)
            by field_simp [hlogn.ne']; ring]
      exact div_le_div_of_nonneg_right hlog hlogn.le
    exact hlo.trans hhi
  have hL : Tendsto (fun n : ℕ =>
      (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 ((3 : ℝ) / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        (3 : ℝ) / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          (3 : ℝ) / ((d : ℝ) + 1) + ((Real.log cW - Real.log β) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / ((d : ℝ) + 1))).add (tendsto_const_div_log_nat _)
  have hR : Tendsto (fun n : ℕ => (3 : ℝ) / 4 + Real.log (CW / cV) / Real.log (n : ℝ))
      atTop (𝓝 ((3 : ℝ) / 4)) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / 4)).add (tendsto_const_div_log_nat _)
  have hle : (3 : ℝ) / ((d : ℝ) + 1) ≤ 3 / 4 := le_of_tendsto_of_tendsto hL hR hEv
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by
    have := (div_le_iff₀ hd1pos).mp hle
    linarith
  exact_mod_cast hd3R

/-- **End-to-end exact `d = 3` from `HyperoctahedralSymm ∧ LatticeConvex` + radius-fast evacuation:**
if moreover `T_n ≤ C * M_n` (where `M_n = max_{x ∈ Q_n} ‖x - c_n‖_∞` is the region's own
coordinate radius — no inscribed ball mentioned), then `d = 3`. -/
theorem nine_fourths_hyperoctahedral_convex_dim_eq_three {d : ℕ} {cW CW cV CV C : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV) (hC : 0 < C)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {c : ℕ → Fin (d + 1) → ℤ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hblind : ∀ᶠ n in atTop,
      (Q n).Nonempty ∧ HyperoctahedralSymm (Q n) (c n) ∧ LatticeConvex (Q n))
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4))
    (hfast : ∀ᶠ n : ℕ in atTop, ∀ hQ : (Q n).Nonempty,
      (T n : ℝ) ≤ C * ((maxCoordRadius (Nat.succ_pos d) (Q n) hQ (c n) : ℕ) : ℝ)) :
    d = 3 := by
  have hdge : 3 ≤ d :=
    nine_fourths_hyperoctahedral_convex_dim_ge_three hcW hCW hcV hloc hevac hblind hthrift hW
      (hV.mono fun _ h => h.1)
  let D : ℕ := d + 1
  have hDpos : 0 < D := Nat.succ_pos d
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
    linarith
  let K : ℝ := (C * (2 * (D : ℝ) - 1)) ^ D * CW
  have hKpos : 0 < K := mul_pos (pow_pos (mul_pos hC h2Dpos) D) hCW
  have hCDnn : 0 ≤ (C * (2 * (D : ℝ) - 1)) ^ D := pow_nonneg (mul_pos hC h2Dpos).le D
  have hEv : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) / 4 + Real.log (cW / CV) / Real.log (n : ℝ) ≤
        (3 : ℝ) / ((d : ℝ) + 1) + Real.log K / (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hblind, hthrift, hW, hV, hfast] with
      n hn ⟨hQn, hsym, hconv⟩ hth hWn hVn hfn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hVpos : (0 : ℝ) < (V n : ℝ) :=
      lt_of_lt_of_le (mul_pos hcV (Real.rpow_pos_of_pos hn0 ((9 : ℝ) / 4))) hVn.1
    have hTpos : (0 : ℝ) < (T n : ℝ) := by
      have hQpos : (0 : ℝ) < ((Q n).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hcW (Real.rpow_pos_of_pos hn0 3)) hWn.1
      have hmul : (V n : ℝ) * (T n : ℝ) = ((Q n).card : ℝ) := by exact_mod_cast hth
      nlinarith
    -- Lower bound on log T_n / log n from thrift
    have hlo : (3 : ℝ) / 4 + Real.log (cW / CV) / Real.log (n : ℝ) ≤
        Real.log (T n : ℝ) / Real.log (n : ℝ) := by
      have hTge : (cW / CV) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (T n : ℝ) := by
        have hmul : (V n : ℝ) * (T n : ℝ) = ((Q n).card : ℝ) := by exact_mod_cast hth
        rw [show (T n : ℝ) = ((Q n).card : ℝ) / (V n : ℝ) from
          (eq_div_iff hVpos.ne').mpr (by linarith)]
        have hpow : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [le_div_iff₀ hVpos]
        calc (cW / CV) * (n : ℝ) ^ ((3 : ℝ) / 4) * (V n : ℝ)
            ≤ (cW / CV) * (n : ℝ) ^ ((3 : ℝ) / 4) * (CV * (n : ℝ) ^ ((9 : ℝ) / 4)) := by
              gcongr; exact hVn.2
          _ = cW * (n : ℝ) ^ (3 : ℝ) := by
              rw [hpow]; field_simp [hCV.ne']
          _ ≤ ((Q n).card : ℝ) := hWn.1
      have hlog := Real.log_le_log (mul_pos (div_pos hcW hCV)
        (Real.rpow_pos_of_pos hn0 ((3 : ℝ) / 4))) hTge
      rw [Real.log_mul (div_pos hcW hCV).ne' (Real.rpow_pos_of_pos hn0 ((3 : ℝ) / 4)).ne',
        Real.log_rpow hn0] at hlog
      rw [show (3 : ℝ) / 4 + Real.log (cW / CV) / Real.log (n : ℝ) =
            (Real.log (cW / CV) + (3 : ℝ) / 4 * Real.log (n : ℝ)) / Real.log (n : ℝ)
            by field_simp [hlogn.ne']; ring]
      exact div_le_div_of_nonneg_right hlog hlogn.le
    -- Upper bound on log T_n / log n from inscribed ball + T_n ≤ C * M_n
    have hhi : Real.log (T n : ℝ) / Real.log (n : ℝ) ≤
        (3 : ℝ) / ((d : ℝ) + 1) + Real.log K / (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
      let Mmin := minCoordRadius hDpos (Q n) hQn (c n)
      let Mmax := maxCoordRadius hDpos (Q n) hQn (c n)
      let r := Mmin / D
      have hMeq : Mmax = Mmin := by
        obtain ⟨i, hi⟩ := exists_maxCoordRadius hDpos (Q n) hQn (c n)
        obtain ⟨j, hj⟩ := exists_minCoordRadius hDpos (Q n) hQn (c n)
        have heq := permSymm_coordExtent_eq hQn hsym.permSymm i j
        rw [signFlip_coordExtent_eq hQn hsym.signFlipSymm i,
          signFlip_coordExtent_eq hQn hsym.signFlipSymm j, hi, hj] at heq
        omega
      have hMle : Mmax ≤ (2 * D - 1) * (2 * r + 1) := by
        have hrem : Mmin % D ≤ D - 1 := by have := Nat.mod_lt Mmin hDpos; omega
        have hdm := Nat.div_add_mod Mmin D
        have hstep : Mmin ≤ D * r + (D - 1) := by dsimp only [r]; omega
        have hmul : D * r + (D - 1) ≤ (2 * D - 1) * (2 * r + 1) := by
          have h1 : 1 ≤ D := hDpos
          have h2 : 1 ≤ 2 * D := by omega
          zify [h1, h2]
          nlinarith
        omega
      have hTle : (T n : ℝ) ≤ (C * (2 * (D : ℝ) - 1)) * ((2 * r + 1 : ℕ) : ℝ) := by
        have h1 : (T n : ℝ) ≤ C * (Mmax : ℝ) := hfn hQn
        have h2 : (Mmax : ℝ) ≤ (2 * (D : ℝ) - 1) * ((2 * r + 1 : ℕ) : ℝ) := by
          have hcast : ((2 * D - 1 : ℕ) : ℝ) = 2 * (D : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * D)]; push_cast; ring
          rw [← hcast]
          exact_mod_cast hMle
        calc (T n : ℝ) ≤ C * (Mmax : ℝ) := h1
          _ ≤ C * ((2 * (D : ℝ) - 1) * ((2 * r + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 hC.le
          _ = (C * (2 * (D : ℝ) - 1)) * ((2 * r + 1 : ℕ) : ℝ) := by ring
      have hball := (hyperoctahedral_convex_isFatNat hDpos hQn hsym hconv).1
      have hballCard : ((2 * r + 1 : ℕ) : ℝ) ^ D ≤ ((Q n).card : ℝ) := by
        have : (2 * r + 1) ^ D ≤ (Q n).card := by
          rw [← card_ballFinset (c n) r]
          exact Finset.card_le_card hball
        exact_mod_cast this
      have hTpow : (T n : ℝ) ^ D ≤ K * (n : ℝ) ^ (3 : ℝ) := by
        calc (T n : ℝ) ^ D
            ≤ ((C * (2 * (D : ℝ) - 1)) * ((2 * r + 1 : ℕ) : ℝ)) ^ D :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hTle D
          _ = (C * (2 * (D : ℝ) - 1)) ^ D * ((2 * r + 1 : ℕ) : ℝ) ^ D := mul_pow _ _ D
          _ ≤ (C * (2 * (D : ℝ) - 1)) ^ D * ((Q n).card : ℝ) :=
              mul_le_mul_of_nonneg_left hballCard hCDnn
          _ ≤ (C * (2 * (D : ℝ) - 1)) ^ D * (CW * (n : ℝ) ^ (3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hWn.2 hCDnn
          _ = K * (n : ℝ) ^ (3 : ℝ) := by dsimp only [K]; ring
      have hlog := Real.log_le_log (pow_pos hTpos D) hTpow
      rw [Real.log_pow, Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hn0 3).ne',
        Real.log_rpow hn0] at hlog
      have hDcast : (D : ℝ) = (d : ℝ) + 1 := by simp [D]
      rw [hDcast] at hlog
      rw [show (3 : ℝ) / ((d : ℝ) + 1) + Real.log K / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
            (Real.log K + 3 * Real.log (n : ℝ)) / (((d : ℝ) + 1) * Real.log (n : ℝ))
            by field_simp [hd1pos.ne', hlogn.ne']; ring,
        div_le_div_iff₀ hlogn (mul_pos hd1pos hlogn)]
      nlinarith
    exact hlo.trans hhi
  have hL : Tendsto (fun n : ℕ => (3 : ℝ) / 4 + Real.log (cW / CV) / Real.log (n : ℝ))
      atTop (𝓝 ((3 : ℝ) / 4)) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / 4)).add (tendsto_const_div_log_nat _)
  have hR : Tendsto (fun n : ℕ =>
      (3 : ℝ) / ((d : ℝ) + 1) + Real.log K / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 ((3 : ℝ) / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        (3 : ℝ) / ((d : ℝ) + 1) + Real.log K / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          (3 : ℝ) / ((d : ℝ) + 1) + (Real.log K / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / ((d : ℝ) + 1))).add (tendsto_const_div_log_nat _)
  have hle : (3 : ℝ) / 4 ≤ (3 : ℝ) / ((d : ℝ) + 1) := le_of_tendsto_of_tendsto hL hR hEv
  have hd3R : (d : ℝ) ≤ 3 := by
    have := (le_div_iff₀ hd1pos).mp hle
    linarith
  have hdle : d ≤ 3 := by exact_mod_cast hd3R
  omega

/-! ### Helper: unbounded cardinality with forced `r_n = 0` refutes `UniformlyFat` -/

theorem not_uniformlyFat_of_radius_zero {D : ℕ} {Q : ℕ → Finset (Fin D → ℤ)}
    (hr0 : ∀ᶠ n in atTop, ∀ x₀ r, ballFinset x₀ r ⊆ Q n → r = 0)
    (hgrow : ∀ B : ℕ, ∀ᶠ n in atTop, B < (Q n).card) :
    ∀ (β : ℝ) (x : ℕ → Fin D → ℤ) (r : ℕ → ℕ), ¬ UniformlyFat β Q x r := by
  intro β x r hfat
  obtain ⟨B, hB⟩ := exists_nat_gt β
  obtain ⟨n, hfn, hrn, hcard⟩ := (hfat.and (hr0.and (hgrow B))).exists
  have hrzero : r n = 0 := hrn (x n) (r n) hfn.1
  have hle := hfn.2
  rw [hrzero] at hle
  simp only [mul_zero, zero_add, Nat.cast_one, one_pow, mul_one] at hle
  have hBcard : (B : ℝ) < ((Q n).card : ℝ) := by exact_mod_cast hcard
  linarith

/-! ### Counterexample 1: Hollow Shell `{x ∈ ℤ^D : ‖x‖_∞ = n}`
Refutes: `(a)` hyperoctahedral symmetry `B_D` alone (and equal extents). -/

/-- Hollow `ℓ_∞`-shell of radius `n` (`n ≥ 1`): `B_∞(0, n) \ B_∞(0, n - 1)`. -/
def hollowShell (D n : ℕ) : Finset (Fin D → ℤ) :=
  ballFinset 0 n \ ballFinset 0 (n - 1)

theorem mem_hollowShell_iff {D n : ℕ} (hn : 1 ≤ n) {x : Fin D → ℤ} :
    x ∈ hollowShell D n ↔ (∀ j, |x j| ≤ (n : ℤ)) ∧ ∃ j, |x j| = (n : ℤ) := by
  simp only [hollowShell, Finset.mem_sdiff, mem_ballFinset_iff, Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨hle, hnot⟩
    refine ⟨hle, ?_⟩
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, by have := hle j; omega⟩
  · rintro ⟨hle, j, hj⟩
    refine ⟨hle, fun h => ?_⟩
    have := h j
    omega

theorem hollowShell_nonempty {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    (hollowShell D n).Nonempty := by
  refine ⟨Function.update 0 ⟨0, hD⟩ (n : ℤ), (mem_hollowShell_iff hn).mpr ⟨fun j => ?_, ⟨0, hD⟩, ?_⟩⟩
  · by_cases hj : j = ⟨0, hD⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  · simp

theorem hollowShell_hyperoctahedralSymm {D n : ℕ} (hn : 1 ≤ n) :
    HyperoctahedralSymm (hollowShell D n) 0 := by
  intro π ε x hx
  rw [mem_hollowShell_iff hn] at hx ⊢
  have habs : ∀ j, |hyperoctAction 0 π ε x j| = |x (π j)| := fun j => by
    simp only [hyperoctAction, signFlip, permCoord, Pi.zero_apply, mul_zero, zero_sub, zero_add,
      sub_zero]
    split_ifs
    · exact abs_neg _
    · rfl
  refine ⟨fun j => by rw [habs]; exact hx.1 (π j), ?_⟩
  obtain ⟨k, hk⟩ := hx.2
  exact ⟨π.symm k, by rw [habs, Equiv.apply_symm_apply, hk]⟩

theorem hollowShell_balancedExtents {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    BalancedExtents 1 (hollowShell D n) (hollowShell_nonempty hD hn) :=
  permSymm_balancedExtents_one _ (hollowShell_hyperoctahedralSymm hn).permSymm

theorem hollowShell_card {D n : ℕ} (hn : 1 ≤ n) :
    (hollowShell D n).card = (2 * n + 1) ^ D - (2 * (n - 1) + 1) ^ D := by
  have hsub : ballFinset (0 : Fin D → ℤ) (n - 1) ⊆ ballFinset 0 n := by
    intro x hx
    rw [mem_ballFinset_iff] at hx ⊢
    intro j
    exact (hx j).trans (by omega)
  rw [hollowShell, Finset.card_sdiff_of_subset hsub, card_ballFinset, card_ballFinset]

theorem hollowShell_card_ge {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n) :
    2 * n + 1 ≤ (hollowShell D n).card := by
  let i0 : Fin D := ⟨0, by omega⟩
  let i1 : Fin D := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let f : ℤ → Fin D → ℤ := fun t => Function.update (Function.update 0 i0 (n : ℤ)) i1 t
  have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image f ⊆ hollowShell D n := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at ht
    rw [mem_hollowShell_iff hn]
    refine ⟨fun j => ?_, i0, ?_⟩
    · by_cases hj1 : j = i1
      · subst hj1; simp [f, abs_le]; exact ht
      · by_cases hj0 : j = i0
        · subst hj0; simp [f, Function.update_of_ne hi01]
        · simp [f, Function.update_of_ne hj1, Function.update_of_ne hj0]
    · simp [f, Function.update_of_ne hi01]
  have hinj : Function.Injective f := by
    intro t₁ t₂ h
    have := congrFun h i1
    simpa [f] using this
  have hcard : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image f).card = 2 * n + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem hollowShell_ball_radius_zero {D n : ℕ} (hn : 1 ≤ n) {x₀ : Fin D → ℤ} {r : ℕ}
    (hsub : ballFinset x₀ r ⊆ hollowShell D n) : r = 0 := by
  by_contra hr
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  have hx0 : x₀ ∈ hollowShell D n := hsub (self_mem_ballFinset x₀ r)
  obtain ⟨_, j, hj⟩ := (mem_hollowShell_iff hn).mp hx0
  let s : ℤ := if 0 ≤ x₀ j then 1 else -1
  let z : Fin D → ℤ := Function.update x₀ j (x₀ j + s)
  have hzBall : z ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp only [z, Function.update_self, add_sub_cancel_left]
      have : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      omega
    · simp [z, Function.update_of_ne hkj]
  have hzShell := ((mem_hollowShell_iff hn).mp (hsub hzBall)).1 j
  simp only [z, Function.update_self] at hzShell
  dsimp only [s] at hzShell
  split_ifs at hzShell with hpos
  · rw [abs_of_nonneg hpos] at hj
    rw [abs_of_nonneg (by omega)] at hzShell
    omega
  · rw [abs_of_neg (by omega)] at hj
    rw [abs_of_neg (by omega)] at hzShell
    omega

/-- **REFUTATION 1 (Hollow shell):** `HyperoctahedralSymm` (and equal extents) alone does NOT
imply `UniformlyFat` for any `β` in any dimension `D ≥ 2`. -/
theorem hollowShell_not_uniformlyFat {D : ℕ} (hD : 2 ≤ D) :
    ∀ (β : ℝ) (x : ℕ → Fin D → ℤ) (r : ℕ → ℕ), ¬ UniformlyFat β (hollowShell D) x r := by
  apply not_uniformlyFat_of_radius_zero
  · filter_upwards [eventually_ge_atTop 1] with n hn x₀ r hsub
    exact hollowShell_ball_radius_zero hn hsub
  · intro B
    filter_upwards [eventually_ge_atTop (B + 1)] with n hn
    have := hollowShell_card_ge hD (by omega : 1 ≤ n)
    omega

end Core
#print axioms Unification.RecordDimension.Blind.hyperoctahedral_convex_uniformlyFat
#print axioms Unification.RecordDimension.Blind.nine_fourths_hyperoctahedral_convex_dim_ge_three
#print axioms Unification.RecordDimension.Blind.nine_fourths_hyperoctahedral_convex_dim_eq_three
#print axioms Unification.RecordDimension.Blind.hollowShell_not_uniformlyFat
end
end Unification.RecordDimension.Blind
