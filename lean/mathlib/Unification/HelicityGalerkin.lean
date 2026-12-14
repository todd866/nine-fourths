import Unification.Triads
import Unification.BracketClassification
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Energy and Helicity in a Spectral Galerkin Truncation of Euler on a 3D Record Domain

This module continues `Unification/Triads.lean`. There, a finite Fourier truncation
`T : Truncation` (a finite set of wavevectors of the record domain `T³`, closed under
negation) carries the Leray-projected quadratic law `navierQuad T` and its trilinear form
`triForm T`. Here the truncated Euler dynamics `∂ₜ u = -navierQuad T u u` is treated as an
ordinary differential equation on the mode space, and its quadratic invariants are proved.

* **Energy.** The kinetic energy `kineticEnergy T u = ∑_k ∑_j |û(k)_j|²` is positive definite
  and is conserved along every solution (`kinetic_energy_conserved`). The reason is the
  triad antisymmetry already proved in `Triads`: each ordered closed triad `(p, q, r)` and
  the same triad with its two coupled modes exchanged contribute `i (q · û(p)) (û(q) · û(r))`
  and its negative, because `r = -p - q` and `p · û(p) = 0` (`triad_term_antisymm`).
* **Helicity.** The helicity `helicity T u = ∑_k conj(û(k)) · (i k × û(k))`, the Fourier form
  of `⟨u, curl u⟩`, is real-valued on every field and is conserved along every solution
  (`helicity_conserved`). Its triad antisymmetry is a different identity, and it is proved here
  per triad: the helicity transferred through the six orderings of one unordered triad sums to
  zero (`triad_helicity_antisymm`, `triadHel_six_eq_zero`), by the triple-product identity
  `∑cyc (w · x)(v · (y × z)) = (x · (y × z))(w · v)` (`triple_product`). No two orderings
  cancel on their own; the cancellation is over the whole triad.
* **Indefiniteness.** Energy is positive definite, helicity is not: on any truncation that keeps
  the mode `(0,0,1)`, two explicit solenoidal real Beltrami fields `uPos`, `uNeg` with
  `curl uPos = uPos` and `curl uNeg = -uNeg` have the same positive kinetic energy and
  `H(uPos) = E(uPos)`, `H(uNeg) = -E(uNeg)` (`helicity_indefinite`).
* **Planar contrast.** On a planar record domain (all retained wavevectors in a plane) and a
  planar field, helicity vanishes identically (`planar_helicity_eq_zero`) while the enstrophy
  `enstrophy T u = kineticEnergy T (curl u)` is conserved (`planar_enstrophy_conserved`).
  It is nonnegative always and positive definite as soon as no retained wavevector is zero
  (`enstrophy_eq_zero_iff`). With the zero mode kept, a constant flow has zero enstrophy.

Reading (not proved here): with a 3D record domain the second quadratic invariant is
indefinite, so unlike enstrophy on a planar record it supplies no sign-definite control that
could throttle a cascade (see `CasimirNoAnomaly` for the sign-definite Casimir case).

Bridges:
- Moffatt 1969, J. Fluid Mech. 35, 117–129, doi 10.1017/S0022112069000991 (helicity as the
  linking of vortex lines);
- Arnold 1974, the asymptotic Hopf invariant, doi 10.1007/978-3-642-31031-7_32;
- Kraichnan 1973 (helical turbulence).

The sign of the quadratic term is the convention of `Triads.navierQuad`; the usual Euler
advection term differs from it by an overall sign, which a conservation law does not see.
-/

namespace Unification.HelicityGalerkin

open Unification.Triads Finset
open scoped BigOperators

/-! ### The cross product on `ℂ³` and the triple-product identity -/

/-- Cross product `x × y` of two vectors of `ℂ³`. -/
@[deprecated Unification.BracketClassification.cross3 +typeChanged (since := "2026-12-13")]
abbrev cross3 (x y : Vec3C) : Vec3C :=
  BracketClassification.cross3 x y

@[simp] lemma cross3_apply_zero (x y : Vec3C) :
    BracketClassification.cross3 x y 0 = x 1 * y 2 - x 2 * y 1 :=
  BracketClassification.cross3_apply_zero x y
@[simp] lemma cross3_apply_one (x y : Vec3C) :
    BracketClassification.cross3 x y 1 = x 2 * y 0 - x 0 * y 2 :=
  BracketClassification.cross3_apply_one x y
@[simp] lemma cross3_apply_two (x y : Vec3C) :
    BracketClassification.cross3 x y 2 = x 0 * y 1 - x 1 * y 0 :=
  BracketClassification.cross3_apply_two x y

lemma cross3_antisymm (x y : Vec3C) :
    BracketClassification.cross3 x y = -BracketClassification.cross3 y x :=
  BracketClassification.cross3_antisymm x y

lemma cross3_self (x : Vec3C) : BracketClassification.cross3 x x = 0 :=
  BracketClassification.cross3_self x

lemma cross3_zero_right (x : Vec3C) : BracketClassification.cross3 x 0 = 0 :=
  BracketClassification.cross3_zero_right x

lemma cross3_add_left (x x' y : Vec3C) :
    BracketClassification.cross3 (x + x') y =
      BracketClassification.cross3 x y + BracketClassification.cross3 x' y :=
  BracketClassification.cross3_add_left x x' y

lemma cross3_neg_left (x y : Vec3C) :
    BracketClassification.cross3 (-x) y = -BracketClassification.cross3 x y :=
  BracketClassification.cross3_neg_left x y

lemma cross3_neg_right (x y : Vec3C) :
    BracketClassification.cross3 x (-y) = -BracketClassification.cross3 x y :=
  BracketClassification.cross3_neg_right x y

lemma cross3_smul_right (c : ℂ) (x y : Vec3C) :
    BracketClassification.cross3 x (c • y) = c • BracketClassification.cross3 x y :=
  BracketClassification.cross3_smul_right c x y

lemma cross3_vecConj (x y : Vec3C) :
    BracketClassification.cross3 (vecConj x) (vecConj y) =
      vecConj (BracketClassification.cross3 x y) := by
  funext j
  fin_cases j <;> simp [vecConj, map_mul, map_sub]

lemma cross3_add_right (x y y' : Vec3C) :
    BracketClassification.cross3 x (y + y') =
      BracketClassification.cross3 x y + BracketClassification.cross3 x y' :=
  BracketClassification.cross3_add_right x y y'

lemma cross3_sum_right {ι : Type*} (s : Finset ι) (x : Vec3C) (f : ι → Vec3C) :
    BracketClassification.cross3 x (∑ i ∈ s, f i) =
      ∑ i ∈ s, BracketClassification.cross3 x (f i) :=
  BracketClassification.cross3_sum_right s x f

lemma cDot_neg_right (u v : Vec3C) : cDot u (-v) = -cDot u v := by
  simp [cDot, Finset.sum_neg_distrib]

lemma cDot_neg_left (u v : Vec3C) : cDot (-u) v = -cDot u v := by
  simp [cDot, Finset.sum_neg_distrib]

/-- A wavevector read as a vector of `ℂ³`. -/
def toC (k : WaveVec) : Vec3C := fun j => (k j : ℂ)

lemma kDot_eq_cDot (k : WaveVec) (v : Vec3C) : kDot k v = cDot (toC k) v := rfl

lemma toC_add (p q : WaveVec) : toC (p + q) = toC p + toC q := by
  funext j
  simp [toC, Int.cast_add]

lemma toC_neg (k : WaveVec) : toC (-k) = -toC k := by
  funext j
  simp [toC, Int.cast_neg]

lemma toC_zero : toC 0 = 0 := by
  funext j
  simp [toC]

@[simp] lemma conj_toC (k : WaveVec) (j : Fin 3) : starRingEnd ℂ (toC k j) = toC k j := by
  have h : (toC k j : ℂ) = ((k j : ℝ) : ℂ) := rfl
  rw [h]
  exact Complex.conj_ofReal _

lemma vecConj_toC (k : WaveVec) : vecConj (toC k) = toC k := by
  funext j
  simp [vecConj]

/-- A wavevector equals its own negative only if it is zero. -/
lemma waveVec_neg_eq_self_iff {k : WaveVec} : -k = k ↔ k = 0 := by
  constructor
  · intro h
    funext j
    have hj : k j = -k j := (congrFun h j).symm
    show k j = (0 : ℤ)
    linarith
  · rintro rfl
    rw [neg_zero]

/-- `x · (w × y) = -w · (x × y)`: the cross product is antisymmetric under the pairing. -/
lemma cDot_cross3_antisymm (x w y : Vec3C) :
    cDot x (BracketClassification.cross3 w y) = -cDot w (BracketClassification.cross3 x y) := by
  simp only [cDot, cross3_apply_zero, cross3_apply_one, cross3_apply_two, Fin.sum_univ_three]
  ring

/-- The triple-product identity: for any seven vectors of `ℂ³`,
`(w · x)(v · (y × z)) + (w · y)(v · (z × x)) + (w · z)(v · (x × y)) = (x · (y × z))(w · v)`. -/
lemma triple_product (w v x y z : Vec3C) :
    cDot w x * cDot v (BracketClassification.cross3 y z) +
        cDot w y * cDot v (BracketClassification.cross3 z x) +
        cDot w z * cDot v (BracketClassification.cross3 x y) =
      cDot x (BracketClassification.cross3 y z) * cDot w v := by
  simp only [cDot, cross3_apply_zero, cross3_apply_one, cross3_apply_two, Fin.sum_univ_three]
  ring

/-! ### The complex `L²` pairing and the curl -/

/-- The `L²` pairing of two truncated fields: `∑_k ∑_j conj(û(k)_j) v̂(k)_j`. -/
def iP (T : Truncation) (a b : ModeField T) : ℂ :=
  ∑ k : T.K, ∑ j : Fin 3, starRingEnd ℂ (a k j) * (b k j)

lemma iP_eq_cDot (T : Truncation) (a b : ModeField T) :
    iP T a b = ∑ k : T.K, cDot (vecConj (a k)) (b k) := by
  unfold iP cDot vecConj
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => rfl

lemma iP_conj_symm (T : Truncation) (a b : ModeField T) :
    starRingEnd ℂ (iP T a b) = iP T b a := by
  unfold iP
  simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]

lemma iP_neg_right (T : Truncation) (a b : ModeField T) : iP T a (-b) = -iP T a b := by
  unfold iP
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma iP_neg_left (T : Truncation) (a b : ModeField T) : iP T (-a) b = -iP T a b := by
  unfold iP
  simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma iP_navierQuad (T : Truncation) (a b c : ModeField T) :
    iP T (navierQuad T a b) c = starRingEnd ℂ (triForm T a b c) := by
  rw [iP_eq_cDot]
  unfold triForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_cDot, vecConj_vecConj, cDot_comm]

/-- The curl of a mode amplitude: `i k × v`. -/
def curlMode (k : WaveVec) (v : Vec3C) : Vec3C := Complex.I • BracketClassification.cross3 (toC k) v

/-- The curl of a truncated field, mode by mode (it stays inside the truncation). -/
def curlU (T : Truncation) (u : ModeField T) : ModeField T := fun k => curlMode k.1 (u k)

lemma kDot_curlMode (k : WaveVec) (v : Vec3C) : kDot k (curlMode k v) = 0 := by
  simp only [curlMode, kDot_eq_cDot, cDot, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

lemma curlU_incomp (T : Truncation) (u : ModeField T) : IsIncomp T (curlU T u) :=
  fun k => kDot_curlMode k.1 (u k)

/-- Conjugating both arguments conjugates the cross product; a real wavevector is unchanged. -/
lemma cross3_toC_vecConj (k : WaveVec) (v : Vec3C) :
    BracketClassification.cross3 (toC k) (vecConj v) =
      vecConj (BracketClassification.cross3 (toC k) v) := by
  funext j
  fin_cases j <;> simp [BracketClassification.cross3, vecConj, map_mul, map_sub, conj_toC]

lemma curlMode_neg_conj (k : WaveVec) (v : Vec3C) :
    curlMode (-k) (vecConj v) = vecConj (curlMode k v) := by
  unfold curlMode
  rw [toC_neg, cross3_neg_left, cross3_toC_vecConj, vecConj_smul, Complex.conj_I, smul_neg,
    neg_smul]

lemma curlU_real (T : Truncation) {u : ModeField T} (hu : IsReal T u) : IsReal T (curlU T u) := by
  intro k
  show curlMode (T.neg k).1 (u (T.neg k)) = vecConj (curlMode k.1 (u k))
  rw [Truncation.neg_val, hu k, curlMode_neg_conj]

lemma curlU_neg (T : Truncation) (u : ModeField T) : curlU T (-u) = -curlU T u := by
  funext k j
  simp [curlU, curlMode, cross3_neg_right]

/-- The Leray projection does not change the curl of a mode, because `k × k = 0`. -/
lemma cross3_leray (k : WaveVec) (v : Vec3C) :
    BracketClassification.cross3 (toC k) (leray k v) = BracketClassification.cross3 (toC k) v := by
  have e0 : BracketClassification.cross3 (toC k) (leray k v) 0 =
      BracketClassification.cross3 (toC k) v 0 := by
    simp only [leray, toC, cross3_apply_zero]
    ring
  have e1 : BracketClassification.cross3 (toC k) (leray k v) 1 =
      BracketClassification.cross3 (toC k) v 1 := by
    simp only [leray, toC, cross3_apply_one]
    ring
  have e2 : BracketClassification.cross3 (toC k) (leray k v) 2 =
      BracketClassification.cross3 (toC k) v 2 := by
    simp only [leray, toC, cross3_apply_two]
    ring
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- The curl is symmetric for the bilinear pairing: `⟨curl a, b⟩ = ⟨a, curl b⟩`. -/
lemma iP_curl_symm (T : Truncation) (a b : ModeField T) :
    iP T (curlU T a) b = iP T a (curlU T b) := by
  unfold iP curlU curlMode
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
    Fin.sum_univ_three, map_mul, map_sub, conj_toC, Complex.conj_I]
  ring

/-! ### Per-triad antisymmetry of the helicity transfer -/

/-- **Per-triad helicity antisymmetry.** For wavevectors `x + y + z = 0` and any amplitudes
`A, B, C`, the helicity `(z · (B × C))(y · A)` transferred through an ordered triad sums to
zero over the six orderings of the triad. -/
theorem triad_helicity_antisymm (x y z A B C : Vec3C) (hsum : x + y + z = 0) :
    cDot y A * cDot z (BracketClassification.cross3 B C) +
        cDot x B * cDot z (BracketClassification.cross3 A C) +
        cDot z B * cDot x (BracketClassification.cross3 C A) +
        cDot y C * cDot x (BracketClassification.cross3 B A) +
        cDot x C * cDot y (BracketClassification.cross3 A B) +
        cDot z A * cDot y (BracketClassification.cross3 C B) = 0 := by
  have rD : cDot x (BracketClassification.cross3 B C) +
      cDot y (BracketClassification.cross3 B C) +
      cDot z (BracketClassification.cross3 B C) = 0 := by
    rw [← cDot_add_left, ← cDot_add_left, hsum, cDot_zero_left]
  have rF : cDot x (BracketClassification.cross3 A B) +
      cDot y (BracketClassification.cross3 A B) +
      cDot z (BracketClassification.cross3 A B) = 0 := by
    rw [← cDot_add_left, ← cDot_add_left, hsum, cDot_zero_left]
  have rC : cDot x C + cDot y C + cDot z C = 0 := by
    rw [← cDot_add_left, ← cDot_add_left, hsum, cDot_zero_left]
  have rA : cDot x A + cDot y A + cDot z A = 0 := by
    rw [← cDot_add_left, ← cDot_add_left, hsum, cDot_zero_left]
  have hA := triple_product x z A B C
  have hB := triple_product z x A B C
  rw [cDot_comm z x] at hB
  rw [cross3_antisymm A C, cross3_antisymm B A, cross3_antisymm C B]
  simp only [cDot_neg_right]
  linear_combination hB - hA - cDot z A * rD + cDot x C * rF -
    cDot x (BracketClassification.cross3 A B) * rC +
    cDot z (BracketClassification.cross3 B C) * rA

/-- Exchange of the first two modes of an ordered triad. -/
def triadSwap (T : Truncation) : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K) where
  toFun t := (t.2.1, t.1, t.2.2)
  invFun t := (t.2.1, t.1, t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cyclic rotation of an ordered triad. -/
def triadCyc (T : Truncation) : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K) where
  toFun t := (t.2.1, t.2.2, t.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma triads_mem_swap (T : Truncation) (t : T.K × T.K × T.K) :
    (t ∈ closedTriads T ↔ triadSwap T t ∈ closedTriads T) := by
  simp only [closedTriads, Finset.mem_filter, Finset.mem_univ, true_and, triadSwap,
    Equiv.coe_fn_mk]
  rw [add_comm t.2.1.1 t.1.1]

lemma triads_mem_cyc (T : Truncation) (t : T.K × T.K × T.K) :
    (t ∈ closedTriads T ↔ triadCyc T t ∈ closedTriads T) := by
  simp only [closedTriads, Finset.mem_filter, Finset.mem_univ, true_and, triadCyc,
    Equiv.coe_fn_mk]
  rw [show t.2.1.1 + t.2.2.1 + t.1.1 = t.1.1 + t.2.1.1 + t.2.2.1 by abel]

/-- A bijection of the triads that preserves closedness only reindexes a sum. -/
lemma sum_triads_comp (T : Truncation) (e : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K))
    (h : ∀ t, (t ∈ closedTriads T ↔ e t ∈ closedTriads T))
    (f : (T.K × T.K × T.K) → ℂ) :
    (∑ t ∈ closedTriads T, f (e t)) = ∑ t ∈ closedTriads T, f t := by
  classical
  have heq : ∀ t : T.K × T.K × T.K, (t.1.1 + t.2.1.1 + t.2.2.1 = 0) ↔
      ((e t).1.1 + (e t).2.1.1 + (e t).2.2.1 = 0) := by
    intro t
    constructor
    · intro ht
      have hm := (h t).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      exact (Finset.mem_filter.mp hm).2
    · intro hm
      have ht := (h t).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      exact (Finset.mem_filter.mp ht).2
  unfold closedTriads
  rw [Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t.1.1 + t.2.1.1 + t.2.2.1 = 0
  · simp only [ht, (heq t).mp ht]
  · have hne : ¬ ((e t).1.1 + (e t).2.1.1 + (e t).2.2.1 = 0) := fun hc => ht ((heq t).mpr hc)
    simp only [ht, hne]

/-- **Each triad interaction is antisymmetric (helicity).** Summing any weight `f` over the
closed triads, six times the sum equals the sum over each triad of its six orderings. -/
lemma sixfold_sum (T : Truncation) (f : (T.K × T.K × T.K) → ℂ) :
    6 * ∑ t ∈ closedTriads T, f t =
      ∑ t ∈ closedTriads T,
        (f t + f (triadSwap T t) + f (triadCyc T t) + f (triadSwap T (triadCyc T t)) +
          f (triadCyc T (triadCyc T t)) + f (triadSwap T (triadCyc T (triadCyc T t)))) := by
  have hs : ∀ g : (T.K × T.K × T.K) → ℂ,
      (∑ t ∈ closedTriads T, g (triadSwap T t)) = ∑ t ∈ closedTriads T, g t :=
    fun g => sum_triads_comp T (triadSwap T) (triads_mem_swap T) g
  have hc : ∀ g : (T.K × T.K × T.K) → ℂ,
      (∑ t ∈ closedTriads T, g (triadCyc T t)) = ∑ t ∈ closedTriads T, g t :=
    fun g => sum_triads_comp T (triadCyc T) (triads_mem_cyc T) g
  have h1 := hs f
  have h2 := hc f
  have h3 := hc (fun t => f (triadSwap T t))
  have h4 := hc (fun t => f (triadCyc T t))
  have h5 := hc (fun t => f (triadSwap T (triadCyc T t)))
  simp only [Finset.sum_add_distrib]
  simp only [h1, h2, h3, h4, h5]
  ring

/-- Helicity transferred through one ordered closed triad `(p, q, r)`:
`(q · û(p)) (r · (û(q) × û(r)))`, the summand of `triForm T u u (curl u)`. -/
def triadHel {T : Truncation} (u : ModeField T) (t : T.K × T.K × T.K) : ℂ :=
  kDot t.2.1.1 (u t.1) * kDot t.2.2.1 (BracketClassification.cross3 (u t.2.1) (u t.2.2))

/-- **Each triad interaction is antisymmetric (helicity).** The helicity transferred through
the six orderings of one closed triad sums to zero. -/
theorem triadHel_six_eq_zero (T : Truncation) (u : ModeField T)
    {t : T.K × T.K × T.K} (ht : t ∈ closedTriads T) :
    triadHel u t + triadHel u (triadSwap T t) + triadHel u (triadCyc T t) +
      triadHel u (triadSwap T (triadCyc T t)) + triadHel u (triadCyc T (triadCyc T t)) +
      triadHel u (triadSwap T (triadCyc T (triadCyc T t))) = 0 := by
  have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
  have hsum : toC t.1.1 + toC t.2.1.1 + toC t.2.2.1 = 0 := by
    rw [← toC_add, ← toC_add, hpqr, toC_zero]
  unfold triadHel
  simp only [triadSwap, triadCyc, Equiv.coe_fn_mk, kDot_eq_cDot]
  exact triad_helicity_antisymm (toC t.1.1) (toC t.2.1.1) (toC t.2.2.1) (u t.1) (u t.2.1)
    (u t.2.2) hsum

/-- **Each triad interaction is antisymmetric (energy).** In one ordered closed triad the
energy summand `i (q · û(p)) (û(q) · û(r))` is the negative of the summand with the two
coupled modes exchanged. -/
theorem triad_term_antisymm (x y z A B C : Vec3C) (hsum : x + y + z = 0)
    (hx : cDot x A = 0) : cDot y A * cDot B C = -(cDot z A * cDot C B) := by
  have h' : y + z = -x := eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact hsum)
  have h : cDot (y + z) A = 0 := by
    rw [h', cDot_neg_left, hx, neg_zero]
  have hyz : cDot z A = -cDot y A := by
    have h2 : cDot y A + cDot z A = 0 := by
      rw [← cDot_add_left]
      exact h
    exact eq_neg_of_add_eq_zero_right h2
  rw [cDot_comm C B, hyz]
  ring

/-- The trilinear form paired with the curl is the sum of the per-triad helicity transfers. -/
lemma triForm_curl_eq_sum (T : Truncation) {u : ModeField T} (huR : IsReal T u) :
    triForm T u u (curlU T u) = ∑ t ∈ closedTriads T, triadHel u t := by
  rw [triForm_eq_triad_sum_of_solenoidal_real T u u (curlU_incomp T u) (curlU_real T huR)]
  refine Finset.sum_congr rfl fun t _ => ?_
  show Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (curlMode t.2.2.1 (u t.2.2)) = _
  unfold triadHel curlMode
  rw [cDot_smul_right, cDot_cross3_antisymm, ← kDot_eq_cDot]
  linear_combination -(kDot t.2.1.1 (u t.1) *
      kDot t.2.2.1 (BracketClassification.cross3 (u t.2.1) (u t.2.2))) *
    Complex.I_sq

/-- **Antisymmetry of every triad interaction conserves helicity.** The rate of helicity is
the trilinear form with the curl in the last slot, and that form vanishes. Only reality of
the field is needed: the curl is always incompressible, and the six-ordering identity holds
for arbitrary amplitudes. -/
theorem triForm_curl_self_eq_zero (T : Truncation) {u : ModeField T} (huR : IsReal T u) :
    triForm T u u (curlU T u) = 0 := by
  rw [triForm_curl_eq_sum T huR]
  have hzero : 6 * (∑ t ∈ closedTriads T, triadHel u t) = 0 := by
    rw [sixfold_sum]
    exact Finset.sum_eq_zero fun t ht => triadHel_six_eq_zero T u ht
  rw [(mul_eq_zero.mp hzero).resolve_left (by norm_num)]

/-! ### Kinetic energy and helicity as observables -/

/-- The kinetic energy of a truncated field: `∑_k ∑_j |û(k)_j|²`, the mean-square norm of the
record on the torus. -/
def kineticEnergy (T : Truncation) (u : ModeField T) : ℝ :=
  ∑ k : T.K, ∑ j : Fin 3, Complex.normSq (u k j)

/-- The helicity of a truncated field: `⟨u, curl u⟩ = ∑_k conj(û(k)) · (i k × û(k))`. -/
def helicity (T : Truncation) (u : ModeField T) : ℂ := iP T u (curlU T u)

lemma iP_self_coe (T : Truncation) (u : ModeField T) : iP T u u = (kineticEnergy T u : ℂ) := by
  unfold iP kineticEnergy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.normSq_eq_conj_mul_self.symm

lemma iP_swap (T : Truncation) (a b : ModeField T) :
    iP T a b = starRingEnd ℂ (iP T b a) := (iP_conj_symm T b a).symm

/-- **Energy is positive definite.** -/
theorem kineticEnergy_nonneg (T : Truncation) (u : ModeField T) : 0 ≤ kineticEnergy T u := by
  unfold kineticEnergy
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- **Energy is positive definite**: it vanishes only for the zero field. -/
theorem kineticEnergy_eq_zero_iff (T : Truncation) (u : ModeField T) :
    kineticEnergy T u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold kineticEnergy at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (u k j))).mp h
    funext k j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (u k j))).mp (h1 k (Finset.mem_univ k))
        j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h2
  · rintro rfl
    unfold kineticEnergy
    simp

/-- **Helicity is real-valued** on every truncated field, whether or not it is real or
incompressible. -/
theorem helicity_isReal (T : Truncation) (u : ModeField T) :
    starRingEnd ℂ (helicity T u) = helicity T u := by
  unfold helicity
  rw [iP_conj_symm, iP_curl_symm]

/-! ### Differentiation along a solution of the truncated Euler system -/

/-- The coordinate functional `û ↦ û(k)_j` as a continuous real-linear map. -/
noncomputable def coordMap (T : Truncation) (k : T.K) (j : Fin 3) : ModeField T →L[ℝ] ℂ where
  toFun x := x k j
  map_add' _ _ := rfl
  map_smul' r x := by simp [Complex.real_smul]
  cont := (continuous_apply j).comp (continuous_apply k)

/-- Each coordinate of a differentiable curve of mode fields is differentiable, with the
corresponding coordinate of the derivative. -/
lemma hasDerivAt_coord (T : Truncation) (k : T.K) (j : Fin 3) {u : ℝ → ModeField T}
    {v : ModeField T} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => u s k j) (v k j) t :=
  ((coordMap T k j).hasFDerivAt (x := u t)).comp_hasDerivAt t h

/-- Multiplication by a fixed complex number. -/
lemma hasDerivAt_const_mul (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => c * f s) (c * f') t := by
  have h := (hasDerivAt_const (x := t) c).smul hf
  rw [zero_smul, add_zero] at h
  exact h

/-- Product rule for `conj(f s) * g s`. -/
lemma hasDerivAt_conj_prod {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => starRingEnd ℂ (f s) * g s)
      (starRingEnd ℂ (f t) * g' + starRingEnd ℂ f' * g t) t :=
  (hf.star.smul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- The pairing of two differentiable curves of mode fields is differentiable. -/
lemma hasDerivAt_iP (T : Truncation) (v z : ModeField T) {u w : ℝ → ModeField T} {t : ℝ}
    (hu : ∀ k : T.K, ∀ j : Fin 3, HasDerivAt (fun s => u s k j) (v k j) t)
    (hw : ∀ k : T.K, ∀ j : Fin 3, HasDerivAt (fun s => w s k j) (z k j) t) :
    HasDerivAt (fun s => iP T (u s) (w s)) (iP T (u t) z + iP T v (w t)) t := by
  have hsum : HasDerivAt
      (∑ k : T.K, (∑ j : Fin 3, (fun s => starRingEnd ℂ (u s k j) * (w s k j))))
      (∑ k : T.K, ∑ j : Fin 3,
        (starRingEnd ℂ (u t k j) * z k j + starRingEnd ℂ (v k j) * w t k j)) t :=
    HasDerivAt.sum (u := (Finset.univ : Finset (T.K))) (x := t)
      (A := fun k => ∑ j : Fin 3, (fun s => starRingEnd ℂ (u s k j) * (w s k j)))
      (A' := fun k => ∑ j : Fin 3,
        (starRingEnd ℂ (u t k j) * z k j + starRingEnd ℂ (v k j) * w t k j))
      (fun k _ => HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) (x := t)
        (A := fun j => fun s => starRingEnd ℂ (u s k j) * (w s k j))
        (A' := fun j => starRingEnd ℂ (u t k j) * z k j + starRingEnd ℂ (v k j) * w t k j)
        (fun j _ => hasDerivAt_conj_prod (hu k j) (hw k j)))
  refine hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp only [iP, Finset.sum_apply]) |>.congr_deriv ?_
  simp only [iP, Finset.sum_add_distrib]

/-- A constant function has zero derivative, and conversely: a function whose derivative
vanishes identically is constant. -/
lemma const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- A classical solution of the truncated Euler system `∂ₜ u = -navierQuad T u u` on `T`. -/
structure EulerTrajectory (T : Truncation) where
  /-- The velocity field as a function of time. -/
  u : ℝ → ModeField T
  /-- The field is incompressible at every time. -/
  incomp : ∀ t, IsIncomp T (u t)
  /-- The field satisfies the reality condition at every time. -/
  real : ∀ t, IsReal T (u t)
  /-- The ODE: the time derivative is the truncated Euler vector field at the current state. -/
  eqn : ∀ t, HasDerivAt u (-(navierQuad T (u t) (u t))) t

/-- Each coordinate of a solution is differentiable, with the coordinate of the truncated
Euler term as its derivative. -/
lemma coordDeriv (T : Truncation) (γ : EulerTrajectory T) (t : ℝ) (k : T.K) (j : Fin 3) :
    HasDerivAt (fun s => γ.u s k j) (-(navierQuad T (γ.u t) (γ.u t) k j)) t :=
  hasDerivAt_coord T k j (γ.eqn t)

/-- The rate of change of the squared norm along a solution is zero: the work done by the
truncated Euler term against the field and by the field against the term both vanish, because
`triForm T u u u = 0` (the triad antisymmetry of `Triads.energy_conservation`). -/
lemma energy_rate_zero (T : Truncation) (γ : EulerTrajectory T) (r : ℝ) :
    iP T (γ.u r) (-(navierQuad T (γ.u r) (γ.u r))) +
      iP T (-(navierQuad T (γ.u r) (γ.u r))) (γ.u r) = 0 := by
  have hzero : triForm T (γ.u r) (γ.u r) (γ.u r) = 0 :=
    Triads.energy_conservation T (γ.incomp r) (γ.incomp r) (γ.real r)
  have e1 : iP T (navierQuad T (γ.u r) (γ.u r)) (γ.u r) = 0 := by
    rw [iP_navierQuad, hzero, map_zero]
  have e2 : iP T (γ.u r) (navierQuad T (γ.u r) (γ.u r)) = 0 := by
    rw [iP_swap, e1, map_zero]
  simp only [iP_neg_right, iP_neg_left, e2, e1, neg_zero, add_zero]

/-- **Energy conservation.** Along every solution of the truncated Euler system the kinetic
energy is constant. -/
theorem kinetic_energy_conserved (T : Truncation) (γ : EulerTrajectory T) (s t : ℝ) :
    kineticEnergy T (γ.u s) = kineticEnergy T (γ.u t) := by
  have hderiv : ∀ r, HasDerivAt (fun r' => iP T (γ.u r') (γ.u r')) 0 r := by
    intro r
    exact (hasDerivAt_iP T (-(navierQuad T (γ.u r) (γ.u r))) (-(navierQuad T (γ.u r) (γ.u r)))
      (coordDeriv T γ r) (coordDeriv T γ r)).congr_deriv (energy_rate_zero T γ r)
  have h1 := const_of_hasDerivAt_zero hderiv s t
  rw [iP_self_coe, iP_self_coe] at h1
  exact_mod_cast h1

lemma hasDerivAt_curl_coord (T : Truncation) (k : T.K) {u : ℝ → ModeField T} {v : ModeField T}
    {t : ℝ} (h : ∀ j : Fin 3, HasDerivAt (fun s => u s k j) (v k j) t) (j : Fin 3) :
    HasDerivAt (fun s => curlMode k.1 (u s k) j) (curlMode k.1 (v k) j) t := by
  have hA := hasDerivAt_const_mul (toC k.1 1) (h 2)
  have hB := hasDerivAt_const_mul (toC k.1 2) (h 1)
  have hC := hasDerivAt_const_mul (toC k.1 2) (h 0)
  have hD := hasDerivAt_const_mul (toC k.1 0) (h 2)
  have hE := hasDerivAt_const_mul (toC k.1 0) (h 1)
  have hF := hasDerivAt_const_mul (toC k.1 1) (h 0)
  have h0 : HasDerivAt (fun s => Complex.I * BracketClassification.cross3 (toC k.1) (u s k) 0)
      (Complex.I * BracketClassification.cross3 (toC k.1) (v k) 0) t := by
    simpa only [cross3_apply_zero, Pi.sub_apply] using
      hasDerivAt_const_mul Complex.I (hA.sub hB)
  have h1 : HasDerivAt (fun s => Complex.I * BracketClassification.cross3 (toC k.1) (u s k) 1)
      (Complex.I * BracketClassification.cross3 (toC k.1) (v k) 1) t := by
    simpa only [cross3_apply_one, Pi.sub_apply] using
      hasDerivAt_const_mul Complex.I (hC.sub hD)
  have h2 : HasDerivAt (fun s => Complex.I * BracketClassification.cross3 (toC k.1) (u s k) 2)
      (Complex.I * BracketClassification.cross3 (toC k.1) (v k) 2) t := by
    simpa only [cross3_apply_two, Pi.sub_apply] using
      hasDerivAt_const_mul Complex.I (hE.sub hF)
  change HasDerivAt (fun s => Complex.I * BracketClassification.cross3 (toC k.1) (u s k) j)
    (Complex.I * BracketClassification.cross3 (toC k.1) (v k) j) t
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- The rate of change of the helicity along a solution is zero. By the symmetry of the curl
for the pairing, both terms are (conjugates of) the trilinear form with the curl in the last
slot, which vanishes by the per-triad helicity antisymmetry. -/
lemma helicity_rate_zero (T : Truncation) (γ : EulerTrajectory T) (r : ℝ) :
    iP T (γ.u r) (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) +
      iP T (-(navierQuad T (γ.u r) (γ.u r))) (curlU T (γ.u r)) = 0 := by
  have hzero : triForm T (γ.u r) (γ.u r) (curlU T (γ.u r)) = 0 :=
    triForm_curl_self_eq_zero T (γ.real r)
  have e2 : iP T (γ.u r) (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) = 0 := by
    rw [curlU_neg, iP_neg_right, ← iP_curl_symm T (γ.u r) (navierQuad T (γ.u r) (γ.u r)),
      iP_swap, iP_navierQuad]
    simp only [hzero, map_zero, neg_zero]
  have e3 : iP T (-(navierQuad T (γ.u r) (γ.u r))) (curlU T (γ.u r)) = 0 := by
    rw [iP_neg_left, iP_navierQuad]
    simp only [hzero, map_zero, neg_zero]
  rw [e2, e3, add_zero]

set_option maxHeartbeats 600000 in
/-- **Helicity conservation.** Along every solution of the truncated Euler system the
helicity is constant. -/
theorem helicity_conserved (T : Truncation) (γ : EulerTrajectory T) (s t : ℝ) :
    helicity T (γ.u s) = helicity T (γ.u t) := by
  have hderiv : ∀ r, HasDerivAt (fun r' => helicity T (γ.u r')) 0 r := by
    intro r
    have hc := coordDeriv T γ r
    have hw : ∀ k : T.K, ∀ j : Fin 3,
        HasDerivAt (fun s' => curlU T (γ.u s') k j)
          (curlU T (-(navierQuad T (γ.u r) (γ.u r))) k j) r :=
      fun k j => hasDerivAt_curl_coord T k (fun j => hc k j) j
    refine (hasDerivAt_iP T (-(navierQuad T (γ.u r) (γ.u r)))
      (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) hc hw).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    exact helicity_rate_zero T γ r
  exact const_of_hasDerivAt_zero hderiv s t

/-! ### Helicity is indefinite: Beltrami modes of opposite curl sign -/

/-- The field supported on the two modes `k, -k` with amplitude `v` at `k`:
`u(k) = v`, `u(-k) = conj v`, zero on every other retained mode. -/
def pairField (T : Truncation) (k : T.K) (v : Vec3C) : ModeField T :=
  fun m => if m.1 = k.1 then v else if m.1 = -k.1 then vecConj v else 0

lemma neg_ne_self_of_ne_zero {k : WaveVec} (hk : k ≠ 0) : -k ≠ k :=
  fun h => hk (waveVec_neg_eq_self_iff.mp h)

lemma pairField_self (T : Truncation) (k : T.K) (v : Vec3C) : pairField T k v k = v := by
  simp [pairField]

lemma pairField_neg (T : Truncation) {k : T.K} (hk : k.1 ≠ 0) (v : Vec3C) :
    pairField T k v (T.neg k) = vecConj v := by
  simp [pairField, Truncation.neg_val, neg_ne_self_of_ne_zero hk]

lemma pairField_of_ne (T : Truncation) (k : T.K) (v : Vec3C) {m : T.K}
    (h1 : m.1 ≠ k.1) (h2 : m.1 ≠ -k.1) : pairField T k v m = 0 := by
  simp [pairField, h1, h2]

lemma pairField_incomp (T : Truncation) {k : T.K} (v : Vec3C) (hv : kDot k.1 v = 0) :
    IsIncomp T (pairField T k v) := by
  intro m
  unfold pairField
  split_ifs with h1 h2
  · rw [h1]
    exact hv
  · rw [h2, kDot_neg, ← conj_kDot, hv, map_zero, neg_zero]
  · exact kDot_zero_right _

lemma pairField_real (T : Truncation) {k : T.K} (hk : k.1 ≠ 0) (v : Vec3C) :
    IsReal T (pairField T k v) := by
  intro m
  by_cases h1 : m.1 = k.1
  · have hm : m = k := Subtype.ext h1
    subst hm
    rw [pairField_self, pairField_neg T hk]
  · by_cases h2 : m.1 = -k.1
    · have hm : m = T.neg k := Subtype.ext (by rw [Truncation.neg_val, h2])
      subst hm
      rw [pairField_neg T hk, Truncation.neg_neg, pairField_self, vecConj_vecConj]
    · have hn1 : (T.neg m).1 ≠ k.1 := by
        rw [Truncation.neg_val]
        intro hc
        exact h2 (neg_eq_iff_eq_neg.mp hc)
      have hn2 : (T.neg m).1 ≠ -k.1 := by
        rw [Truncation.neg_val]
        intro hc
        exact h1 (neg_inj.mp hc)
      rw [pairField_of_ne T k v hn1 hn2, pairField_of_ne T k v h1 h2, vecConj_zero]

/-- A sum over the retained modes of a function of a two-mode field only sees the two modes. -/
lemma sum_pairField {C : Type*} [AddCommMonoid C] (T : Truncation) {k : T.K} (v : Vec3C)
    (hk : k.1 ≠ 0) (f : T.K → Vec3C → C) (f0 : ∀ m, f m 0 = 0) :
    (∑ m : T.K, f m (pairField T k v m)) = f k v + f (T.neg k) (vecConj v) := by
  classical
  have hne : T.neg k ≠ k := by
    intro h
    have hv : -k.1 = k.1 := by
      rw [← Truncation.neg_val]
      exact congrArg Subtype.val h
    exact hk (waveVec_neg_eq_self_iff.mp hv)
  have hf : ∀ m ∈ (Finset.univ : Finset (T.K)), m ∉ ({k, T.neg k} : Finset (T.K)) →
      f m (pairField T k v m) = 0 := by
    intro m _ hm
    rw [pairField_of_ne T k v
      (fun h => hm (Finset.mem_insert.mpr (Or.inl (Subtype.ext h))))
      (fun h => hm (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr
          (Subtype.ext (show m.1 = (T.neg k).1 by rw [Truncation.neg_val, h])))))),
      f0 m]
  rw [← Finset.sum_subset (Finset.subset_univ _) hf]
  rw [Finset.sum_pair (Ne.symm hne), pairField_self, pairField_neg T hk]

lemma kineticEnergy_pairField (T : Truncation) {k : T.K} (hk : k.1 ≠ 0) (v : Vec3C) :
    kineticEnergy T (pairField T k v) = 2 * ∑ j : Fin 3, Complex.normSq (v j) := by
  unfold kineticEnergy
  have h := sum_pairField T v hk (C := ℝ) (fun _ w => ∑ j : Fin 3, Complex.normSq (w j))
    (fun _ => by simp)
  refine h.trans ?_
  simp only [Complex.normSq_conj, vecConj]
  ring

lemma cDot_rsmul_right (r : ℝ) (u v : Vec3C) : cDot u (r • v) = (r : ℂ) * cDot u v := by
  simp only [cDot, Pi.smul_apply, Finset.mul_sum, Complex.real_smul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **A Beltrami pair.** If the amplitude `v` is a curl eigenmode of the retained wavevector
`k ≠ 0`, `i k × v = lam • v` with `lam` real, then the two-mode field built from `v` has
helicity `lam` times its kinetic energy. -/
theorem helicity_of_beltrami (T : Truncation) {k : T.K} (hk : k.1 ≠ 0) (v : Vec3C) (lam : ℝ)
    (hv : curlMode k.1 v = (lam : ℝ) • v) :
    helicity T (pairField T k v) = (lam : ℂ) * (kineticEnergy T (pairField T k v) : ℂ) := by
  have hcur : curlMode (T.neg k).1 (vecConj v) = (lam : ℝ) • vecConj v := by
    rw [Truncation.neg_val, curlMode_neg_conj, hv, vecConj_rsmul]
  unfold helicity
  rw [iP_eq_cDot]
  have h := sum_pairField T v hk (C := ℂ)
    (fun m w => cDot (vecConj w) (curlMode m.1 w))
    (fun _ => by rw [vecConj_zero]; exact cDot_zero_left _)
  have h' : (∑ m : T.K,
      cDot (vecConj (pairField T k v m)) (curlMode m.1 (pairField T k v m))) =
      cDot (vecConj v) (curlMode k.1 v) +
        cDot (vecConj (vecConj v)) (curlMode (T.neg k).1 (vecConj v)) := h
  refine h'.trans ?_
  rw [hv, hcur]
  rw [cDot_rsmul_right, cDot_rsmul_right, vecConj_vecConj]
  have e1 : cDot (vecConj v) v = ((∑ j : Fin 3, Complex.normSq (v j) : ℝ) : ℂ) := by
    unfold cDot vecConj
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.normSq_eq_conj_mul_self.symm
  have e2 : cDot v (vecConj v) = ((∑ j : Fin 3, Complex.normSq (v j) : ℝ) : ℂ) := by
    unfold cDot vecConj
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.normSq_eq_conj_mul_self.symm]
  rw [e1, e2, kineticEnergy_pairField T hk]
  (norm_num [Complex.ofReal_mul]; ring)

/-- The two wavevectors `±(0,0,1)`. -/
def axialK : Finset WaveVec := {![0, 0, 1], ![0, 0, -1]}

lemma neg_axialP : -(![0, 0, 1] : WaveVec) = ![0, 0, -1] := by
  ext j
  fin_cases j <;> rfl

lemma neg_axialM : -(![0, 0, -1] : WaveVec) = ![0, 0, 1] := by
  ext j
  fin_cases j <;> rfl

/-- The truncation of the record domain keeping only the modes `±(0,0,1)`. -/
def axialTrunc : Truncation where
  K := axialK
  neg_mem := by
    intro k hk
    simp only [axialK, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl
    · right
      exact neg_axialP
    · left
      exact neg_axialM

lemma axial_ne_zero : (![0, 0, 1] : WaveVec) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  norm_num at h2

/-- `curl` acts on `(1, i, 0)` at the wavevector `(0,0,1)` as multiplication by `1`. -/
lemma curlMode_axial_plus :
    curlMode ![0, 0, 1] ![1, Complex.I, 0] = (1 : ℝ) • ![1, Complex.I, 0] := by
  funext j
  fin_cases j <;> simp [curlMode, BracketClassification.cross3, toC]

/-- `curl` acts on `(1, -i, 0)` at the wavevector `(0,0,1)` as multiplication by `-1`. -/
lemma curlMode_axial_minus :
    curlMode ![0, 0, 1] ![1, -Complex.I, 0] = (-1 : ℝ) • ![1, -Complex.I, 0] := by
  funext j
  fin_cases j <;> simp [curlMode, BracketClassification.cross3, toC]

lemma kDot_axial (z : ℂ) : kDot ![0, 0, 1] ![1, z, 0] = 0 := by
  simp [kDot, Fin.sum_univ_three]

/-- **Helicity is indefinite.** On any truncation keeping the mode `(0,0,1)` (and so, being
closed under negation, `-(0,0,1)` as well), two solenoidal real Beltrami fields `uPos`, `uNeg`
have the same positive kinetic energy and helicities of opposite sign:
`H(uPos) = E(uPos)` and `H(uNeg) = -E(uNeg)`. -/
theorem helicity_indefinite (T : Truncation) (hp : (![0, 0, 1] : WaveVec) ∈ T.K) :
    ∃ uPos uNeg : ModeField T, IsIncomp T uPos ∧ IsReal T uPos ∧ IsIncomp T uNeg ∧
      IsReal T uNeg ∧ kineticEnergy T uPos = kineticEnergy T uNeg ∧
      0 < kineticEnergy T uPos ∧ helicity T uPos = (kineticEnergy T uPos : ℂ) ∧
      helicity T uNeg = -(kineticEnergy T uNeg : ℂ) := by
  refine ⟨pairField T ⟨![0, 0, 1], hp⟩ ![1, Complex.I, 0],
    pairField T ⟨![0, 0, 1], hp⟩ ![1, -Complex.I, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pairField_incomp T _ (kDot_axial Complex.I)
  · exact pairField_real T axial_ne_zero _
  · exact pairField_incomp T _ (kDot_axial (-Complex.I))
  · exact pairField_real T axial_ne_zero _
  · have e1 := kineticEnergy_pairField T (k := ⟨![0, 0, 1], hp⟩) axial_ne_zero
      ![1, Complex.I, 0]
    have e2 := kineticEnergy_pairField T (k := ⟨![0, 0, 1], hp⟩) axial_ne_zero
      ![1, -Complex.I, 0]
    rw [e1, e2]
    simp [Fin.sum_univ_three, Complex.normSq_I]
  · have e1 := kineticEnergy_pairField T (k := ⟨![0, 0, 1], hp⟩) axial_ne_zero
      ![1, Complex.I, 0]
    rw [e1]
    simp [Fin.sum_univ_three, Complex.normSq_I]
  · rw [helicity_of_beltrami T (k := ⟨![0, 0, 1], hp⟩) axial_ne_zero _ 1 curlMode_axial_plus]
    simp
  · rw [helicity_of_beltrami T (k := ⟨![0, 0, 1], hp⟩) axial_ne_zero _ (-1)
      curlMode_axial_minus]
    simp

/-! ### The planar contrast: helicity vanishes, enstrophy is conserved -/

/-- A planar truncation: every retained wavevector lies in the `(x, y)` plane. -/
def IsPlanarTrunc (T : Truncation) : Prop := ∀ k : T.K, k.1 2 = 0

/-- A planar field: the third velocity component vanishes in every retained mode. -/
def IsPlanar (T : Truncation) (u : ModeField T) : Prop := ∀ k : T.K, (u k) 2 = 0

/-- **On a planar record, helicity is identically zero**: the velocity lies in the plane and
its curl is perpendicular to it. -/
theorem planar_helicity_eq_zero (T : Truncation) {u : ModeField T} (hT : IsPlanarTrunc T)
    (hu : IsPlanar T u) : helicity T u = 0 := by
  unfold helicity iP curlU curlMode toC
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Fin.sum_univ_three, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
    Pi.smul_apply, smul_eq_mul]
  rw [hu k, hT k, map_zero]
  ring

/-- The enstrophy of a truncated field: the mean-square norm of its curl, `∑ |k × û(k)|²`. -/
def enstrophy (T : Truncation) (u : ModeField T) : ℝ := kineticEnergy T (curlU T u)

/-- **Enstrophy is nonnegative.** -/
theorem enstrophy_nonneg (T : Truncation) (u : ModeField T) : 0 ≤ enstrophy T u :=
  kineticEnergy_nonneg T _

lemma cross3_cross3 (x y : Vec3C) :
    BracketClassification.cross3 x (BracketClassification.cross3 x y) =
      (cDot x y) • x - (cDot x x) • y := by
  have e0 : BracketClassification.cross3 x (BracketClassification.cross3 x y) 0 =
      ((cDot x y) • x - (cDot x x) • y) 0 := by
    show x 1 * (x 0 * y 1 - x 1 * y 0) - x 2 * (x 2 * y 0 - x 0 * y 2) = _
    simp only [cDot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have e1 : BracketClassification.cross3 x (BracketClassification.cross3 x y) 1 =
      ((cDot x y) • x - (cDot x x) • y) 1 := by
    show x 2 * (x 1 * y 2 - x 2 * y 1) - x 0 * (x 0 * y 1 - x 1 * y 0) = _
    simp only [cDot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have e2 : BracketClassification.cross3 x (BracketClassification.cross3 x y) 2 =
      ((cDot x y) • x - (cDot x x) • y) 2 := by
    show x 0 * (x 2 * y 0 - x 0 * y 2) - x 1 * (x 1 * y 2 - x 2 * y 1) = _
    simp only [cDot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- **Enstrophy is positive definite** on a truncation that keeps no zero wavevector: for an
incompressible field, `k × v = 0` together with `k · v = 0` forces `v = 0` when `k ≠ 0`. -/
theorem enstrophy_eq_zero_iff (T : Truncation) {u : ModeField T} (huI : IsIncomp T u)
    (h0 : ∀ k : T.K, k.1 ≠ 0) : enstrophy T u = 0 ↔ u = 0 := by
  unfold enstrophy
  rw [kineticEnergy_eq_zero_iff]
  constructor
  · intro h
    funext k
    show u k = 0
    have h1 : curlMode k.1 (u k) = 0 := congrFun h k
    have hc : BracketClassification.cross3 (toC k.1) (curlMode k.1 (u k)) = 0 := by
      rw [h1, cross3_zero_right]
    have hx : cDot (toC k.1) (toC k.1) = ((waveNormSq k.1 : ℤ) : ℂ) := by
      unfold cDot toC waveNormSq
      (push_cast; rfl)
    have hk' : cDot (toC k.1) (u k) = 0 := by
      rw [← kDot_eq_cDot]
      exact huI k
    rw [curlMode, cross3_smul_right, cross3_cross3, hk', hx, zero_smul, smul_sub, smul_zero,
      zero_sub, smul_smul, neg_eq_zero] at hc
    refine (smul_eq_zero.mp hc).resolve_left ?_
    intro hz
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact Complex.I_ne_zero h1
    · exact Triads.waveNormSq_complex_ne_zero (h0 k) h1
  · rintro rfl
    funext k j
    simp [curlU, curlMode, cross3_zero_right]

/-- The stretching term `(ω · ∇) u`, mode by mode: the part of the curl of the advection term
in which the derivative acts on the velocity rather than on the vorticity. -/
def stretchTerm (T : Truncation) (u : ModeField T) (k : T.K) : Vec3C :=
  ∑ p : T.K, ∑ q : T.K, if p.1 + q.1 = k.1 then
    (kDot q.1 (u p)) • BracketClassification.cross3 (toC p.1) (u q) else 0

/-- **Curl of the truncated advection term** (any field, no hypotheses): mode by mode,
`curl N(u,u) = ∑_{p+q=k} i (u(p) · q) ω(q) − ∑_{p+q=k} (u(p) · q) (p × u(q))`, the Fourier form
of `curl((u·∇)u) = (u·∇)ω − (ω·∇)u`. -/
theorem curl_navierQuad (T : Truncation) (u : ModeField T) (k : T.K) :
    curlMode k.1 (navierQuad T u u k) = advectRaw T u (curlU T u) k - stretchTerm T u k := by
  unfold navierQuad advectRaw stretchTerm
  show Complex.I • BracketClassification.cross3 (toC k.1)
      (leray k.1 (∑ p : T.K, ∑ q : T.K, if p.1 + q.1 = k.1 then
        (Complex.I * kDot q.1 (u p)) • u q else 0)) = _
  rw [cross3_leray]
  simp only [cross3_sum_right, smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p.1 + q.1 = k.1
  · simp only [hpq, ite_true]
    have hk : toC k.1 = toC p.1 + toC q.1 := by
      rw [← hpq, toC_add]
    rw [hk, cross3_add_left]
    simp only [curlU, curlMode, cross3_smul_right]
    rw [smul_add]
    have key : ∀ X : Vec3C, Complex.I • ((Complex.I * kDot q.1 (u p)) • X) =
        -(kDot q.1 (u p) • X) := by
      intro X
      rw [← smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [key, key, smul_smul]
    have h2 : Complex.I * kDot q.1 (u p) * Complex.I = -kDot q.1 (u p) := by
      linear_combination kDot q.1 (u p) * Complex.I_mul_I
    rw [h2]
    module
  · simp only [hpq, ite_false]
    simp [cross3_zero_right]

lemma planar_cross3 (k : WaveVec) (v : Vec3C) (hk : k 2 = 0) (hv : v 2 = 0) :
    BracketClassification.cross3 (toC k) v =
      (BracketClassification.cross3 (toC k) v 2) • ![0, 0, 1] := by
  funext j
  fin_cases j <;> simp [hk, hv, toC, BracketClassification.cross3]

/-- The two-dimensional stretching identity: with `u ⊥ p` and `w ⊥ q`, all in the plane, the
pair `(p, q)`, `(q, p)` of the stretching term cancels. -/
lemma planar_stretch_pair (P₀ P₁ Q₀ Q₁ a b c d : ℂ) (hp : P₀ * a + P₁ * b = 0)
    (hq : Q₀ * c + Q₁ * d = 0) :
    (Q₀ * a + Q₁ * b) * (P₀ * d - P₁ * c) + (P₀ * c + P₁ * d) * (Q₀ * b - Q₁ * a) = 0 := by
  linear_combination -(Q₁ * c - Q₀ * d) * hp - (P₁ * a - P₀ * b) * hq

/-- **On a planar record the stretching term vanishes identically**: `(ω · ∇)u = 0` because
the vorticity is perpendicular to the plane in which the field varies. -/
theorem planar_stretchTerm_eq_zero (T : Truncation) {u : ModeField T} (hT : IsPlanarTrunc T)
    (hu : IsPlanar T u) (huI : IsIncomp T u) (k : T.K) : stretchTerm T u k = 0 := by
  classical
  have hswap : (∑ p : T.K, ∑ q : T.K, (if q.1 + p.1 = k.1 then
      (kDot p.1 (u q)) • BracketClassification.cross3 (toC q.1) (u p) else 0)) =
      ∑ p : T.K, ∑ q : T.K, (if p.1 + q.1 = k.1 then
      (kDot q.1 (u p)) • BracketClassification.cross3 (toC p.1) (u q) else 0) := Finset.sum_comm
  have htwo : stretchTerm T u k +
      (∑ p : T.K, ∑ q : T.K, (if q.1 + p.1 = k.1 then
      (kDot p.1 (u q)) • BracketClassification.cross3 (toC q.1) (u p) else 0)) = 0 := by
    unfold stretchTerm
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hpq : p.1 + q.1 = k.1
    · have hpq' : q.1 + p.1 = k.1 := by
        rw [add_comm]
        exact hpq
      simp only [hpq, hpq', ite_true]
      have hp : toC p.1 0 * u p 0 + toC p.1 1 * u p 1 = 0 := by
        have h := huI p
        simp only [kDot, Fin.sum_univ_three] at h
        rw [hu p, mul_zero, add_zero] at h
        exact h
      have hq : toC q.1 0 * u q 0 + toC q.1 1 * u q 1 = 0 := by
        have h := huI q
        simp only [kDot, Fin.sum_univ_three] at h
        rw [hu q, mul_zero, add_zero] at h
        exact h
      have e1 : kDot q.1 (u p) = toC q.1 0 * u p 0 + toC q.1 1 * u p 1 := by
        simp only [kDot, Fin.sum_univ_three, toC]
        rw [hu p, mul_zero, add_zero]
      have e2 : kDot p.1 (u q) = toC p.1 0 * u q 0 + toC p.1 1 * u q 1 := by
        simp only [kDot, Fin.sum_univ_three, toC]
        rw [hu q, mul_zero, add_zero]
      rw [planar_cross3 _ _ (hT p) (hu q), planar_cross3 _ _ (hT q) (hu p)]
      rw [smul_smul, smul_smul, ← add_smul]
      simp only [cross3_apply_two]
      rw [e1, e2, planar_stretch_pair _ _ _ _ _ _ _ _ hp hq, zero_smul]
    · have hpq' : ¬ (q.1 + p.1 = k.1) := fun hc => hpq (by rw [add_comm]; exact hc)
      simp only [hpq, hpq', ite_false]
      simp
  rw [hswap] at htwo
  have h2 : (2 : ℂ) • stretchTerm T u k = 0 := by
    rw [two_smul]
    exact htwo
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Pairing the unprojected advection sum with an incompressible test field is the trilinear
form of `Triads` (the Leray projection drops out). -/
lemma iP_advectRaw_eq_triForm (T : Truncation) (a b c : ModeField T) (hcI : IsIncomp T c) :
    iP T c (advectRaw T a b) = triForm T a b c := by
  rw [iP_eq_cDot]
  unfold triForm navierQuad
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cDot_vecConj_leray_of_incomp (hcI k)]

/-- On a planar record with planar data, the curl of the advection term is the advection of
the vorticity. -/
lemma curlU_advect_of_planar (T : Truncation) {a : ModeField T} (hT : IsPlanarTrunc T)
    (ha : IsPlanar T a) (haI : IsIncomp T a) :
    curlU T (navierQuad T a a) = advectRaw T a (curlU T a) := by
  funext k
  show curlMode k.1 (navierQuad T a a k) = advectRaw T a (curlU T a) k
  rw [curl_navierQuad T a k, planar_stretchTerm_eq_zero T hT ha haI k, sub_zero]

/-- A solution of the truncated Euler system on a planar record domain with planar data. -/
structure PlanarTrajectory (T : Truncation) extends EulerTrajectory T where
  /-- Every retained wavevector lies in a plane. -/
  planar_trunc : IsPlanarTrunc T
  /-- The field is planar at every time. -/
  planar : ∀ t, IsPlanar T (u t)

lemma enstrophy_rate_zero (T : Truncation) (γ : PlanarTrajectory T) (r : ℝ) :
    iP T (curlU T (γ.u r)) (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) +
      iP T (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) (curlU T (γ.u r)) = 0 := by
  have key : iP T (curlU T (γ.u r)) (curlU T (navierQuad T (γ.u r) (γ.u r))) = 0 := by
    rw [curlU_advect_of_planar T γ.planar_trunc (γ.planar r) (γ.incomp r),
      iP_advectRaw_eq_triForm T _ _ _ (curlU_incomp T _),
      Triads.energy_conservation T (γ.incomp r) (curlU_incomp T _) (curlU_real T (γ.real r))]
  have key2 : iP T (curlU T (navierQuad T (γ.u r) (γ.u r))) (curlU T (γ.u r)) = 0 := by
    rw [iP_swap, key, map_zero]
  simp only [curlU_neg, iP_neg_right, iP_neg_left, key, key2, neg_zero, add_zero]

set_option maxHeartbeats 600000 in
/-- **On a planar record, enstrophy is conserved.** Along every solution of the truncated
Euler system with planar data on a planar record domain, the enstrophy
`∑ |k × û(k)|²` is constant. -/
theorem planar_enstrophy_conserved (T : Truncation) (γ : PlanarTrajectory T) (s t : ℝ) :
    enstrophy T (γ.u s) = enstrophy T (γ.u t) := by
  have hderiv : ∀ r, HasDerivAt
      (fun r' => iP T (curlU T (γ.u r')) (curlU T (γ.u r'))) 0 r := by
    intro r
    have hc := coordDeriv T γ.toEulerTrajectory r
    have hw : ∀ k : T.K, ∀ j : Fin 3, HasDerivAt (fun s' => curlU T (γ.u s') k j)
        (curlU T (-(navierQuad T (γ.u r) (γ.u r))) k j) r :=
      fun k j => hasDerivAt_curl_coord T k (fun j => hc k j) j
    refine (hasDerivAt_iP T (curlU T (-(navierQuad T (γ.u r) (γ.u r))))
      (curlU T (-(navierQuad T (γ.u r) (γ.u r)))) hw hw).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    exact enstrophy_rate_zero T γ r
  have h1 := const_of_hasDerivAt_zero hderiv s t
  unfold enstrophy
  rw [iP_self_coe, iP_self_coe] at h1
  exact_mod_cast h1

end Unification.HelicityGalerkin

#print axioms Unification.HelicityGalerkin.kinetic_energy_conserved
#print axioms Unification.HelicityGalerkin.helicity_conserved
#print axioms Unification.HelicityGalerkin.triad_helicity_antisymm
#print axioms Unification.HelicityGalerkin.triadHel_six_eq_zero
#print axioms Unification.HelicityGalerkin.triad_term_antisymm
#print axioms Unification.HelicityGalerkin.triForm_curl_self_eq_zero
#print axioms Unification.HelicityGalerkin.triple_product
#print axioms Unification.HelicityGalerkin.kineticEnergy_eq_zero_iff
#print axioms Unification.HelicityGalerkin.kineticEnergy_nonneg
#print axioms Unification.HelicityGalerkin.helicity_isReal
#print axioms Unification.HelicityGalerkin.helicity_of_beltrami
#print axioms Unification.HelicityGalerkin.helicity_indefinite
#print axioms Unification.HelicityGalerkin.planar_helicity_eq_zero
#print axioms Unification.HelicityGalerkin.enstrophy_nonneg
#print axioms Unification.HelicityGalerkin.enstrophy_eq_zero_iff
#print axioms Unification.HelicityGalerkin.curl_navierQuad
#print axioms Unification.HelicityGalerkin.planar_stretchTerm_eq_zero
#print axioms Unification.HelicityGalerkin.planar_enstrophy_conserved
