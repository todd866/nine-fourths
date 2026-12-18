-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardGeometry
import Unification.OmegaNetworks.HardPackets
import Unification.OmegaNetworks.HardSeam
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Ordinary linear combinations and bipartite decompositions
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S J U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype J]
  (X : S → Type) [∀ s, Fintype (X s)] (T : (∀ s, X s) → K)

theorem span_le (V : J → (∀ s, X s) → K) (a : J → K) (h : ∀ x, T x = ∑ j, a j * V j x) :
    ofRaw (Raw.ofTable X T) ≤ ∑ j, ofRaw (Raw.ofTable X (V j)) := by
  classical
  let A j := Raw.ofTable X (V j)
  let w j s := if s = Classical.arbitrary S then a j else 1
  let M j (s : S) (x y : X s) := if y = x then w j s else 0
  refine (Raw.restriction_sum_iff A (Raw.ofTable X T) Finset.univ).mpr ⟨M, fun x => ?_⟩
  change (∀ s, X s) at x
  rw [Raw.coeff_ofTable, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Raw.coeff_ofTable X (V j) x]
  change a j * (∑ i : (A j).term, ∏ s, (A j).factor i s (x s)) =
    ∑ i : (A j).term, ∏ s, ∑ y : X s, M j s (x s) y * (A j).factor i s y
  simp only [M, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_mul_distrib, Finset.mul_sum]
  simp [w]

variable [DecidableEq S] [Fintype U] [DecidableEq U]

/-- Transport two groups of sites to two endpoints. A separated-variable
expansion costs no more than one wire indexed by the summands. -/
theorem separated_le (B : S → Prop) [DecidablePred B] (L R : J → (∀ s, X s) → K)
    (h : ∀ x, T x = ∑ j, L j x * R j x)
    (hL : ∀ j x y, (∀ s, B s → x s = y s) → L j x = L j y)
    (hR : ∀ j x y, (∀ s, ¬ B s → x s = y s) → R j x = R j y) (m o : U) :
    place (fun s => if B s then m else o) (ofRaw (Raw.ofTable X T)) ≤
      wire K m o (Fintype.card J) := by
  classical
  let f s := decide (B s)
  let g (b : Bool) := if b then m else o
  let A := Raw.ofTable X T
  by_cases hx : Nonempty (∀ s, X s)
  swap
  · have hz : ofRaw A = 0 := (ofRaw_eq_zero A).mpr (fun x => False.elim (hx ⟨x⟩))
    let _ : Nonempty U := ⟨m⟩
    rw [show ofRaw (Raw.ofTable X T) = 0 from hz, place_zero]
    exact zero_le _
  let fill (b : Bool) (x : (A.group f).leg b) (s : S) : X s :=
    if hs : f s = b then x ⟨s, hs⟩ else hx.some s
  let D : Raw K Bool :=
    ⟨(A.group f).leg, J, fun j b x => if b then L j (fill b x) else R j (fill b x)⟩
  have he : A.group f ≈ D := by
    refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
    let v (s : S) : X s := x (f s) ⟨s, rfl⟩
    have hv (b : Bool) (s : S) (hs : f s = b) : v s = fill b (x b) s := by
      subst b
      unfold fill
      erw [dite_eq_left (show f s = f s from rfl)]
    rw [Raw.coeff_group]
    change A.coeff v = D.coeff x
    rw [show A.coeff v = T v from Raw.coeff_ofTable _ _ _, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ∏ b : Bool, if b then L j (fill b (x b)) else R j (fill b (x b))
    rw [Fintype.prod_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg₂ (· * ·) (hL _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
      (hR _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
  have hd : place f (ofRaw A) ≤ wire K true false (Fintype.card J) := by
    rw [place_ofRaw, ofRaw_eq he, wire, show ({true, false} : Finset Bool) = Finset.univ by decide,
      shared_all]
    exact le_term_count D
  have hg := place_mono g hd
  rw [← place_comp, place_wire] at hg
  have e : g ∘ f = fun s => if B s then m else o := by ext s; simp [g, f]
  rw [e] at hg
  exact hg

end Unification.OmegaNetworks.Spectral.Tensor

section
/-!
# The metric consequence of shifted crossing

The two original wires connect opposite terminals. On either cut we
may move terminals to a pair of centers and connect those centers.
At least one cut must pay the full cost of the original wires.
-/

namespace Unification.OmegaNetworks.Routing

def CutBound {S : Type*} (d : S → S → ℝ) : Prop :=
  ∀ (x x' y y' z z' w w' : S) (t u α β : ℝ),
    0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') ≤ α * d z z' ∨
    t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) ≤ β * d w w'

end Unification.OmegaNetworks.Routing
end

section
/-!
# The parallelogram law from shifted crossing

There is no regularity assumption on the seminorm. The directional
savings on two cuts are estimated using a finite difference at an
approximate minimizer of `p (r • (z+w) + z) - r * p (z+w)`.
-/

namespace Unification.OmegaNetworks.Routing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)

private theorem scale {r : ℝ} (hr : 0 ≤ r) (x : V) : p (r • x) = r * p x := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The sum of the two directional savings approaches the norm of
the sum of the directions. -/
private theorem gain (z w : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : V, p (z + w) - ε ≤ 2 * p x - p (x - z) - p (x - w) := by
  let f (r : ℝ) := p (r • (z + w) + z) - r * p (z + w)
  let S := f '' Set.Ici 0
  have hne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨-p z, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h := map_add_le_add p (r • (z + w) + z) (-z)
    rw [add_neg_cancel_right, map_neg_eq_map, scale p hr] at h
    unfold f
    linarith
  obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + ε / 2 by linarith)
  let s := 2 * r + 1
  have hs : 0 ≤ s := by change 0 ≤ r at hr; dsimp [s]; linarith
  have h := csInf_le hbd (show f s ∈ S from ⟨s, hs, rfl⟩)
  let x := s • (z + w) + z
  refine ⟨x, ?_⟩
  have eq : x - w = (2 : ℝ) • (r • (z + w) + z) := by unfold x s; module
  rw [eq, scale p (by norm_num), show x - z = s • (z + w) by unfold x; abel, scale p hs]
  unfold f at h he
  unfold x s at *
  linarith

private theorem tradeoff {t u X Y a b : ℝ}
    (ha : a ≤ (t + u) * X) (hb : b ≤ (t + u) * Y)
    (hc : ∀ α β : ℝ, 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
      a ≤ α * X ∨ b ≤ β * Y) :
    a + b ≤ (t ^ 2 + u ^ 2) / 2 + X ^ 2 + Y ^ 2 := by
  let s := (t ^ 2 + u ^ 2) / 2
  have hA : a - X ^ 2 ≤ s := by
    unfold s
    linarith only [ha, sq_nonneg (t - X), sq_nonneg (u - X)]
  have hB : b - Y ^ 2 ≤ s := by
    unfold s
    linarith only [hb, sq_nonneg (t - Y), sq_nonneg (u - Y)]
  change a + b ≤ s + X ^ 2 + Y ^ 2
  by_contra! bad
  let δ := (a + b - s - X ^ 2 - Y ^ 2) / 3
  have hd : 0 < δ := by unfold δ; linarith
  let A := a - X ^ 2 - δ
  let B := b - Y ^ 2 - δ
  have h₁ : 0 < A := by unfold A δ; linarith
  have h₂ : 0 < B := by unfold B δ; linarith
  have h₃ : s < A + B := by unfold A B δ; linarith
  have h₄ := Real.sq_sqrt h₁.le
  have h₅ := Real.sq_sqrt h₂.le
  obtain h | h := hc (2 * Real.sqrt A) (2 * Real.sqrt B) (by positivity) (by positivity)
    (by unfold s at h₃; linarith only [h₃, h₄, h₅])
  · have he : A + X ^ 2 < a := by unfold A; linarith
    linarith only [h, he, h₄, sq_nonneg (Real.sqrt A - X)]
  · have he : B + Y ^ 2 < b := by unfold B; linarith
    linarith only [h, he, h₅, sq_nonneg (Real.sqrt B - Y)]

private theorem gain_bound (hc : CutBound (fun x y => p (x - y))) (x y z w : V)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t * (2 * p x - p (x - z) - p (x - w)) + u * (2 * p y - p (y - z) - p (y + w)) ≤
      (t ^ 2 + u ^ 2) / 2 + p z ^ 2 + p w ^ 2 := by
  let f := fun a b : V => p a - p (a - b)
  have hf (a b : V) : f a b ≤ p b := by
    have h := map_add_le_add p (a - b) b
    rw [sub_add_cancel] at h
    unfold f
    linarith
  have hsum (z w : V) (hw : p w = p z) : t * f x z + u * f y w ≤ (t + u) * p z := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _ _) ht.le)
      (mul_le_mul_of_nonneg_left ((hf _ _).trans_eq hw) hu.le)
  have h := tradeoff (hsum z z rfl) (hsum w (-w) (map_neg_eq_map _ _)) (by
    intro α β hα hβ h
    have h' := hc x (-x) y (-y) z (-z) w (-w) t u α β ht hu hα hβ h
    have hd (a : V) : p (a - -a) = 2 * p a := by
      rw [sub_neg_eq_add, ← two_smul ℝ, scale p (by norm_num)]
    have hm (a b : V) : p (-a - -b) = p (a - b) := by
      rw [show -a - -b = -(a - b) by abel, map_neg_eq_map]
    have hm' : p (-y - w) = p (y - -w) := by simpa using hm y (-w)
    simp only [hd, hm, hm'] at h'
    rcases h' with h' | h'
    · left; unfold f; linarith only [h']
    · right; unfold f; linarith only [h'])
  simp only [f, sub_neg_eq_add] at h
  linarith only [h]

private theorem parallelogram_le (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 ≤ 2 * (p z ^ 2 + p w ^ 2) := by
  let t := p (z + w)
  let u := p (z - w)
  have h (x y : V) : p (x + y) ^ 2 ≤ 2 * (p x ^ 2 + p y ^ 2) := by
    have he := pow_le_pow_left₀ (apply_nonneg p _) (map_add_le_add p x y) 2
    linarith only [he, sq_nonneg (p x - p y)]
  rcases (apply_nonneg p (z + w)).eq_or_lt with ht | ht
  · simpa [← ht, sub_eq_add_neg] using h z (-w)
  rcases (apply_nonneg p (z - w)).eq_or_lt with hu | hu
  · simpa [← hu] using h z w
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ε / (2 * (t + u)) := div_pos hε (by unfold t u; positivity)
  obtain ⟨x, hx⟩ := gain p z w hd
  obtain ⟨y, hy⟩ := gain p z (-w) hd
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hy
  have he := div_mul_cancel₀ ε (show 2 * (t + u) ≠ 0 by unfold t u; positivity)
  dsimp only [t, u] at hx hy he
  linarith only [he, mul_le_mul_of_nonneg_left hx ht.le, mul_le_mul_of_nonneg_left hy hu.le,
    gain_bound p hc x y z w ht hu]

theorem parallelogram_of_cuts (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 = 2 * (p z ^ 2 + p w ^ 2) := by
  refine le_antisymm (parallelogram_le p hc z w) ?_
  have h := parallelogram_le p hc (z + w) (z - w)
  rw [show z + w + (z - w) = (2 : ℝ) • z by module, show z + w - (z - w) = (2 : ℝ) • w by module,
    scale p (by norm_num), scale p (by norm_num)] at h
  linarith

end Unification.OmegaNetworks.Routing
end

/-!
# Geodesic sectors

Two rays from a common origin whose equal-time distances grow linearly
span an affine quadrant. Only convexity along geodesics is used here.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

variable {Y : Type*} [PseudoMetricSpace Y]

def Divides (t : Fraction) (x y z : Y) : Prop :=
  dist x z = t.val * dist x y ∧ dist z y = (1 - t.val) * dist x y

def Busemann (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y m a b n : Y), Divides t x y m → Divides t a b n →
    dist m n ≤ (1 - t.val) * dist x a + t.val * dist y b

def Segments (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y : Y), ∃ m, Divides t x y m

theorem Divides.of_le {t : Fraction} {x y z : Y} (hx : dist x z ≤ t.val * dist x y)
    (hy : dist z y ≤ (1 - t.val) * dist x y) : Divides t x y z := by
  have h := dist_triangle x z y
  constructor <;> linarith

theorem Divides.same (t : Fraction) (x : Y) : Divides t x x x := by simp [Divides]

theorem Busemann.unique (h : Busemann Y) {t : Fraction} {x y z w : Y}
    (hz : Divides t x y z) (hw : Divides t x y w) : dist z w = 0 := by
  refine le_antisymm ?_ dist_nonneg
  simpa using h t _ _ _ _ _ _ hz hw

theorem Divides.replace {t : Fraction} {x y z w : Y} (h : Divides t x y z)
    (he : dist z w = 0) : Divides t x y w := by
  apply Divides.of_le
  · linarith [h.1, dist_triangle x z w]
  · rw [dist_comm] at he
    linarith [h.2, dist_triangle w z y]

def mix {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fraction) (x y : V) : V :=
  (1 - t.val) • x + t.val • y

abbrev Coord := ℝ × ℝ

def AffineSector (F : Coord → Y) : Prop :=
  ∀ (t : Fraction) (x y : Coord), 0 ≤ x → 0 ≤ y → Divides t (F x) (F y) (F (mix t x y))

def Ray (f : ℝ → Y) (A : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t| * A

theorem Ray.divides {f : ℝ → Y} {A s t : ℝ} (hf : Ray f A)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u : Fraction) : Divides u (f s) (f t) (f (mix u s t)) := by
  have hm : 0 ≤ mix u s t := add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) hs)
    (mul_nonneg u.2.1 ht)
  rw [Divides, hf _ _ hs hm, hf _ _ hm ht, hf _ _ hs ht]
  have eq : s - mix u s t = u.val * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  have eq' : mix u s t - t = (1 - u.val) * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  rw [eq, eq', abs_mul, abs_mul, abs_of_nonneg u.2.1, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
  exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

private def weight (v : Coord) : ℝ := v.1 + v.2

private theorem mix_pos (t : Fraction) {x y : Coord} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix t x y :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hx) (smul_nonneg t.2.1 hy)

/-- Boundary values are preserved up to zero distance, since the
ambient metric need not separate points. -/
theorem exists_sector (h : Busemann Y) (hs : Segments Y)
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) :
    ∃ F : Coord → Y, AffineSector F ∧
      ∀ r, 0 ≤ r → dist (F (r, 0)) (a r) = 0 ∧ dist (F (0, r)) (b r) = 0 := by
  have hw (v : Coord) (hv : 0 ≤ v) : 0 ≤ weight v := add_nonneg hv.1 hv.2
  have hn (v : Coord) (hv : 0 ≤ v) : ∃ t : Fraction, t.val * weight v = v.2 := by
    rcases (hw v hv).eq_or_lt with hz | hp
    · have hv₁ : 0 ≤ v.1 := hv.1
      have hv₂ : 0 ≤ v.2 := hv.2
      exact ⟨⟨0, by norm_num, by norm_num⟩, by unfold weight at hz; dsimp; linarith⟩
    refine ⟨⟨v.2 / weight v, div_nonneg hv.2 hp.le, (div_le_one hp).mpr ?_⟩,
      div_mul_cancel₀ _ hp.ne'⟩
    exact le_add_of_nonneg_left hv.1
  let s := fun v : Coord => if hv : 0 ≤ v then (hn v hv).choose else ⟨0, by norm_num, by norm_num⟩
  let F := fun v => (hs (s v) (a (weight v)) (b (weight v))).choose
  have hF (v : Coord) : Divides (s v) (a (weight v)) (b (weight v)) (F v) :=
    (hs _ _ _).choose_spec
  have he' (v : Coord) (hv : 0 ≤ v) :
      dist (a (weight v)) (F v) = v.2 * c ∧ dist (F v) (b (weight v)) = v.1 * c := by
    have heq : (s v).val * weight v = v.2 := by
      simp only [s, dite_eq_left hv]
      exact (hn v hv).choose_spec
    have hh := hF v
    unfold Divides at hh
    rw [he _ (hw _ hv)] at hh
    constructor
    · rw [hh.1, ← mul_assoc, heq]
    · rw [hh.2, ← mul_assoc, sub_mul, one_mul, heq, weight, add_sub_cancel_right]
  refine ⟨F, ?_, ?_⟩
  · intro t x y hx hy
    let v := mix t x y
    have hv := mix_pos t hx hy
    have eq : weight v = mix t (weight x) (weight y) := by
      change (1 - t.val) * x.1 + t.val * y.1 + ((1 - t.val) * x.2 + t.val * y.2) =
        (1 - t.val) * (x.1 + x.2) + t.val * (y.1 + y.2)
      ring
    obtain ⟨m, hm⟩ := hs t (F x) (F y)
    have h₁ := h t _ _ _ _ _ _ (ha.divides (hw _ hx) (hw _ hy) t) hm
    have h₂ := h t _ _ _ _ _ _ hm (hb.divides (hw _ hx) (hw _ hy) t)
    rw [← eq, (he' x hx).1, (he' y hy).1] at h₁
    rw [← eq, (he' x hx).2, (he' y hy).2] at h₂
    apply hm.replace
    apply h.unique _ (hF v)
    apply Divides.of_le
    · rw [← (hF v).1, (he' _ hv).1]
      change _ ≤ ((1 - t.val) * x.2 + t.val * y.2) * c
      linarith
    · rw [← (hF v).2, (he' _ hv).2]
      change _ ≤ ((1 - t.val) * x.1 + t.val * y.1) * c
      linarith
  · intro r hr
    constructor
    · simpa [weight, dist_comm] using (he' (r, 0) ⟨hr, le_rfl⟩).1
    · simpa [weight] using (he' (0, r) ⟨le_rfl, hr⟩).2

end Unification.OmegaNetworks.Routing
end

/-!
# Four-terminal wire prices from shifted crossings

Each summand of the crossing moves to the two centers of its cut.
There its separated factorization costs a single wire. All placements
allow coincidences, including at the two centers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral

private abbrev Role := Bool ⊕ Bool
private abbrev leg (a b : ℕ) : Role → Type := Sum.elim (fun _ => Fin a) (fun _ => Fin b)
private instance (a b : ℕ) : ∀ s, Fintype (leg a b s) :=
  Sum.rec (fun _ => inferInstanceAs (Fintype (Fin a))) (fun _ => inferInstanceAs (Fintype (Fin b)))

variable {K : Type} [Field K] {a b r : ℕ}

private abbrev Row (a b : ℕ) := ∀ s, leg a b s

private def ind (i i' : Fin a) (j j' : Fin b) : K :=
  if i = i' ∧ j = j' then 1 else 0

private def matchRow (a b : ℕ) (x : Row a b) : K :=
  ind (a := a) (b := b) (x (.inl true)) (x (.inl false)) (x (.inr true)) (x (.inr false))

private abbrev pairWire (K : Type) [Field K] (a b : ℕ) : Raw K Role where
  leg := leg a b
  term := Fin a × Fin b
  factor i s := match s with
    | .inl _ => fun (x : Fin a) => if x = i.1 then 1 else 0
    | .inr _ => fun (x : Fin b) => if x = i.2 then 1 else 0

private theorem pairWire_coeff (x : Row a b) : (pairWire K a b).coeff x = matchRow a b x := by
  unfold Raw.coeff
  erw [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool]
  have key (i i' : Fin a) (j j' : Fin b) :
      (∑ p : Fin a, ∑ q : Fin b,
        ((if i = p then (1 : K) else 0) * (if i' = p then 1 else 0)) *
          ((if j = q then 1 else 0) * (if j' = q then 1 else 0))) = ind i i' j j' := by
    rw [← Finset.sum_mul_sum]
    by_cases h : i = i' <;> simp [mul_ite, ind, h]
  exact key _ _ _ _

private theorem crossing_pair :
    Tensor.wire K (.inl true : Role) (.inl false) a *
      Tensor.wire K (.inr true) (.inr false) b ≤
        Tensor.ofRaw (Raw.ofTable (leg a b) (matchRow a b)) := by
  have e : pairWire K a b ≈ Raw.ofTable (leg a b) (matchRow a b) :=
    Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
      (pairWire_coeff x).trans (Raw.coeff_ofTable _ _ x).symm
  rw [← Tensor.ofRaw_eq e]
  refine Raw.Restricts.rows (Equiv.refl _) ?_
  intro s x
  change Fin a × Fin b at x
  cases s with
  | inl s =>
    by_cases h : x.2.val = 0
    · refine .inl ⟨x.1, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inl s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then 1 else 0) =
        if x.1 = i.1 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change _ * (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then (1 : K) else 0) = 0
      simp [Raw.port, Fin.ext_iff, h]
  | inr s =>
    by_cases h : x.1.val = 0
    · refine .inl ⟨x.2, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inr s : Role) i.2 then 1 else 0) =
        if x.2 = i.2 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) * _ = 0
      simp [Raw.port, Fin.ext_iff, h]

private def cut (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (x : Row a b) : K :=
  ∑ j, A (x (.inl true)) (x (.inr σ)) j * B (x (.inl false)) (x (.inr (!σ))) j

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem cut_price (f : Tensor K S →+* ℝ) (hf : Monotone f) (s : Role → S)
    (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (z z' : S) :
    f (Tensor.place s (Tensor.ofRaw (Raw.ofTable (leg a b) (cut σ A B)))) ≤
      f (Tensor.wire K z z' r) *
        (f (Tensor.wire K (s (.inl true)) z a) * f (Tensor.wire K (s (.inl false)) z' a) *
          (f (Tensor.wire K (s (.inr σ)) z b) * f (Tensor.wire K (s (.inr (!σ))) z' b))) := by
  let X := Raw.ofTable (leg a b) (cut σ A B)
  let G (s : Role) := s = .inl true ∨ s = .inr σ
  let c (s : Role) := if G s then z else z'
  have h : Tensor.place c (Tensor.ofRaw X) ≤ Tensor.wire K z z' r := by
    let L j (x : Row a b) := A (x (.inl true)) (x (.inr σ)) j
    let R j (x : Row a b) := B (x (.inl false)) (x (.inr (!σ))) j
    have hL j x y (h : ∀ i, G i → x i = y i) : L j x = L j y := by
      unfold L
      rw [h _ (Or.inl rfl), h _ (Or.inr rfl)]
    have hR j x y (h : ∀ i, ¬ G i → x i = y i) : R j x = R j y := by
      unfold R
      rw [h (.inl false) (by simp [G]), h (.inr (!σ)) (by cases σ <;> simp [G])]
    simpa only [Fintype.card_fin] using
      Tensor.separated_le (leg a b) (cut σ A B) G L R (fun _ => rfl) hL hR z z'
  let W := ∏ i, Tensor.wire K (c i) (s i) (Fintype.card (X.leg i))
  have hm := hf (Tensor.transport X c s)
  change f (Tensor.place s (Tensor.ofRaw X)) ≤ f (Tensor.place c (Tensor.ofRaw X) * W) at hm
  rw [map_mul] at hm
  have hW : 0 ≤ f W := by simpa using hf (Tensor.zero_le W)
  refine (hm.trans (mul_le_mul_of_nonneg_right (hf h) hW)).trans_eq ?_
  congr 1
  unfold W
  rw [map_prod, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_bool]
  have hl (i : Bool) : Fintype.card (X.leg (.inl i)) = a := Fintype.card_fin _
  have hr (i : Bool) : Fintype.card (X.leg (.inr i)) = b := Fintype.card_fin _
  simp only [hl, hr]
  cases σ <;> simp [c, G, Tensor.wire_comm, mul_comm]

private def pairValue (f : Tensor K S →+* ℝ) (x x' y y' z z' : S) (a b r : ℕ) :=
  f (Tensor.wire K z z' r) *
    (f (Tensor.wire K x z a) * f (Tensor.wire K x' z' a) *
      (f (Tensor.wire K y z b) * f (Tensor.wire K y' z' b)))

private theorem crossing_price (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' w w' : S) {p q : ℕ} (h : Sphere.Crossing K a b p q) :
    f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      pairValue f x x' y y' z z' a b p + pairValue f x x' y' y w w' a b q := by
  obtain ⟨A, B, C, D, hab⟩ := h
  let s : Role → S := Sum.elim (fun i => if i then x else x') (fun j => if j then y else y')
  let V := fun i : Bool => if i then cut true A B else cut false C D
  have he (u : Row a b) : matchRow a b u = ∑ i : Bool, (1 : K) * V i u := by
    rw [Fintype.sum_bool, one_mul, one_mul]
    exact hab _ _ _ _
  have hv := Tensor.span_le (leg a b) (matchRow a b) V (fun _ => 1) he
  rw [Fintype.sum_bool] at hv
  have H := hf ((Tensor.place_mono s (crossing_pair.trans hv)).trans (Tensor.place_add_le s _ _))
  rw [Tensor.place_mul, Tensor.place_wire, Tensor.place_wire, f.map_mul, f.map_add] at H
  exact H.trans (add_le_add (cut_price f hf s true A B z z') (cut_price f hf s false C D w w'))

private theorem crossing_trim {p q a' b' : ℕ} (h : Sphere.Crossing K a b p q)
    (ha : a' ≤ a) (hb : b' ≤ b) : Sphere.Crossing K a' b' p q := by
  obtain ⟨A, B, C, D, H⟩ := h
  let L {r : ℕ} (M : Fin a → Fin b → Fin r → K) (i : Fin a') (j : Fin b') :=
    M (Fin.castLE ha i) (Fin.castLE hb j)
  refine ⟨L A, L B, L C, L D, fun i i' j j' => ?_⟩
  simpa [L] using H (Fin.castLE ha i) (Fin.castLE ha i') (Fin.castLE hb j) (Fin.castLE hb j')

private theorem log_bound {v : ℝ} (hv : 0 ≤ v) :
    let a := ⌈Real.exp v⌉₊
    v ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ v + 1 := by
  have hp := Real.exp_pos v
  have ha := Nat.le_ceil (Real.exp v)
  constructor
  · simpa using Real.log_le_log hp ha
  · apply (Real.log_le_iff_le_exp (hp.trans_le ha)).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one hp.le
    have h₁ := Real.add_one_le_exp v
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hp.le
    linarith

omit [Nonempty S] in
private theorem finite_cut (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' : S) {t u α n : ℝ} (ht : 0 ≤ t * n) (hu : 0 ≤ u * n)
    (ha : a = ⌈Real.exp (t * n)⌉₊) (hb : b = ⌈Real.exp (u * n)⌉₊)
    (hr : 0 < r) (hr' : (r : ℝ) ≤ Real.exp (α * n))
    (h : f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      2 * pairValue f x x' y y' z z' a b r) :
    let d := Tensor.dist f
    n * (t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z') ≤ 5 := by
  have ha' : 0 < a := by rw [ha]; positivity
  have hb' : 0 < b := by rw [hb]; positivity
  have pos (v w : S) (m : ℕ) (hm : 0 < m) : 0 < f (Tensor.wire K v w m) := by
    rw [Tensor.price_wire f hf v w hm]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have H := Real.log_le_log (mul_pos (pos _ _ _ ha') (pos _ _ _ hb')) h
  unfold pairValue at H
  have h₀ := pos z z' _ hr
  have h₁ := pos x z _ ha'
  have h₂ := pos x' z' _ ha'
  have h₃ := pos y z _ hb'
  have h₄ := pos y' z' _ hb'
  have h₅ := pos x x' _ ha'
  have h₆ := pos y y' _ hb'
  simp (disch := positivity) only [Real.log_mul] at H
  have L (v w : S) (m : ℕ) (hm : 0 < m) :
      Real.log (f (Tensor.wire K v w m)) = Tensor.dist f v w * Real.log m := by
    rw [Tensor.price_wire f hf v w hm, Real.log_rpow (Nat.cast_pos.mpr hm)]
  have cost (v w : S) {m : ℕ} {l : ℝ} (hl : 0 ≤ l) (hm : m = ⌈Real.exp l⌉₊) :
      Tensor.dist f v w * l ≤ Real.log (f (Tensor.wire K v w m)) ∧
      Real.log (f (Tensor.wire K v w m)) ≤ Tensor.dist f v w * l + 1 := by
    rw [L _ _ _ (by rw [hm]; positivity), hm]
    obtain ⟨hl, hu⟩ := log_bound hl
    have hpos := Tensor.dist_nonneg f hf v w
    refine ⟨mul_le_mul_of_nonneg_left hl hpos, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu hpos, Tensor.dist_le_one f hf v w]
  have h₇ : Real.log (f (Tensor.wire K z z' r)) ≤ Tensor.dist f z z' * (α * n) := by
    rw [L _ _ _ hr]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mpr hr')
      (Tensor.dist_nonneg f hf _ _)
  dsimp only
  linarith only [H, h₇, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    (cost x x' ht ha).1, (cost y y' hu hb).1, (cost x z ht ha).2,
    (cost x' z' ht ha).2, (cost y z hu hb).2, (cost y' z' hu hb).2]

/-- Remove the constant loss by using arbitrarily large shifted crossings. -/
theorem shifted_metric (H : Sphere.ShiftedCrossing K) (f : Tensor K S →+* ℝ)
    (hf : Monotone f) : CutBound (Tensor.dist f) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hquad
  by_contra! h
  let d := Tensor.dist f
  let v := t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z'
  let v' := t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) - β * d w w'
  have hv : 0 < v := sub_pos.mpr h.1
  have hv' : 0 < v' := sub_pos.mpr h.2
  obtain ⟨n, a, b, p, q, hn, hp, hq, ha, hb, hp', hq', hx⟩ :=
    H t u α β ht hu hα hβ hquad (max (6 / v) (6 / v'))
  have h₁ := (div_le_iff₀ hv).mp ((le_max_left _ _).trans hn)
  have h₂ := (div_le_iff₀ hv').mp ((le_max_right _ _).trans hn)
  have hn' : 0 ≤ n := (div_pos (by norm_num : (0 : ℝ) < 6) hv).le.trans ((le_max_left _ _).trans hn)
  have ht' := mul_nonneg ht.le hn'
  have hu' := mul_nonneg hu.le hn'
  have h₃ := crossing_price f hf x x' y y' z z' w w'
    (crossing_trim hx (Nat.ceil_le.mpr ha) (Nat.ceil_le.mpr hb))
  have split (a b c : ℝ) (h : a ≤ b + c) : a ≤ 2 * b ∨ a ≤ 2 * c := by
    by_contra! he
    linarith
  rcases split _ _ _ h₃ with hl | hr
  · have hu := finite_cut f hf x x' y y' z z' ht' hu' rfl rfl hp hp' hl
    change n * v ≤ 5 at hu
    linarith
  · rw [Tensor.wire_comm K y y'] at hr
    have hu := finite_cut f hf x x' y' y w w' ht' hu' rfl rfl hq hq' hr
    dsimp only at hu
    rw [Tensor.dist_comm f y' y] at hu
    unfold v' d at h₂
    linarith only [hu, h₂]

end Unification.OmegaNetworks.Routing
end

/-! # Removing polynomial overhead from tensor-power inequalities -/

namespace Unification.OmegaNetworks.TensorSpectrum

open Filter Asymptotics

/-- Remove a fixed real polynomial overhead from an inequality valid for every
positive tensor power. This statement includes zero exponential bases. -/
theorem le_of_pow_le_polynomial_mul_pow
    (A B C q : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hC : 0 < C) (_hq : 0 ≤ q)
    (h : ∀ N : ℕ, 1 ≤ N →
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N) : B ≤ A := by
  by_contra hnot
  have hAB : A < B := lt_of_not_ge hnot
  have hBpos : 0 < B := hA.trans_lt hAB
  obtain ⟨k, hqk⟩ := exists_nat_ge q
  have hnorm : ‖A‖ < B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hAB
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ‖(C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N)‖ ≤
        (1 / 2 : ℝ) * ‖B ^ N‖ :=
    ((isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt k hnorm).const_mul_left
      (C * (2 : ℝ) ^ k)).def (by norm_num)
  obtain ⟨N, hN, hsmallN⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : ((N : ℝ) + 1) ^ q ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
    calc
      ((N : ℝ) + 1) ^ q ≤ ((N : ℝ) + 1) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hqk
      _ = ((N : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      _ ≤ (2 * (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
  have hlarge : B ^ N ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    calc
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N := h N hN
      _ ≤ C * ((2 : ℝ) ^ k * (N : ℝ) ^ k) * A ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le)
          (pow_nonneg hA N)
      _ = (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by ring
  have hnonneg : 0 ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    positivity
  have hsmall' : (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) ≤
      (1 / 2 : ℝ) * B ^ N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (pow_nonneg hBpos.le N)] using hsmallN
  have hBN : 0 < B ^ N := pow_pos hBpos N
  linarith

end Unification.OmegaNetworks.TensorSpectrum

/-!
# Normalization after changing the marked sites

Placement preserves products but may lose additivity. Its action on
full diagonals determines an exponent. Taking the inverse power restores
additivity, as the binomial expansion has only linearly many types.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T]

theorem ordinary_mono {D E : ℝ} (h : D ≤ E) : ordinary K S D ⊆ ordinary K S E := by
  rintro P ⟨d, ⟨hd, hd'⟩, f, hf, rfl⟩
  exact ⟨d, ⟨hd, hd'.trans h⟩, f, hf, rfl⟩

private theorem linear_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + 1 : ℝ) * b ^ n) : a ≤ b :=
  TensorSpectrum.le_of_pow_le_polynomial_mul_pow b a 1 1 hb ha zero_lt_one zero_le_one
    (fun n _ => by simpa only [Real.rpow_one, one_mul] using h n)

theorem normalize_hom {R : Type*} [CommSemiring R] [PartialOrder R]
    (hadd : ∀ x y z : R, x ≤ y → x + z ≤ y + z) (hz0 : ∀ x : R, 0 ≤ x)
    (g : R →* ℝ)
    (hm : Monotone g) (hz : g 0 = 0) (ha : ∀ a b, g (a + b) ≤ g a + g b)
    {p : ℝ} (hp : 0 < p) (hn : ∀ n : ℕ, g n = (n : ℝ) ^ p) :
    ∃ f : R →+* ℝ, Monotone f ∧ ∀ a, f a = g a ^ p⁻¹ := by
  have h0 (a) : 0 ≤ g a := hz ▸ hm (hz0 a)
  let j : R →* ℝ :=
    { toFun := fun a => g a ^ p⁻¹
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' := fun a b => by rw [g.map_mul, Real.mul_rpow (h0 a) (h0 b)] }
  have j0 (a) : 0 ≤ j a := Real.rpow_nonneg (h0 a) _
  have jm : Monotone j := fun a _ h =>
    Real.rpow_le_rpow (h0 a) (hm h) (inv_nonneg.mpr hp.le)
  have jn (n : ℕ) : j n = (n : ℝ) := by
    change g n ^ p⁻¹ = _
    rw [hn, Real.rpow_rpow_inv (Nat.cast_nonneg _) hp.ne']
  have sum_le (U : Finset ℕ) (A : ℕ → R) :
      g (∑ i ∈ U, A i) ≤ ∑ i ∈ U, g (A i) := by
    induction U using Finset.induction_on with
    | empty => simp [hz]
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ha _ _).trans (add_le_add le_rfl ih)
  have ja (x y : R) : j (x + y) = j x + j y := by
    let A (n i : ℕ) := x ^ i * y ^ (n - i) * (n.choose i : R)
    let U (n : ℕ) := Finset.range (n + 1)
    have e (n : ℕ) : (x + y) ^ n = ∑ i ∈ U n, A n i := add_pow x y n
    have e' (n : ℕ) : (j x + j y) ^ n = ∑ i ∈ U n, j (A n i) := by
      simp only [A, U, j.map_mul, map_pow, jn, add_pow]
    have hs := add_nonneg (j0 x) (j0 y)
    apply le_antisymm
    · apply (Real.rpow_inv_le_iff_of_pos (h0 _) hs hp).mpr
      apply linear_loss (h0 _) (Real.rpow_nonneg hs _)
      intro n
      rw [← map_pow, e, Real.rpow_pow_comm hs]
      refine (sum_le _ _).trans ?_
      have hl (i : ℕ) (hi : i ∈ U n) : g (A n i) ≤ ((j x + j y) ^ n) ^ p := by
        apply (Real.rpow_inv_le_iff_of_pos (h0 _) (pow_nonneg hs n) hp).mp
        change j (A n i) ≤ _
        rw [e']
        exact Finset.single_le_sum (fun i _ => j0 (A n i)) hi
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
    · apply linear_loss hs (j0 _)
      intro n
      rw [e', ← map_pow, e]
      have hl (i : ℕ) (hi : i ∈ U n) : j (A n i) ≤ j (∑ t ∈ U n, A n t) := by
        apply jm
        rw [← Finset.add_sum_erase (U n) (A n) hi, add_comm]
        exact (zero_add _).symm.trans_le (hadd 0 _ (A n i) (hz0 _))
      simpa [U, nsmul_eq_mul] using Finset.sum_le_card_nsmul (U n) _ _ hl
  exact ⟨{ j with map_add' := ja, map_zero' := by simpa using jn 0 }, jm, fun _ => rfl⟩

open scoped NNReal in
theorem zero_ordinary [Nontrivial S] {D : ℝ} (hD : 0 ≤ D) :
    (0 : Tensor K S → ℝ) ∈ ordinary K S D := by
  have h (a b : ℕ) (hab : (a : Tensor K S) ≤ b) : (a : ℝ≥0) ≤ b :=
    Nat.cast_le.mpr ((natCast_le_iff _ _).mp hab)
  obtain ⟨g, hg, _⟩ := Spectrum.extension add_le_add_right mul_le_mul_left zero_le
    one_le exists_bound (Nat.castRingHom (Tensor K S)) (Nat.castRingHom ℝ≥0) h
  exact ⟨0, ⟨le_rfl, hD⟩, NNReal.toRealHom.comp g, hg, funext fun _ => (zero_mul _).symm⟩

variable [DecidableEq S] [DecidableEq T]

private theorem diagonal_cost [Nonempty S] (x : S → T) (c : S)
    (f : Tensor K T →+* ℝ) (hf : Monotone f) :
    Real.log (f (place x (2 : Tensor K S))) / Real.log 2 ≤ ∑ i, dist f (x i) (x c) := by
  let A := Raw.shared K (Finset.univ : Finset S) 2
  have e : ofRaw A = 2 := shared_all K 2
  have h : ofRaw A ≠ 0 := by
    have hn := natCast_le (K := K) (S := S) (by decide : 1 ≤ 2)
    rw [Nat.cast_one, Nat.cast_ofNat, ← e] at hn
    exact fun hz => one_ne_zero (le_antisymm (hn.trans_eq hz) (zero_le _))
  let y := fun _ : S => x c
  have hy : place y (ofRaw A) = 1 := by
    change place y (shared K _ _) = _
    rw [place_shared, Finset.image_const Finset.univ_nonempty (x c)]
    simpa [wire] using wire_self K (x c) (n := 2) (by decide)
  have hd := (le_abs_self _).trans (price_transport f hf A h x y)
  rw [hy, e, map_one, Real.log_one, sub_zero] at hd
  have hc (s : S) : Fintype.card (A.leg s) = 2 := Fintype.card_fin 2
  rw [div_le_iff₀ (Real.log_pos (by norm_num)), Finset.sum_mul]
  simpa only [hc, Nat.cast_ofNat, y] using hd

variable [Nontrivial S]

/-- The scale on the marked sites is bounded by the total cost of moving
each leg of their binary diagonal to one common site. -/
theorem ordinary_restrict {D E : ℝ} {P : Tensor K T → ℝ}
    (hP : P ∈ ordinary K T D) (x : S → T)
    (he : ∀ i j, P (wire K (x i) (x j) 2) ≤ E) :
    (P ∘ place x) ∈ ordinary K S (E * Fintype.card S) := by
  obtain ⟨d, ⟨hd, _⟩, f, hf, rfl⟩ := hP
  let g : Tensor K S →* ℝ :=
    { toFun := fun A => f (place x A)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun A B => by rw [place_mul, f.map_mul] }
  have hm : Monotone g := hf.comp (place_mono x)
  have hz : g 0 = 0 := by change f (place x 0) = _; rw [place_zero, f.map_zero]
  have ha (a b) : g (a + b) ≤ g a + g b :=
    (hf (place_add_le x a b)).trans_eq (f.map_add _ _)
  have hu (n : ℕ) : g (n : Tensor K S) ≤ (n : ℝ) := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (ha _ _).trans (add_le_add ih g.map_one.le)
  obtain ⟨p, hp, _, hn⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative
    (fun n => g (n : Tensor K S))
    (fun _ _ _ _ => by rw [Nat.cast_mul, g.map_mul])
    (fun _ _ _ h => hm (natCast_le h))
    (fun n h => ⟨by simpa using hm (natCast_le h), hu n⟩)
  have ep : Real.log (g 2) / Real.log 2 = p := by
    have e := hn 2 (by decide)
    simp only [Nat.cast_ofNat] at e
    rw [e, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  let c := Classical.arbitrary S
  have hb : d * p ≤ E * Fintype.card S := calc
    _ ≤ d * ∑ i, dist f (x i) (x c) :=
      mul_le_mul_of_nonneg_left (ep ▸ diagonal_cost x c f hf) hd
    _ = ∑ i, d * dist f (x i) (x c) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : S, E := Finset.sum_le_sum fun i _ => he i c
    _ = _ := by simp [mul_comm]
  rcases hp.eq_or_lt with rfl | hp
  · have ez : values d f ∘ place x = 0 := by
      funext a
      change d * (Real.log (g a) / Real.log 2) = 0
      by_cases h : a = 0
      · simp [h, hz]
      obtain ⟨n, h'⟩ := exists_bound a
      have hl : 1 ≤ g a := by simpa using hm (one_le a h)
      have hh := hm (h'.trans (natCast_le (Nat.le_succ n)))
      rw [hn (n + 1) (by omega), Real.rpow_zero] at hh
      rw [le_antisymm hh hl, Real.log_one, zero_div, mul_zero]
    rw [ez]
    exact zero_ordinary (by simpa using hb)
  · have hn' (n : ℕ) : g n = (n : ℝ) ^ p := by
      cases n with
      | zero => simp [hz, Real.zero_rpow hp.ne']
      | succ n => exact hn _ (by omega)
    obtain ⟨j, hj, ej⟩ := normalize_hom add_le_add_right zero_le g hm hz ha hp hn'
    refine ⟨d * p, ⟨mul_nonneg hd hp.le, hb⟩, j, hj, ?_⟩
    funext a
    change d * (Real.log (g a) / Real.log 2) = d * p * (Real.log (j a) / Real.log 2)
    by_cases h : a = 0
    · simp [h, hz]
    have hg : 0 < g a := price_place_pos f hf x h
    rw [ej, Real.log_rpow hg, mul_assoc, ← mul_div_assoc p, ← mul_assoc p,
      mul_inv_cancel₀ hp.ne', one_mul]

end Unification.OmegaNetworks.Spectral.Tensor
end

/-! # Limits of spectral wire metrics -/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Filter Topology

def WireModels (K Y : Type) [Field K] [PseudoMetricSpace Y] : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (z : B → Y) (D : ℝ),
    0 < D → (∀ i j, dist (z i) (z j) ≤ D) →
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = dist (z i) (z j)

namespace WireModels
variable {K X Y B : Type} [Field K] [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem point [Fintype B] [DecidableEq B] [Nontrivial B] (h : WireModels K Y) (z : B → Y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor K B →+* ℝ, Monotone f ∧
      ∀ i j, dist (z i) (z j) = d * Tensor.dist f i j := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : B × B => dist (z p.1) (z p.2))).bddAbove
  have hb (i j : B) : dist (z i) (z j) ≤ max D 1 := (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  obtain ⟨P, hP, he⟩ := h B z _ (zero_lt_one.trans_le (le_max_right _ _)) hb
  have hp : P ∈ Tensor.ordinary K B (max D 1 * Fintype.card B) := by
    rcases hP with rfl | hp
    · exact Tensor.zero_ordinary (by positivity)
    · exact hp
  obtain ⟨d, hd, f, hf, rfl⟩ := hp
  exact ⟨d, hd.1, f, hf, fun i j => (he i j).symm⟩

theorem busemann (h : WireModels K Y) : Busemann Y := by
  intro t x y m a b n hx ha
  let z := ![x, y, m, a, b, n]
  obtain ⟨d, hd, f, hf, he⟩ := point h z
  change Divides t (z 0) (z 1) (z 2) at hx
  change Divides t (z 3) (z 4) (z 5) at ha
  change dist (z 2) (z 5) ≤ (1 - t.val) * dist (z 0) (z 3) + t.val * dist (z 1) (z 4)
  simp only [Divides, he] at hx ha ⊢
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have cancel {u v w : ℝ} (h : d * u = w * (d * v)) : u = w * v :=
    mul_left_cancel₀ hd.ne' (h.trans (mul_left_comm _ _ _))
  have H := Tensor.busemann f hf (cancel hx.1) (cancel hx.2) (cancel ha.1) (cancel ha.2)
  linarith only [mul_le_mul_of_nonneg_left H hd.le]

theorem cuts (h : WireModels K Y) (hc : Sphere.ShiftedCrossing K) : CutBound (dist : Y → Y → ℝ) := by
  intro x x' y y' z z' w w' t u α β ht hu ha hb hq
  let e := ![x, x', y, y', z, z', w, w']
  obtain ⟨d, hd, f, hf, he⟩ := point h e
  have H := shifted_metric hc f hf 0 1 2 3 4 5 6 7 t u α β ht hu ha hb hq
  rcases H with h | h
  · left
    change t * (dist (e 0) (e 1) - dist (e 0) (e 4) - dist (e 1) (e 5)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 4) - dist (e 3) (e 5)) ≤ α * dist (e 4) (e 5)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]
  · right
    change t * (dist (e 0) (e 1) - dist (e 0) (e 6) - dist (e 1) (e 7)) +
      u * (dist (e 2) (e 3) - dist (e 2) (e 7) - dist (e 3) (e 6)) ≤ β * dist (e 6) (e 7)
    simp only [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]

/-- Finite models persist under pointwise limits of rescaled distances. -/
theorem limit (h : WireModels K X) (u : Ultrafilter ℕ) (x : ℕ → Y → X)
    (hh : ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (x n a) (x n b))
      (u : Filter ℕ) (𝓝 (dist a b))) : WireModels K Y := by
  intro B _ _ _ z D _ hz
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨0, Or.inl rfl, fun i j => ?_⟩
    rw [Subsingleton.elim i j, dist_self]
    rfl
  choose d hd f hf he using fun n => point h (x n ∘ z)
  let P (n : ℕ) := Tensor.values (((n : ℝ) + 1) * d n) (f n)
  have hp (n : ℕ) : P n ∈ Tensor.ordinary K B (((n : ℝ) + 1) * d n) :=
    ⟨_, ⟨mul_nonneg (by positivity) (hd n), le_rfl⟩, f n, hf n, rfl⟩
  have hw (i j : B) : Tendsto (fun n => P n (Tensor.wire K i j 2))
      (u : Filter ℕ) (𝓝 (dist (z i) (z j))) := by
    refine (hh _ _).congr' (Eventually.of_forall fun n => ?_)
    change ((n : ℝ) + 1) * dist ((x n ∘ z) i) ((x n ∘ z) j) =
      ((n : ℝ) + 1) * d n * Tensor.dist (f n) i j
    rw [he, mul_assoc]
  have hb : ∀ᶠ n in (u : Filter ℕ), P n ∈ Tensor.ordinary K B ((D + 1) * Fintype.card B) := by
    have hd : ∀ᶠ n in (u : Filter ℕ), ∀ i j, P n (Tensor.wire K i j 2) ≤ D + 1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hw i j).eventually (eventually_le_nhds ((hz i j).trans_lt (lt_add_one D)))
    filter_upwards [hd] with n hn
    simpa only [Function.comp_def, Tensor.place_id] using Tensor.ordinary_restrict (hp n) id hn
  obtain ⟨Q, hQ, hq⟩ := (Tensor.compact_ordinary _).ultrafilter_le_nhds'
    (u.map P) (Filter.mem_map.mpr hb)
  have eq (i j : B) : Q (Tensor.wire K i j 2) = dist (z i) (z j) :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hq _) (hw i j)
  refine ⟨Q, Or.inr ?_, eq⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (eq i j).le.trans (hz i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

end WireModels
end Unification.OmegaNetworks.Routing
end

/-!
# Compatible prices from finite wire models

For fixed marks, the possible compatible prices on them form a
directed family of compact sets as further names are prescribed.
Extension of scalars therefore only needs to preserve wire models.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor
open scoped NNReal

variable {K L S : Type} [Field K] [Field L] [Fintype S] [DecidableEq S]

theorem map_wire (φ : K →+* L) (x y : S) (n : ℕ) :
    map φ (wire K x y n) = wire L x y n := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s j => ?_
  change Fin n at i j
  change φ (if j = Raw.port {x, y} s i then 1 else 0) = if j = Raw.port {x, y} s i then 1 else 0
  split <;> simp

omit [DecidableEq S] in
theorem extend_field_real [Nonempty S] [Algebra K L] (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  have h (A : Tensor K S) : 0 ≤ f A := by simpa using hf (zero_le A)
  let g : Tensor K S →+* ℝ≥0 :=
    { toFun := fun A => ⟨f A, h A⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  obtain ⟨p, hp, he⟩ := extend_field L g hf
  exact ⟨NNReal.toRealHom.comp p, hp, fun A => congrArg NNReal.toReal (he A)⟩

end Unification.OmegaNetworks.Spectral.Tensor

namespace Unification.OmegaNetworks.Routing
open Spectral Set

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

theorem WireModels.extend_field [PseudoMetricSpace Y] (h : WireModels K Y)
    (L : Type) [Field L] [Algebra K L] : WireModels L Y := by
  intro B _ _ _ z D hp hb
  obtain ⟨P, h | ⟨d, hd, f, hf, rfl⟩, he⟩ := h B z D hp hb
  · rw [h] at he
    exact ⟨0, Or.inl rfl, he⟩
  · obtain ⟨g, hg, eg⟩ := Tensor.extend_field_real (L := L) f hf
    refine ⟨Tensor.values d g, .inr ⟨d, hd, g, hg, rfl⟩, fun i j => ?_⟩
    rw [← he i j, Tensor.values, Tensor.values, ← eg, Tensor.map_wire]

variable [MetricSpace Y]

theorem SpectralSpace.wireModels (h : SpectralSpace K Y) : WireModels K Y := by
  intro B _ _ _ x D hd hb
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, .inl rfl, fun i j => by rw [Subsingleton.elim i j, dist_self]; rfl⟩
  obtain ⟨P, _, hp⟩ := h B x
  have hz (i j : B) := (hb i j).trans (show D ≤ 2 * D by linarith)
  obtain ⟨Q, hQ, _, eq⟩ := (hp D hd hb).2 B x (fun i j => by cases i <;> cases j <;> exact hz _ _)
  have he (i j : B) : Q (Tensor.wire K (.inl i) (.inl j) 2) = dist (x i) (x j) := eq _ _
  exact ⟨Q ∘ Tensor.place Sum.inl,
    .inr (Tensor.ordinary_restrict hQ Sum.inl fun i j => (he i j).le.trans (hb i j)),
    fun i j => by rw [Function.comp_apply, Tensor.place_wire, he]⟩

private structure More (Y : Type) where
  U : Type
  [finiteSites : Fintype U]
  [eqSites : DecidableEq U]
  [inh : Nonempty U]
  z : U → Y

attribute [instance] More.finiteSites More.eqSites More.inh

private instance (s : More Y) : Nontrivial (S ⊕ s.U) :=
  ⟨.inl (Classical.arbitrary _), .inr (Classical.arbitrary _), by simp⟩

private def feasible (x : S → Y) (s : More Y) : Set (Tensor K S → ℝ) :=
  {P | ∃ D Q, Q ∈ Tensor.ordinary K (S ⊕ s.U) D ∧ (∀ A, Q (Tensor.pad s.U A) = P A) ∧
    ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j)}

private theorem feasible_bound (x : S → Y) (s : More Y) {P : Tensor K S → ℝ}
    (h : P ∈ feasible x s) (E : ℝ) (he : ∀ i j, dist (Sum.elim x s.z i) (Sum.elim x s.z j) ≤ E) :
    ∃ Q ∈ Tensor.ordinary K (S ⊕ s.U) (E * Fintype.card (S ⊕ s.U)),
      (∀ A, Q (Tensor.pad s.U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
  obtain ⟨_, Q, hQ, hp, hw⟩ := h
  refine ⟨Q, ?_, hp, hw⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (hw i j).le.trans (he i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

omit [DecidableEq S] [Nonempty S] in
private theorem diameter_bound (z : S → Y) : ∃ D > 0, ∀ i j, dist (z i) (z j) ≤ D := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : S × S => dist (z p.1) (z p.2))).bddAbove
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _),
    fun i j => (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)⟩

private theorem feasible_compact (x : S → Y) (s : More Y) : IsCompact (feasible (K := K) x s) := by
  let z := Sum.elim x s.z
  obtain ⟨D, _, hd⟩ := diameter_bound z
  let V := Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) ∩
    {Q | ∀ i j, Q (Tensor.wire K i j 2) = dist (z i) (z j)}
  have hc : IsCompact V := by
    apply (Tensor.compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply _) continuous_const
  let p (Q : Tensor K (S ⊕ s.U) → ℝ) := Q ∘ Tensor.pad s.U
  have hp : feasible x s = p '' V := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, he, hw⟩ := feasible_bound x s h D hd
      exact ⟨Q, ⟨hQ, hw⟩, funext he⟩
    · rintro ⟨Q, ⟨hQ, hw⟩, rfl⟩
      exact ⟨_, Q, hQ, fun _ => rfl, hw⟩
  rw [hp]
  exact hc.image (continuous_pi fun _ => continuous_apply _)

private theorem feasible_mono (x : S → Y) (s t : More Y) (e : s.U → t.U)
    (he : ∀ i, t.z (e i) = s.z i) : feasible (K := K) x t ⊆ feasible x s := by
  rintro P ⟨_, Q, hQ, hp, hw⟩
  let f := Sum.map (id : S → S) e
  have hf (i) : Sum.elim x t.z (f i) = Sum.elim x s.z i := by
    cases i with
    | inl => rfl
    | inr => exact he _
  have H (i j) : Q (Tensor.wire K (f i) (f j) 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
    rw [hw, hf, hf]
  obtain ⟨D, _, hd⟩ := diameter_bound (Sum.elim x s.z)
  refine ⟨_, Q ∘ Tensor.place f, Tensor.ordinary_restrict hQ f (fun i j => (H i j).le.trans (hd i j)),
    fun A => ?_, fun i j => by rw [Function.comp_apply, Tensor.place_wire, H]⟩
  rw [Function.comp_apply, ← Tensor.place_inl, ← Tensor.place_comp,
    show f ∘ Sum.inl = Sum.inl from rfl, Tensor.place_inl, hp]

theorem WireModels.spectralSpace (h : WireModels K Y) : SpectralSpace K Y := by
  intro S _ _ _ x
  let V := feasible (K := K) x
  let _ : Nonempty (More Y) := ⟨⟨S, x⟩⟩
  have hc (s) := feasible_compact (K := K) x s
  have hn (s) : (V s).Nonempty := by
    obtain ⟨D, hd, hb⟩ := diameter_bound (Sum.elim x s.z)
    obtain ⟨Q, hQ, he⟩ := h _ _ D hd hb
    have ho : Q ∈ Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) :=
      hQ.elim (fun e => e.symm ▸ Tensor.zero_ordinary (by positivity)) id
    exact ⟨Q ∘ Tensor.pad s.U, _, Q, ho, fun _ => rfl, he⟩
  have hd : Directed (· ⊇ ·) V := by
    intro s t
    let u : More Y := ⟨s.U ⊕ t.U, Sum.elim s.z t.z⟩
    exact ⟨u, feasible_mono x s u Sum.inl fun _ => rfl, feasible_mono x t u Sum.inr fun _ => rfl⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V hd hn hc (fun s => (hc s).isClosed)
  have hp (s) := Set.mem_iInter.mp hP s
  refine ⟨P, ?_, fun D _ hD => ⟨hD, ?_⟩⟩
  · obtain ⟨_, Q, _, e, w⟩ := hp ⟨S, x⟩
    intro a b
    rw [← e, ← Tensor.place_inl, Tensor.place_wire]
    exact w _ _
  · intro U _ _ _ z hz
    exact feasible_bound x ⟨U, z⟩ (hp _) _ hz

theorem SpectralSpace.extend_field (h : SpectralSpace K Y) (L : Type) [Field L] [Algebra K L] :
    SpectralSpace L Y :=
  (h.wireModels.extend_field L).spectralSpace

end Unification.OmegaNetworks.Routing
end

section
/-!
# A supporting slope for the displacement profile

Minimize the distance to the fixed set plus a small linear tilt. This
gives a supporting line of strictly negative slope at the chosen
radius without differentiating the distance to the moving fixed set.
-/

namespace Unification.OmegaNetworks.Prices.Motion

open Filter Set
open scoped Topology

/-- Convexity at rational triples is enough for decreasing profiles. -/
def RationalSecants (R : ℝ → ℝ) : Prop :=
  ∀ a b c : ℚ, 0 < a → a < b → b < c →
    ((c : ℝ) - a) * R b ≤ ((c : ℝ) - b) * R a + ((b : ℝ) - a) * R c

theorem RationalSecants.real {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (c - a) * R b ≤ (c - b) * R a + (b - a) * R c := by
  obtain ⟨x, _, hx, lx⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨y, _, hy, ly⟩ := Real.exists_seq_rat_strictMono_tendsto b
  obtain ⟨z, _, hz, lz⟩ := Real.exists_seq_rat_strictAnti_tendsto c
  apply le_of_tendsto_of_tendsto ((lz.sub lx).mul_const (R b))
    (((lz.sub ly).mul_const (R a)).add ((ly.sub lx).mul_const (R c)))
  filter_upwards [lx.eventually_lt ly hab] with n hxy
  have hyz := (hy n).trans (hbc.trans (hz n))
  have hx0 := ha.trans (hx n)
  have hy0 := hx0.trans hxy
  have hc0 := (ha.trans hab).trans hbc
  have huv := h (x n) (y n) (z n) (by exact_mod_cast hx0)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  have h₁ := hm hy0 (ha.trans hab) (hy n).le
  have h₂ := hm ha hx0 (hx n).le
  have h₃ := hm hc0 (hc0.trans (hz n)) (hz n).le
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hxy.trans hyz).le)).trans
    (huv.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hyz.le))
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hxy.le))))

/-- Uniform two-sided little-o estimate at the onset of displacement. -/
def Kink (R : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
    |R (r + h) - k * max (-h) 0| ≤ ε * |h|

private theorem kink_of_support {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a r c : ℝ} (ha : 0 < a) (har : a < r) (hc : 0 < c)
    (hs : ∀ x ∈ Ico a r, c * (r - x) ≤ R x) (hz : ∀ x, r ≤ x → R x = 0) :
    ∃ k, 0 < k ∧ Kink R r k := by
  let q (x : ℝ) := R x / (r - x)
  let S := q '' Ico a r
  have hn : S.Nonempty := ⟨_, a, ⟨le_rfl, har⟩, rfl⟩
  have hb : c ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (hs x hx)
  let k := sInf S
  refine ⟨k, hc.trans_le (le_csInf hn hb), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := exists_lt_of_csInf_lt hn (show k < k + ε by linarith)
  refine ⟨r - x, sub_pos.mpr hx.2, fun v hv => ?_⟩
  rcases lt_or_ge v 0 with hv' | hv'
  · have hl : x < r + v := by linarith [(abs_lt.mp hv).1]
    have hu : r + v < r := by linarith
    have hlow := csInf_le (show BddBelow S from ⟨c, hb⟩)
      (show q (r + v) ∈ S from ⟨r + v, ⟨hx.1.trans hl.le, hu⟩, rfl⟩)
    have hhi : q (r + v) ≤ q x := by
      apply (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hx.2)).mpr
      have hd := h.real hm (ha.trans_le hx.1) hl hu
      rw [hz r le_rfl] at hd
      linarith only [hd]
    have lo := (le_div_iff₀ (sub_pos.mpr hu)).mp hlow
    have hi := (div_le_iff₀ (sub_pos.mpr hu)).mp (hhi.trans he.le)
    rw [abs_of_neg hv', max_eq_left (neg_nonneg.mpr hv'.le), abs_of_nonneg (by linarith)]
    linarith
  · rw [hz _ (by linarith), max_eq_right (neg_nonpos.mpr hv'), mul_zero, sub_zero, abs_zero]
    positivity

/-- Each radius t selects a profile R t vanishing from that radius on.
Its earlier values bound the change in the projection distance f. -/
theorem first_displacement {R : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hf : f b < f a)
    (hs : ∀ t ∈ Icc a b, RationalSecants (R t))
    (hm : ∀ t ∈ Icc a b, AntitoneOn (R t) (Ioi 0))
    (hz : ∀ t ∈ Icc a b, ∀ x, t ≤ x → R t x = 0)
    (hM : ∀ t ∈ Icc a b, R t (a / 2) ≤ M)
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      f t ≤ f s ∧ f s - f t ≤ R t s) :
    ∃ r ∈ Ioc a b, ∃ k : ℝ, 0 < k ∧ Kink (R r) r k := by
  let L := (|M| + 1) / (a / 2)
  have hL : 0 < L := by unfold L; positivity
  have bound {s t : ℝ} (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      f s - f t ≤ L * (t - s) := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    have H := (hs t ht).real (hm t ht) (half_pos ha) (by linarith [hs'.1]) hst
    rw [hz t ht t le_rfl, mul_zero, add_zero] at H
    obtain ⟨h₁, h₂⟩ := hp s hs' t ht hst.le
    have h₃ := mul_le_mul (show a / 2 ≤ t - a / 2 by linarith [ht.1]) h₂
      (sub_nonneg.mpr h₁) (show 0 ≤ t - a / 2 by linarith [ht.1])
    have h₄ := mul_le_mul_of_nonneg_left ((hM t ht).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (sub_nonneg.mpr hst.le)
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ha)]
    linarith only [H, h₃, h₄]
  have cont : ContinuousOn f (Icc a b) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε / L, div_pos hε hL, fun s hs' hst => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ hL] at hst
    rw [Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr (hp s hs' t ht h).1)]
      linarith only [bound hs' ht h, hst]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hp t ht s hs' h).1)]
      linarith only [bound ht hs' h, hst]
  let c := (f a - f b) / (2 * (b - a))
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have he : c * (2 * (b - a)) = f a - f b := div_mul_cancel₀ _ (by linarith)
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (show ContinuousOn (fun t => f t + c * t) _ from cont.add (continuousOn_const.mul continuousOn_id))
  have har : a < r := by
    rcases hr.1.eq_or_lt with rfl | h
    · have h : f a + c * a ≤ f b + c * b := hr' ⟨hab.le, le_rfl⟩
      linarith
    · exact h
  refine ⟨r, ⟨har, hr.2⟩, kink_of_support (hs r hr) (hm r hr) ha har hc ?_ (hz r hr)⟩
  intro x hx
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans hr.2⟩
  have hl : f r + c * r ≤ f x + c * x := hr' hx'
  linarith only [hl, (hp x hx' r hr hx.2.le).2]

end Unification.OmegaNetworks.Prices.Motion
end

/-!
# Finite realizations of geodesic expressions

Every finite set of expressions can be realized at one spectral point.
When a missing expression is added, all previously correct expressions
keep their original sites and prices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Tensor

def SpectralComparison (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : Tensor K S →+* ℝ),
    Monotone f → ∀ (a m b : S) (u : Fraction), Between f a m b u →
      ∀ z : S, Tensor.dist f m z ^ 2 ≤ (1 - u.val) * Tensor.dist f a z ^ 2 +
        u.val * Tensor.dist f b z ^ 2 - u.val * (1 - u.val) * Tensor.dist f a b ^ 2

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

structure TermModel (f : Tensor K S →+* ℝ) where
  Site : Type
  [finiteSites : Fintype Site]
  [decEq : DecidableEq Site]
  [inh : Nonempty Site]
  g : Tensor K Site →+* ℝ
  mono : Monotone g
  point : Term S → Site
  initial : ∀ A, g (place (point ∘ Term.mark) A) = f A

attribute [instance] TermModel.finiteSites TermModel.decEq TermModel.inh

namespace TermModel
variable {f : Tensor K S →+* ℝ}

def start (hf : Monotone f) : TermModel f where
  Site := S
  g := f
  mono := hf
  point
    | .mark i => i
    | .seg .. => Classical.arbitrary S
  initial A := congrArg f (place_id A)

def Valid (M : TermModel f) : Term S → Prop := Fits (values 1 M.g) M.point

omit [Nonempty S] in
theorem valid_iff (M : TermModel f) (t : Fraction) (a b : Term S) :
    M.Valid (.seg t a b) ↔ M.Valid a ∧ M.Valid b ∧
      Between M.g (M.point a) (M.point (.seg t a b)) (M.point b) t := by
  simp only [Valid, Fits, AtFraction, Between, gap, values, Tensor.dist, one_mul]

omit [Nonempty S] in
private theorem append (M : TermModel f) (t : Fraction) (a b : Term S)
    (ha : M.Valid a) (hb : M.Valid b) :
    ∃ N : TermModel f, N.Valid (.seg t a b) ∧ ∀ c, M.Valid c → N.Valid c := by
  classical
  let d := Term.seg t a b
  by_cases h : M.Valid d
  · exact ⟨M, h, fun _ h => h⟩
  obtain ⟨g, hg, he, hd, _⟩ := geodesic M.g M.mono
    (fun _ : Unit => M.point a) (fun _ => M.point b) t.2.1 t.2.2
  let p (c : Term S) : M.Site ⊕ Unit := if c = d then .inr () else .inl (M.point c)
  have pm : p ∘ Term.mark = Sum.inl ∘ (M.point ∘ Term.mark) := by
    funext i
    simp [p, d]
  let N : TermModel f :=
    { Site := M.Site ⊕ Unit, g := g, mono := hg, point := p
      initial := fun A => by rw [pm, place_comp, place_inl, he, M.initial] }
  have keep (c : Term S) (hc : M.Valid c) : N.point c = .inl (M.point c) :=
    ite_eq_right (fun hcd : c = d => h (hcd ▸ hc))
  have preserve (c : Term S) (hc : M.Valid c) : N.Valid c := by
    induction c with
    | mark => trivial
    | seg v s r ih ik =>
      obtain ⟨hs, hr, hu⟩ := (M.valid_iff v s r).mp hc
      refine (N.valid_iff v s r).mpr ⟨ih hs, ik hr, ?_⟩
      rw [keep _ hc, keep s hs, keep r hr]
      change Between g _ _ _ _
      simpa only [Between, dist_pad he] using hu
  refine ⟨N, (N.valid_iff t a b).mpr ⟨preserve a ha, preserve b hb, ?_⟩, preserve⟩
  rw [keep a ha, keep b hb]
  have hp : N.point d = .inr () := ite_eq_left rfl
  rw [hp]
  exact hd ()

omit [Nonempty S] in
private theorem add_term (a : Term S) (M : TermModel f) :
    ∃ N : TermModel f, N.Valid a ∧ ∀ b, M.Valid b → N.Valid b := by
  induction a generalizing M with
  | mark => exact ⟨M, trivial, fun _ h => h⟩
  | seg u a b ha hb =>
    obtain ⟨L, hL, hl⟩ := ha M
    obtain ⟨N, hN, hn⟩ := hb L
    obtain ⟨P, hp, keep⟩ := N.append u a b (hn a hL) hN
    exact ⟨P, hp, fun i hi => keep i (hn i (hl i hi))⟩

theorem exists_model (hf : Monotone f) (w : Finset (Term S)) :
    ∃ M : TermModel f, ∀ a ∈ w, M.Valid a := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨start hf, by simp⟩
  | insert a w _ ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN, hn⟩ := add_term a M
    refine ⟨N, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hN
    · exact hn b (hM b hb)

theorem same_distance (M N : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) (ha' : N.Valid a) (hb' : N.Valid b) :
    Tensor.dist M.g (M.point a) (M.point b) = Tensor.dist N.g (N.point a) (N.point b) := by
  have h : Agree (values 1 M.g) (values 1 N.g) (M.point ∘ Term.mark) (N.point ∘ Term.mark) :=
    fun A => by rw [values, values, M.initial, N.initial]
  have e := terms_determine (D := 1) (E := 1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, N.g, N.mono, rfl⟩ a b ha hb ha' hb' h
  simpa only [gap, values, one_mul, Tensor.dist] using e

end TermModel
end Unification.OmegaNetworks.Routing
end

/-!
# Completing a spectral placement

Pairwise distances of formal terms are independent of the finite model.
Use larger finite models to prove the triangle and comparison inequalities
for these distances, and pass to metric completion.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.TermModel
open Spectral UniformSpace

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ}

open Classical in
def length (hf : Monotone f) (a b : Term S) : ℝ :=
  let M := (exists_model hf {a, b}).choose
  Tensor.dist M.g (M.point a) (M.point b)

theorem length_eq (hf : Monotone f) (M : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) : length hf a b = Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  have h := (exists_model hf {a, b}).choose_spec
  exact same_distance _ M (h a (by simp)) (h b (by simp)) ha hb

abbrev termMetric (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) : PseudoMetricSpace (Term S) where
  dist a b := d * length hf a b
  dist_self a := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a}
    have ha := hM a (by simp)
    rw [length_eq hf M ha ha, Tensor.dist_self, mul_zero]
  dist_comm a b := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb ha, Tensor.dist_comm]
  dist_triangle a b c := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b, c}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    have hc := hM c (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb hc, length_eq hf M ha hc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Tensor.dist_triangle _ M.mono _ _ _) hd

theorem complete (hc : SpectralComparison K) (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (p : Term S → Y),
      Comparison Y ∧ DenseRange p ∧
        ∀ (M : TermModel f) (a b), M.Valid a → M.Valid b →
          dist (p a) (p b) = d * Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  let _ := termMetric hf d hd
  have e (M : TermModel f) (a b : Term S) (ha : M.Valid a) (hb : M.Valid b) :
      dist a b = d * Tensor.dist M.g (M.point a) (M.point b) :=
    congrArg (d * ·) (length_eq hf M ha hb)
  have hs (u : Fraction) (a b : Term S) : Along u a b (.seg u a b) := by
    intro z
    obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b, z}
    have hw := hM (.seg u a b) (by simp)
    have hz := hM z (by simp)
    obtain ⟨ha, hb, hh⟩ := (M.valid_iff u a b).mp hw
    have H := hc _ M.g M.mono _ _ _ u hh (M.point z)
    rw [e M _ _ hw hz, e M _ _ ha hz, e M _ _ hb hz, e M _ _ ha hb]
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg d)]
  have cmp : Comparison (Completion (Term S)) := by
    intro a b t ht ht'
    have h := completion_along (hs ⟨t, ht, ht'⟩) a b
    exact ⟨_, h.start, h⟩
  exact ⟨_, inferInstance, inferInstance, Completion.coe', cmp, Completion.denseRange_coe,
    fun M a b ha hb => (Completion.dist_eq a b).trans (e M a b ha hb)⟩

end Unification.OmegaNetworks.Routing.TermModel
end

/-!
# Finite prices on geodesic terms

These constructions precede squared-distance comparison and metric
completion. In particular they can be used to establish comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.TermModel
open Spectral

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ} (hf : Monotone f)

theorem length_mark (a b : S) :
    length hf (.mark a) (.mark b) = Tensor.dist f a b :=
  length_eq hf (start hf) trivial trivial

theorem length_seg (u : Fraction) (a b : Term S) :
    length hf a (.seg u a b) = u.val * length hf a b ∧
    length hf (.seg u a b) b = (1 - u.val) * length hf a b := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b}
  have hz := hM (.seg u a b) (by simp)
  obtain ⟨ha, hb, h⟩ := (M.valid_iff u a b).mp hz
  rw [length_eq hf M ha hz, length_eq hf M hz hb, length_eq hf M ha hb]
  exact h

theorem length_ordinary (B : Type) [Fintype B] [DecidableEq B] [Nonempty B]
    (z : B → Term S) (D : ℝ) (_hD : 0 < D) (h : ∀ i j, length hf (z i) (z j) ≤ D) :
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = length hf (z i) (z j) := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf (Finset.univ.image z)
  have hv (i : B) := hM (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hd (i j : B) := length_eq hf M (hv i) (hv j)
  rcases subsingleton_or_nontrivial B with hh | hh
  · refine ⟨0, .inl rfl, fun i j => ?_⟩
    rw [hd, Subsingleton.elim i j, Tensor.dist_self]
    rfl
  · let Q := Tensor.values 1 M.g
    let x := M.point ∘ z
    have hQ : Q ∈ Tensor.ordinary K M.Site 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    have hw (i j) : Q (Tensor.wire K (x i) (x j) 2) = length hf (z i) (z j) := by
      rw [hd]
      exact one_mul _
    refine ⟨Q ∘ Tensor.place x, .inr (Tensor.ordinary_restrict hQ x fun i j => (hw i j).le.trans (h i j)),
      fun i j => ?_⟩
    rw [Function.comp_apply, Tensor.place_wire, hw]

end Unification.OmegaNetworks.Routing.TermModel
end

/-!
# Rescaled limits of spectral wire metrics

Take the ultralimit on sequences of bounded rescaled displacement.
Distance zero need not be quotiented out for wire tests or segments.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.WireModels
open Filter Topology

theorem zoom {K X Y : Type} [Field K] [PseudoMetricSpace Y] (h : WireModels K Y)
    (s : Segments Y) (o : Y) (f : ℕ → X → Y)
    (hb : ∀ x, ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (f n x) o ≤ D) (v : Ultrafilter ℕ) :
    ∃ (Z : Type) (_ : PseudoMetricSpace Z) (g : X → Z),
      WireModels K Z ∧ Segments Z ∧ ∀ a b, Tendsto
        (fun n : ℕ => ((n : ℝ) + 1) * dist (f n a) (f n b)) (v : Filter ℕ) (𝓝 (dist (g a) (g b))) := by
  let Z := {z : ℕ → Y // ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (z n) o ≤ D}
  let q (x y : Z) (n : ℕ) := ((n : ℝ) + 1) * dist (x.val n) (y.val n)
  have pos (n : ℕ) : 0 ≤ (n : ℝ) + 1 := by positivity
  have lim (x y : Z) : ∃ d : ℝ, Tendsto (q x y) (v : Filter ℕ) (𝓝 d) := by
    obtain ⟨A, hA⟩ := x.property
    obtain ⟨B, hB⟩ := y.property
    have hh (n : ℕ) : q x y n ∈ Set.Icc 0 (A + B) := by
      refine ⟨mul_nonneg (pos n) dist_nonneg, ?_⟩
      exact (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ o) (pos n)).trans
        ((mul_add _ _ _).le.trans (add_le_add (hA n) (hB n)))
    obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds' (v.map (q x y))
      (Filter.mem_map.mpr (Eventually.of_forall hh))
    exact ⟨d, hd⟩
  choose d hd using lim
  let _ : PseudoMetricSpace Z :=
    { dist := d
      dist_self := fun x => tendsto_nhds_unique (hd x x) (by simp [q])
      dist_comm := fun x y => tendsto_nhds_unique (hd x y)
        ((hd y x).congr' (Eventually.of_forall fun n => by simp [q, dist_comm]))
      dist_triangle := fun x y z => le_of_tendsto_of_tendsto (hd x z) ((hd x y).add (hd y z))
        (Eventually.of_forall fun n =>
          (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pos n)).trans_eq (mul_add _ _ _)) }
  let g (x : X) : Z := ⟨fun n => f n x, hb x⟩
  refine ⟨Z, inferInstance, g, h.limit v (fun n z => z.val n) hd, ?_, fun a b => hd (g a) (g b)⟩
  intro t x y
  choose m hm using fun n => s t (x.val n) (y.val n)
  obtain ⟨A, hA⟩ := x.property
  obtain ⟨B, hB⟩ := y.property
  have hm' (n : ℕ) : ((n : ℝ) + 1) * dist (m n) o ≤ (1 - t.val) * A + t.val * B := by
    have e := h.busemann t _ _ _ _ _ _ (hm n) (Divides.same t o)
    linarith only [mul_le_mul_of_nonneg_left e (pos n),
      mul_le_mul_of_nonneg_left (hA n) (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left (hB n) t.2.1]
  let z : Z := ⟨m, _, hm'⟩
  have aux (a b : Z) (u : ℝ) (hh : ∀ n, dist (a.val n) (b.val n) = u * dist (x.val n) (y.val n)) :
      dist a b = u * dist x y := by
    refine tendsto_nhds_unique (hd a b) ((tendsto_const_nhds.mul (hd x y)).congr' ?_)
    exact Eventually.of_forall fun n => by unfold q; rw [hh, mul_left_comm]
  exact ⟨z, aux x z _ (fun n => (hm n).1), aux z y _ (fun n => (hm n).2)⟩

end Unification.OmegaNetworks.Routing.WireModels
end
