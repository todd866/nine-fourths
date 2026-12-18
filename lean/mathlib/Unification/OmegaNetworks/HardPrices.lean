-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCharacter
import Unification.OmegaNetworks.HardTransport
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.IsometricSMul

section
/-!
# Squared-distance comparison and variance

We use the geodesic comparison form of the CAT(0) inequality.
The expectations are uniform finite averages.
-/

namespace Unification.OmegaNetworks.Routing

open scoped BigOperators

def Comparison (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ m : Y, dist x m = t * dist x y ∧
      ∀ z, dist m z ^ 2 ≤
        (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2

def Bary {Y A : Type*} [MetricSpace Y] [Fintype A] (x : A → Y) (o : Y) : Prop :=
  ∀ z, (𝔼 i, dist o (x i) ^ 2) + dist o z ^ 2 ≤ (𝔼 i, dist z (x i) ^ 2)

end Unification.OmegaNetworks.Routing
end

/-!
# Geodesic terms

For a fixed fraction, interpolation in a space satisfying squared
distance comparison is uniformly continuous in both endpoints.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open UniformSpace

abbrev Fraction := ↥(Set.Icc (0 : ℝ) 1)

def Along {Y : Type*} [PseudoMetricSpace Y] (u : Fraction) (x y m : Y) : Prop :=
  ∀ z, dist m z ^ 2 ≤ (1 - u.val) * dist x z ^ 2 + u.val * dist y z ^ 2 -
    u.val * (1 - u.val) * dist x y ^ 2

section
variable {Y : Type*} [PseudoMetricSpace Y] {u : Fraction} {x y m x' y' m' : Y}

def Fraction.rev (u : Fraction) : Fraction :=
  ⟨1 - u.val, sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩

theorem Along.rev (h : Along u x y m) : Along u.rev y x m := by
  intro z
  rw [dist_comm y x]
  change dist m z ^ 2 ≤ (1 - (1 - u.val)) * dist y z ^ 2 + (1 - u.val) * dist x z ^ 2 -
    (1 - u.val) * (1 - (1 - u.val)) * dist x y ^ 2
  linarith only [h z]

private theorem Along.dist_le (h : Along u x y m) : dist x m ≤ u.val * dist x y := by
  have hh := h x
  rw [dist_self, dist_comm m x, dist_comm y x] at hh
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [hh]

theorem Along.start (h : Along u x y m) : dist x m = u.val * dist x y := by
  have hh := h.rev.dist_le
  change dist y m ≤ (1 - u.val) * dist y x at hh
  rw [dist_comm y m, dist_comm y x] at hh
  linarith [h.dist_le, dist_triangle x m y]

theorem Along.dist_right (h : Along u x y m) (h' : Along u x y' m') :
    dist m m' ≤ u.val * dist y y' := by
  have h₁ := h m'
  rw [h'.start, dist_comm y m'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h' y) u.2.1
  rw [dist_comm y' y] at h₂
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [h₁, h₂]

theorem uniformContinuous_along (f : Y → Y → Y) (hf : ∀ x y, Along u x y (f x y)) :
    UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  have h₁ := (hf x y).rev.dist_right (hf z y).rev
  have h₂ := (hf z y).dist_right (hf z w)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (dist x z) (dist y w)) u.rev.2.1
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right (dist x z) (dist y w)) u.2.1
  change dist (f x y) (f z w) ≤ 1 * max (dist x z) (dist y w)
  dsimp only [Fraction.rev] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄, dist_triangle (f x y) (f z y) (f z w)]
end

variable {Y : Type*} [MetricSpace Y] (C : Comparison Y)

def Comparison.seg (u : Fraction) (x y : Y) : Y := (C x y u u.2.1 u.2.2).choose

theorem Comparison.along (u : Fraction) (x y : Y) : Along u x y (C.seg u x y) :=
  (C x y u u.2.1 u.2.2).choose_spec.2

theorem Along.unique {u : Fraction} {x y m m' : Y}
    (h : Along u x y m) (h' : Along u x y m') : m = m' := by
  have hh := h.dist_right h'
  simpa using hh

/-- Expressions in marked sites, with no new generators for barycenters. -/
inductive Term (G : Type*) where
  | mark (g : G)
  | seg (u : Fraction) (a b : Term G)

namespace Term
variable {G : Type*}

def eval (x : G → Y) : Term G → Y
  | .mark g => x g
  | .seg u a b => C.seg u (eval x a) (eval x b)

def map {G' : Type*} (f : G → G') : Term G → Term G'
  | .mark g => .mark (f g)
  | .seg u a b => .seg u (map f a) (map f b)

instance [Group G] : MulAction G (Term G) where
  smul g := map (g * ·)
  one_smul t := by
    change map (1 * ·) t = t
    induction t with
    | mark => simp [map]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb
  mul_smul g h t := by
    change map (g * h * ·) t = map (g * ·) (map (h * ·) t)
    induction t with
    | mark => simp [map, mul_assoc]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb

end Term
end Unification.OmegaNetworks.Routing
end

/-!
# Multiplicative states with linear inequalities

The inequalities hold after multiplication by every element. This
ensures invariance under normalized multiplication. In a valued
restriction semiring, nonzero elements can have price below one;
an additive multiple suffices for the fixed-point argument.
-/

namespace Unification.OmegaNetworks.Spectrum

open Unification.OmegaNetworks.TensorSpectrum Set

variable {S I : Type*} [CommSemiring S] [PartialOrder S]

theorem constrained_character
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b) (hzero : ∀ a : S, 0 ≤ a)
    (A B : I → S) (c : I → ℝ) (fixed : Set I)
    (lower : ∀ x ≠ 0, ∃ i ∈ fixed, A i = 1 ∧ B i = x)
    (upper : ∀ x, ∃ i ∈ fixed, A i = x ∧ B i = 1)
    (hs : ∀ J : Finset I, ∃ f : S →+ ℝ, f 1 = 1 ∧ Monotone f ∧
      ∀ i, i ∈ fixed ∨ i ∈ J → ∀ U, f (A i * U) ≤ c i * f (B i * U)) :
    ∃ g : S →+* ℝ, Monotone g ∧ ∀ i, g (A i) ≤ c i * g (B i) := by
  choose R hR eR h1 using upper
  let C (i : I) : Set (S → ℝ) := {f | ∀ U, f (A i * U) ≤ c i * f (B i * U)}
  let K := stateSet (0 : S) 0 ∩ ⋂ i, C i
  let V := stateSet (0 : S) 0 ∩ ⋂ i ∈ fixed, C i
  have incl : K ⊆ V := fun _ hf => ⟨hf.1, mem_iInter₂.mpr fun i _ => mem_iInter.mp hf.2 i⟩
  have closed (i : I) : IsClosed (C i) := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun U =>
      isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have bound (f : S → ℝ) (hf : f ∈ V) (x : S) : 0 ≤ f x ∧ f x ≤ c (R x) := by
    refine ⟨by rw [← hf.1.1]; exact hf.1.2.2.2.1 (hzero x), ?_⟩
    simpa only [eR, h1, mul_one, hf.1.2.1] using mem_iInter₂.mp hf.2 (R x) (hR x) 1
  have hc : IsCompact V := by
    have hb : IsCompact {f : S → ℝ | ∀ x, f x ∈ Icc 0 (c (R x))} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    exact hb.of_isClosed_subset
      ((stateSet_isClosed 0 0).inter (isClosed_iInter fun i => isClosed_iInter fun _ => closed i))
      bound
  have compact : IsCompact K :=
    hc.of_isClosed_subset ((stateSet_isClosed 0 0).inter (isClosed_iInter closed)) incl
  have ne : K.Nonempty := by
    have hh : (V ∩ ⋂ i, C i).Nonempty := by
      apply hc.inter_iInter_nonempty C closed
      intro J
      obtain ⟨f, h1, hf, hj⟩ := hs J
      exact ⟨f, ⟨⟨f.map_zero, h1, f.map_add, hf, by simp⟩,
        mem_iInter₂.mpr fun i hi => hj i (.inl hi)⟩, mem_iInter₂.mpr fun i hi => hj i (.inr hi)⟩
    obtain ⟨f, hf, hC⟩ := hh
    exact ⟨f, hf.1, hC⟩
  have convex : Convex ℝ K := by
    apply (stateSet_convex (0 : S) 0).inter
    apply convex_iInter
    intro i f hf g hg a b ha hb _ U
    change a * f (A i * U) + b * g (A i * U) ≤ c i * (a * f (B i * U) + b * g (B i * U))
    calc
      _ ≤ a * (c i * f (B i * U)) + b * (c i * g (B i * U)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf U) ha) (mul_le_mul_of_nonneg_left (hg U) hb)
      _ = _ := by ring
  have nat (f : S → ℝ) (hf : f ∈ K) (n : ℕ) (z : S) : f (n * z) = n * f z := by
    let F : S →+ ℝ := { toFun := f, map_zero' := hf.1.1, map_add' := hf.1.2.2.1 }
    change F _ = _ * F _
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have lo (z : S) (hz : z ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∀ f ∈ K, 1 ≤ f (n * z) := by
    obtain ⟨i, _, ha, hb⟩ := lower z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c i))
    refine ⟨n, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn), fun f hf => ?_⟩
    rw [nat f hf]
    have hl := mem_iInter.mp hf.2 i 1
    simp only [mul_one, ha, hb, hf.1.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) (bound f (incl hf) z).1)
  have pos (f : S → ℝ) (hf : f ∈ K) (z : S) (hz : z ≠ 0) : 0 < f z := by
    obtain ⟨n, _, hn⟩ := lo z hz
    have h := zero_lt_one.trans_le (hn f hf)
    rw [nat f hf] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have invariant (z : S) (hz : z ≠ 0) : MapsTo (projective z) K K := by
    intro f hf
    have hp := pos f hf z hz
    refine ⟨⟨projective_zero z f hf.1.1, projective_one z f hp.ne', ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      unfold projective
      rw [mul_add, hf.1.2.2.1, add_div]
    · exact fun x y h => div_le_div_of_nonneg_right (hf.1.2.2.2.1 (hmul _ _ _ h)) hp.le
    · simp [projective, hf.1.1]
    · refine mem_iInter.mpr fun i U => ?_
      change f (z * (A i * U)) / f z ≤ c i * (f (z * (B i * U)) / f z)
      rw [mul_left_comm z, mul_left_comm z, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mem_iInter.mp hf.2 i (z * U)) hp.le
  have point : ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
    apply multiplicative_of_finite_common_points K compact fun _ hf => hf.1.1
    apply finite_common_points_of_slice_fixedPoints K ne compact convex (fun _ hf => hf.1.2.1)
      (fun f hf z hz => (pos f hf z hz).ne') invariant
    intro L hL hn hc hv hi z hz
    obtain ⟨n, hn', hl⟩ := lo z hz
    have eq (f : S → ℝ) (hf : f ∈ L) : projective ((n : S) * z) f = projective z f := by
      funext x
      unfold projective
      rw [mul_assoc, nat f (hL hf), nat f (hL hf)]
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn'.ne')
    obtain ⟨f, hf, he⟩ := projective_fixedPoint_of_compact_convex L ((n : S) * z) (c ∘ R)
      hn hc hv (fun f hf => (hL hf).1.2.1) (fun f hf => bound f (incl (hL hf)))
      (fun f hf => hl f (hL hf)) (fun f hf => by rw [eq f hf]; exact hi z hz hf)
    exact ⟨f, hf, (eq f hf).symm.trans he⟩
  obtain ⟨f, hf, hfmul⟩ := point
  let g : S →+* ℝ :=
    { toFun := f, map_zero' := hf.1.1, map_one' := hf.1.2.1,
      map_add' := hf.1.2.2.1, map_mul' := hfmul }
  refine ⟨g, hf.1.2.2.2.1, fun i => ?_⟩
  change f (A i) ≤ c i * f (B i)
  simpa only [mul_one] using mem_iInter.mp hf.2 i 1

end Unification.OmegaNetworks.Spectrum

section
/-!
# Imposing one price bound

For a target r strictly above the tested price of X, replace the
additive functional M(U) by the sum of M(X^n U) / r^n over n.
Shifting the index gives the desired inequality. All earlier linear
inequalities stable under multiplication are preserved.
-/

namespace Unification.OmegaNetworks.Prices

variable {T I : Type*} [CommSemiring T] [PartialOrder T]

def StableLE (M : T → ℝ) (a b : T) (c : ℝ) : Prop :=
  ∀ u, M (a * u) ≤ c * M (b * u)

def ProductBound (X : I → T) (p : I → ℝ) (M : T → ℝ) : Prop :=
  ∃ K : ℝ, ∀ w : List I, M (w.map X).prod ≤ K * (w.map p).prod

theorem discount (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} {M : T →+ ℝ} (hm : Monotone M) (hpos : 0 < M 1)
    (hbound : ∀ x, ∃ c ≥ 0, StableLE M x 1 c)
    (hb : ProductBound X p M) (i : I) {r : ℝ} (hi : 0 ≤ p i) (hr : p i < r) :
    ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
      StableLE N (X i) 1 r ∧ ∀ a b c, StableLE M a b c → StableLE N a b c := by
  obtain ⟨K, hK⟩ := hb
  have hr0 := hi.trans_lt hr
  let q := p i / r
  have hq : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hi hr0.le) ((div_lt_one hr0).mpr hr)
  let t (u : T) (n : ℕ) := M (X i ^ n * u) / r ^ n
  have ht (u : T) (n : ℕ) : 0 ≤ t u n :=
    div_nonneg (by rw [← map_zero M]; exact hm (hzero _)) (pow_nonneg hr0.le n)
  have htest (w : List I) (n : ℕ) :
      t (w.map X).prod n ≤ q ^ n * (K * (w.map p).prod) := by
    have h := hK (List.replicate n i ++ w)
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] at h
    calc
      _ ≤ (K * (p i ^ n * (w.map p).prod)) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = _ := by unfold q; rw [div_pow]; ring
  have hs (u : T) : Summable (t u) := by
    obtain ⟨m, hm, hu⟩ := hbound u
    refine Summable.of_nonneg_of_le (ht u) ?_ (hq.mul_right (K * m))
    intro n
    have h := hu (X i ^ n)
    rw [mul_comm u, one_mul] at h
    have hn := htest [] n
    simp only [List.map_nil, List.prod_nil, mul_one] at hn
    calc
      _ ≤ (m : ℝ) * M (X i ^ n) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = t 1 n * m := by unfold t; rw [mul_one]; ring
      _ ≤ q ^ n * K * m := mul_le_mul_of_nonneg_right hn hm
      _ = _ := mul_assoc _ _ _
  let N : T →+ ℝ :=
    { toFun := fun u => ∑' n, t u n
      map_zero' := by simp [t]
      map_add' := fun u v => by
        rw [← (hs u).tsum_add (hs v)]
        exact tsum_congr (fun n => by simp only [t, mul_add, map_add, add_div]) }
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    refine Summable.tsum_le_tsum (fun n => ?_) (hs u) (hs v)
    exact div_le_div_of_nonneg_right (hm (hmul _ _ _ h)) (pow_nonneg hr0.le n)
  · have h := (hs 1).le_tsum 0 (fun n _ => ht 1 n)
    exact hpos.trans_le (by simpa [N, t] using h)
  · refine ⟨(∑' n : ℕ, q ^ n) * K, fun w => ?_⟩
    change (∑' n, t (w.map X).prod n) ≤ _
    rw [mul_assoc, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (htest w) (hs _) (hq.mul_right _)
  · intro u
    rw [one_mul, mul_comm r, ← div_le_iff₀ hr0]
    change (∑' n, t (X i * u) n) / r ≤ ∑' n, t u n
    rw [← tsum_div_const, (hs u).tsum_eq_zero_add]
    have shift (n : ℕ) : t (X i * u) n / r = t u (n + 1) := by
      simp only [t, pow_succ, div_div, mul_assoc]
    simp only [shift]
    exact le_add_of_nonneg_left (ht u 0)
  · intro a b c h u
    change (∑' n, t (a * u) n) ≤ c * ∑' n, t (b * u) n
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs _) ((hs _).mul_left c)
    unfold t
    rw [mul_left_comm (X i ^ n) a, mul_left_comm (X i ^ n) b, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _) (pow_nonneg hr0.le n)

end Unification.OmegaNetworks.Prices
end

section
/-!
# The additive closure envelope

Take the supremum of the old spectral value over tensors obtained from
a restriction with trivial output legs at the added sites.
-/

namespace Unification.OmegaNetworks.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T]
    [PartialOrder S] [PartialOrder T] {pad : S → T}

theorem Padding.envelope (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hbound : ∀ a : T, ∃ (s : S) (n : ℕ), a ≤ pad s * n)
    (f : S →+* ℝ) (hf : Monotone f) :
    ∃ M : T →+ ℝ, M 1 = 1 ∧ Monotone M ∧
      (∀ s x, M (pad s * x) = f s * M x) ∧
      (∀ x r, M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r) := by
  let V (x : T) : Set ℝ := {r | ∃ s, pad s ≤ x ∧ f s = r}
  let M (x : T) := sSup (V x)
  have hn (x : T) : (V x).Nonempty :=
    ⟨f 0, 0, hp.zero.symm ▸ hzero x, rfl⟩
  have hb (n : ℕ) (s : S) (hs : pad s ≤ (n : T)) : f s ≤ n := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero, ← hp.zero] at hs
      simpa using hf ((hp.le_iff _ _).mp hs)
    | succ n ih =>
      rw [Nat.cast_succ, ← hp.one] at hs
      obtain ⟨a, b, ha, h1, hab⟩ := hp.split hs
      have he := hf ((hp.le_iff _ _).mp h1)
      rw [map_one] at he
      rw [Nat.cast_succ]
      exact (hf hab).trans (by rw [map_add]; exact add_le_add (ih a ha) he)
  have hbd (x : T) : BddAbove (V x) := by
    obtain ⟨a, n, h⟩ := hbound x
    have ha : 0 ≤ f a := by
      rw [← map_zero f]
      exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
    refine ⟨f a * n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨b, hh, h'⟩ := hp.factor (hs.trans h)
    exact (hf h').trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (hb n b hh) ha)
  have lo (x : T) (s : S) (hs : pad s ≤ x) : f s ≤ M x :=
    le_csSup (hbd x) ⟨s, hs, rfl⟩
  have hi (x : T) (r : ℝ) : M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r := by
    refine ⟨fun h s hs => (lo x s hs).trans h, fun h => csSup_le (hn x) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have mono : Monotone M := fun x y h => (hi x _).mpr fun s hs => lo y s (hs.trans h)
  have old (s : S) : M (pad s) = f s :=
    le_antisymm ((hi _ _).mpr fun a ha => hf ((hp.le_iff _ _).mp ha)) (lo _ s le_rfl)
  have zero : M 0 = 0 := by rw [← hp.zero, old, map_zero]
  have one : M 1 = 1 := by rw [← hp.one, old, map_one]
  have hsum (x y : T) : M (x + y) = M x + M y := by
    apply le_antisymm
    · refine (hi _ _).mpr fun s hs => ?_
      obtain ⟨a, b, ha, hb, h⟩ := hp.split hs
      exact (hf h).trans (by rw [map_add]; exact add_le_add (lo x a ha) (lo y b hb))
    · apply le_sub_iff_add_le.mp
      refine (hi x _).mpr fun a ha => ?_
      apply le_sub_comm.mp
      refine (hi y _).mpr fun b hb => ?_
      rw [le_sub_iff_add_le', ← map_add]
      apply lo
      refine (hp.add_le _ _).trans ((hadd _ _ _ ha).trans ?_)
      simpa only [add_comm] using hadd _ _ x hb
  refine ⟨{ toFun := M, map_zero' := zero, map_add' := hsum }, one, mono, ?_, hi⟩
  intro s x
  change M (pad s * x) = f s * M x
  have hs : 0 ≤ f s := by rw [← old, ← zero]; exact mono (hzero _)
  apply le_antisymm
  · refine (hi _ _).mpr fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := hp.factor ha
    exact (hf hab).trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (lo x b hb) hs)
  · rcases hs.eq_or_lt with hz | hs
    · rw [← hz, zero_mul, ← zero]
      exact mono (hzero _)
    · rw [mul_comm, ← le_div_iff₀ hs]
      refine (hi x _).mpr fun b hb => ?_
      rw [le_div_iff₀ hs, mul_comm, ← map_mul]
      exact lo _ _ (by rw [hp.mul]; exact hmul _ _ _ hb)

end Unification.OmegaNetworks.Prices
end

section
/-!
# Simultaneous price extension

We work with spectral values, i.e. exponentiated unit-scale prices.
The test runs through finite lists with repetitions. It therefore
includes closures that couple arbitrarily many copies.
-/

namespace Unification.OmegaNetworks.Prices

variable {S T I : Type*} [CommSemiring T] [PartialOrder T]

/-- Turn the linear closure bounds into a single multiplicative evaluation. -/
theorem character_of_products
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (M : T →+ ℝ) (hm : Monotone M) (hm1 : 0 < M 1) (hb : ProductBound X p M)
    (hlower : ∀ x ≠ 0, ∃ c, StableLE M 1 x c)
    (hupper : ∀ x, ∃ c ≥ 0, StableLE M x 1 c) :
    ∃ g : T →+* ℝ, Monotone g ∧ (∀ i, g (X i) ≤ p i) ∧
      ∀ a b c, StableLE M a b c → g a ≤ c * g b := by
  classical
  let J := {t : T × T × ℝ // StableLE M t.1 t.2.1 t.2.2 ∨
    ∃ i, X i = t.1 ∧ 1 = t.2.1 ∧ p i < t.2.2}
  let A (j : J) := j.val.1
  let B (j : J) := j.val.2.1
  let C (j : J) := j.val.2.2
  have step (s : Finset J) :
      ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
        (∀ a b c, StableLE M a b c → StableLE N a b c) ∧
        (∀ j ∈ s, StableLE N (A j) (B j) (C j)) := by
    induction s using Finset.induction with
    | empty => exact ⟨M, hm, hm1, hb, fun _ _ _ h => h, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨N, hn, hn1, hN, keep, hs⟩ := ih
      rcases j.property with h | ⟨i, ha, hb, hc⟩
      · refine ⟨N, hn, hn1, hN, keep, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact keep _ _ _ h
        · exact hs _ hl
      · obtain ⟨R, hr, hr1, hR, hj, preserve⟩ :=
          discount hmul hzero hn hn1 (fun x => by
            obtain ⟨c, hc, h⟩ := hupper x
            exact ⟨c, hc, keep _ _ _ h⟩) hN i (hp i) hc
        refine ⟨R, hr, hr1, hR, fun a b c h => preserve a b c (keep a b c h), fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with hl | hl
        · subst l
          simpa only [A, B, C, ← ha, ← hb] using hj
        · exact preserve _ _ _ (hs l hl)
  let fixed : Set J := {j | StableLE M (A j) (B j) (C j)}
  have hl (x : T) (hx : x ≠ 0) : ∃ j ∈ fixed, A j = 1 ∧ B j = x := by
    obtain ⟨c, hc⟩ := hlower x hx
    exact ⟨⟨(1, x, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have hu (x : T) : ∃ j ∈ fixed, A j = x ∧ B j = 1 := by
    obtain ⟨c, _, hc⟩ := hupper x
    exact ⟨⟨(x, 1, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have norm (s : Finset J) : ∃ N : T →+ ℝ, N 1 = 1 ∧ Monotone N ∧
      ∀ j, j ∈ fixed ∨ j ∈ s → ∀ u, N (A j * u) ≤ C j * N (B j * u) := by
    obtain ⟨N, hn, hn1, _, keep, hs⟩ := step s
    let R : T →+ ℝ :=
      { toFun := fun x => N x / N 1
        map_zero' := by rw [map_zero, zero_div]
        map_add' := fun x y => by rw [map_add, add_div] }
    refine ⟨R, div_self hn1.ne', fun _ _ h => div_le_div_of_nonneg_right (hn h) hn1.le, ?_⟩
    intro j hj u
    change N (A j * u) / N 1 ≤ C j * (N (B j * u) / N 1)
    rw [← mul_div_assoc]
    have h := hj.elim (fun h => keep _ _ _ h) (hs j)
    exact div_le_div_of_nonneg_right (h u) hn1.le
  obtain ⟨g, hg, h⟩ := Spectrum.constrained_character hmul hzero A B C fixed hl hu norm
  refine ⟨g, hg, ?_, fun a b c hab => h ⟨(a, b, c), Or.inl hab⟩⟩
  intro i
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hl := h ⟨(X i, 1, r), Or.inr ⟨i, rfl, rfl, hr⟩⟩
  simpa only [A, B, C, map_one, mul_one] using hl

variable [CommSemiring S] [PartialOrder S] {pad : S → T}

theorem Padding.weighted_extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    (f : S →+* ℝ) (hf : Monotone f)
    (hunit : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s)
    (hbound : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n)
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w s h
    have hn (x : T) : 0 ≤ g x := by rw [← map_zero g]; exact hg (hzero _)
    have ht (w : List I) : g (w.map X).prod ≤ (w.map p).prod := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_mul (hu i) ih (hn _) ((hn _).trans (hu i))
    rw [← he]
    exact (hg h).trans (ht w)
  · intro h
    obtain ⟨M, h1, hm, he, hu⟩ := hp.envelope hadd hmul hzero hbound f hf
    have hb : ProductBound X p M :=
      ⟨1, fun w => by rw [one_mul]; exact (hu _ _).mpr (h w)⟩
    have hn (i : I) : 0 ≤ p i := by
      simpa using h [i] 0 (by rw [hp.zero]; exact hzero _)
    have hlower (x : T) (hx : x ≠ 0) : ∃ c, StableLE M 1 x c := by
      obtain ⟨s, h, hs⟩ := hunit x hx
      refine ⟨(f s)⁻¹, fun u => ?_⟩
      rw [le_inv_mul_iff₀ hs, one_mul, ← he, mul_comm (pad s), mul_comm x]
      exact hm (hmul _ _ _ h)
    have hupper (x : T) : ∃ c ≥ 0, StableLE M x 1 c := by
      obtain ⟨s, n, h⟩ := hbound x
      have hs : 0 ≤ f s := by
        rw [← map_zero f]
        exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
      refine ⟨f s * (n : ℝ), mul_nonneg hs (Nat.cast_nonneg _), fun u => ?_⟩
      rw [one_mul, mul_assoc, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,
        ← he, ← mul_assoc, mul_comm x, mul_comm (pad s * n)]
      exact hm (hmul _ _ _ h)
    obtain ⟨g, hg, hb, hs⟩ :=
      character_of_products hmul hzero hn M hm (by rw [h1]; exact zero_lt_one) hb hlower hupper
    refine ⟨g, hg, ?_, hb⟩
    intro s
    apply le_antisymm
    · have hl := hs (pad s) 1 (f s) (fun u => by rw [one_mul, he])
      simpa using hl
    · rcases le_or_gt (f s) 0 with h | h
      · exact h.trans (by rw [← map_zero g]; exact hg (hzero _))
      · have hl := hs 1 (pad s) (f s)⁻¹ (fun u => by rw [one_mul, he, inv_mul_cancel_left₀ h.ne'])
        rwa [map_one, le_inv_mul_iff₀ h, mul_one] at hl

theorem Padding.extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (f : S →+* ℝ) (hf : Monotone f) (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  refine hp.weighted_extension hadd hmul hzero f hf ?_ ?_ X p
  · exact fun x hx => ⟨1, by rw [hp.one]; exact hunit x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := hbound x
    exact ⟨1, n, by simpa only [hp.one, one_mul] using hn⟩

end Unification.OmegaNetworks.Prices
end

/-! # Assisted costs and simultaneous interpolation -/

noncomputable section
namespace Unification.OmegaNetworks.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S] [PartialOrder T]

/-- Uniform hypotheses for ordinary and valued price extensions. -/
structure ExtensionData (pad : S → T) (f : S →+* ℝ) : Prop where
  padLaw : Padding pad
  mono : Monotone f
  add (a b c : T) : a ≤ b → a + c ≤ b + c
  mul (a b c : T) : a ≤ b → c * a ≤ c * b
  zero (a : T) : 0 ≤ a
  lower : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s
  upper : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n

/-- The exponentiated assisted cost. All positive powers and all restrictions
to a tensor with trivial legs at the added sites are tested. -/
def assisted (pad : S → T) (f : S →+* ℝ) (A : T) : ℝ :=
  sSup {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧ r = f B ^ (m : ℝ)⁻¹}

namespace ExtensionData
variable {pad : S → T} {f : S →+* ℝ} (H : ExtensionData pad f)
include H

theorem extension_iff {I : Type*} (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  H.padLaw.weighted_extension H.add H.mul H.zero f H.mono H.lower H.upper X p

theorem exists_extension :
    ∃ g : T →+* ℝ, Monotone g ∧ ∀ B, g (pad B) = f B := by
  obtain ⟨g, hg, he, _⟩ := (H.extension_iff (fun _ : Empty => 1) (fun _ => 1)).mpr
    (by
      intro w B h
      cases w with
      | nil =>
        change pad B ≤ 1 at h
        rw [← H.padLaw.one] at h
        simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
      | cons i _ => exact i.elim)
  exact ⟨g, hg, he⟩

private theorem nonneg (A : S) : 0 ≤ f A := by
  rw [← map_zero f]
  exact H.mono ((H.padLaw.le_iff _ _).mp (H.padLaw.zero.symm ▸ H.zero _))

private theorem value_nonneg {g : T →+* ℝ} (hg : Monotone g) (B : T) :
    0 ≤ g B := by simpa using hg (H.zero B)

theorem assisted_minimum (A : T) :
    IsLeast {r | ∃ g : T →+* ℝ,
      Monotone g ∧ (∀ B, g (pad B) = f B) ∧ g A = r} (assisted pad f A) := by
  let V : Set ℝ := {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧
    r = f B ^ (m : ℝ)⁻¹}
  have hv : 0 ∈ V :=
    ⟨1, 0, by decide, by rw [H.padLaw.zero]; exact H.zero _, by simp⟩
  have upper (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      g A ∈ upperBounds V := by
    rintro _ ⟨m, B, hm, hB, rfl⟩
    rw [Real.rpow_inv_le_iff_of_pos (H.nonneg _) (H.value_nonneg hg _) (Nat.cast_pos.mpr hm),
      Real.rpow_natCast, ← map_pow, ← he]
    exact hg hB
  have lower (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      assisted pad f A ≤ g A := csSup_le ⟨0, hv⟩ (upper g hg he)
  have hb : BddAbove V := by
    obtain ⟨g, hg, he⟩ := H.exists_extension
    exact ⟨g A, upper g hg he⟩
  have hp : 0 ≤ assisted pad f A := le_csSup hb hv
  have test (m : ℕ) (B : S) (h : pad B ≤ A ^ m) : f B ≤ assisted pad f A ^ m := by
    by_cases hm : m = 0
    · subst m
      rw [pow_zero, ← H.padLaw.one] at h
      simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
    · have hm' := Nat.pos_of_ne_zero hm
      rw [← Real.rpow_natCast, ← Real.rpow_inv_le_iff_of_pos (H.nonneg _) hp
        (Nat.cast_pos.mpr hm')]
      exact le_csSup hb ⟨m, B, hm', h, rfl⟩
  obtain ⟨g, hg, he, hA⟩ := (H.extension_iff (fun _ : Unit => A) (fun _ => assisted pad f A)).mpr
    (by
      intro w B h
      have hm : pad B ≤ (List.replicate w.length A).prod := by simpa using h
      have hA := hm.trans_eq (List.prod_replicate w.length A)
      simpa [List.prod_replicate] using test w.length B hA)
  refine ⟨⟨g, hg, he, le_antisymm (hA ()) (lower g hg he)⟩, ?_⟩
  rintro _ ⟨g', hg', he', rfl⟩
  exact lower g' hg' he'

/-- The product test in terms of assisted costs. -/
theorem assisted_extension_iff {I : Type*}
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧
      (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted pad f (w.map X).prod ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w
    refine ((H.assisted_minimum _).2 ⟨g, hg, he, rfl⟩).trans ?_
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      refine (g.map_mul _ _).trans_le ?_
      exact mul_le_mul (hu i) ih (H.value_nonneg hg _) ((H.value_nonneg hg _).trans (hu i))
  · intro h
    refine (H.extension_iff X p).mpr fun w B hB => ?_
    obtain ⟨g, hg, he, hA⟩ := (H.assisted_minimum (w.map X).prod).1
    exact ((he B).symm.trans_le (hg hB)).trans (hA.trans_le (h w))

/-- Interpolate all tensor evaluations at once, preserving the old price. -/
theorem interpolate
    (g h : T →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad B) = f B) (eh : ∀ B, h (pad B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : T →+* ℝ, Monotone k ∧ (∀ B, k (pad B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) := by
  let p (A : T) := g A ^ t * h A ^ (1 - t)
  have ep (w : List (T)) : p w.prod = (w.map p).prod := by
    induction w with
    | nil => simp [p]
    | cons X w ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      unfold p
      rw [map_mul, map_mul, Real.mul_rpow (H.value_nonneg hg _) (H.value_nonneg hg _),
        Real.mul_rpow (H.value_nonneg hh _) (H.value_nonneg hh _)]
      exact mul_mul_mul_comm _ _ _ _
  apply (H.extension_iff id p).mpr
  intro w B hB
  rw [List.map_id] at hB
  rw [← ep]
  have hz := H.nonneg B
  have ht1 := sub_nonneg.mpr ht'
  have e : f B = f B ^ t * f B ^ (1 - t) := by
    rw [← Real.rpow_add_of_nonneg hz ht ht1, add_sub_cancel, Real.rpow_one]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow hz ((eg B).symm.trans_le (hg hB)) ht)
    (Real.rpow_le_rpow hz ((eh B).symm.trans_le (hh hB)) ht1)
    (Real.rpow_nonneg hz _) (Real.rpow_nonneg (H.value_nonneg hg _) _)

end ExtensionData
end Unification.OmegaNetworks.Prices
end

/-!
# Extending an ordinary tensor price

We use spectral values so that zero needs no infinite logarithm.
By `pad_le_ofRaw_iff`, testing `pad U B ≤ A` is equivalent (for
monotone prices) to testing every simultaneous closure of A at U.
Each functional has access to the entire local space of its site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U]

private theorem data (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    Prices.ExtensionData (pad U) f := by
  refine ⟨padding U, hf, add_le_add_right, mul_le_mul_left, zero_le, ?_, ?_⟩
  · intro x hx
    exact ⟨1, by rw [(padding U).one]; exact one_le x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_bound x
    exact ⟨1, n, by rw [(padding U).one, one_mul]; exact hn⟩

theorem extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  (data (U := U) f hf).extension_iff X p

theorem exists_extension (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ ∀ B, g (pad U B) = f B :=
  (data (U := U) f hf).exists_extension

/-- The exponentiated assisted cost. All positive powers and all restrictions
to a tensor with trivial legs at the added sites are tested. -/
def assisted (f : Tensor K S →+* ℝ) (A : Tensor K (S ⊕ U)) : ℝ :=
  Prices.assisted (pad U) f A

theorem assisted_minimum (f : Tensor K S →+* ℝ) (hf : Monotone f) (A : Tensor K (S ⊕ U)) :
    IsLeast {r | ∃ g : Tensor K (S ⊕ U) →+* ℝ,
      Monotone g ∧ (∀ B, g (pad U B) = f B) ∧ g A = r} (assisted f A) :=
  (data (U := U) f hf).assisted_minimum A

/-- The product test in terms of assisted costs. -/
theorem assisted_extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted f (w.map X).prod ≤ (w.map p).prod :=
  (data (U := U) f hf).assisted_extension_iff X p

/-- Interpolate all tensor evaluations at once, preserving the old price. -/
theorem interpolate (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (g h : Tensor K (S ⊕ U) →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad U B) = f B) (eh : ∀ B, h (pad U B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : Tensor K (S ⊕ U) →+* ℝ, Monotone k ∧ (∀ B, k (pad U B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) :=
  (data (U := U) f hf).interpolate g h hg hh eg eh ht ht'

end Unification.OmegaNetworks.Spectral.Tensor
end

/-!
# Compactness of ordinary prices of bounded scale

We use base-two logarithms. A zero input is assigned a dummy value
of zero, common to every price. It therefore gives no information
in equality or continuity tests.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

def values (d : ℝ) (f : Tensor K S →+* ℝ) (A : Tensor K S) : ℝ :=
  d * (Real.log (f A) / Real.log 2)

variable (K S) in
def ordinary (D : ℝ) : Set (Tensor K S → ℝ) :=
  {P | ∃ d ∈ Icc 0 D, ∃ f : Tensor K S →+* ℝ, Monotone f ∧ P = values d f}

variable [Nonempty S]

theorem value_one_le {f : Tensor K S →+* ℝ} (hf : Monotone f) {A : Tensor K S}
    (h : A ≠ 0) : 1 ≤ f A := by
  simpa using hf (one_le A h)

theorem values_nonneg {d : ℝ} (hd : 0 ≤ d) {f : Tensor K S →+* ℝ} (hf : Monotone f)
    (A : Tensor K S) : 0 ≤ values d f A := by
  by_cases h : A = 0
  · simp [values, h]
  exact mul_nonneg hd (div_nonneg (Real.log_nonneg (value_one_le hf h)) (Real.log_nonneg (by norm_num)))

theorem compact_ordinary (D : ℝ) : IsCompact (ordinary K S D) := by
  let T := Tensor K S
  let v (x : ℝ × (T → ℝ≥0)) (a : T) := x.1 * (Real.log (max 1 (x.2 a : ℝ)) / Real.log 2)
  have hv : Continuous v := by
    apply continuous_pi
    intro a
    have h : Continuous (fun x : ℝ × (T → ℝ≥0) => max 1 (x.2 a : ℝ)) := by fun_prop
    exact continuous_fst.mul ((h.log (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')).div_const _)
  have ev (d : ℝ) (g : T → ℝ≥0) (f : T →+* ℝ) (hf : Monotone f) (he : ∀ A, ↑(g A) = f A) :
      v (d, g) = values d f := by
    funext A
    unfold v values
    rw [he]
    by_cases h : A = 0
    · simp [h]
    · rw [max_eq_right (value_one_le hf h)]
  have h : ordinary K S D = v '' (Icc 0 D ×ˢ Spectrum.points T) := by
    ext P
    constructor
    · rintro ⟨d, hd, f, hf, rfl⟩
      have hn (A : T) : 0 ≤ f A := by simpa using hf (zero_le A)
      let g : T →+* ℝ≥0 :=
        { toFun := fun A => ⟨f A, hn A⟩
          map_zero' := Subtype.ext (map_zero f)
          map_one' := Subtype.ext (map_one f)
          map_add' := fun a b => Subtype.ext (f.map_add a b)
          map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
      exact ⟨(d, g), ⟨hd, g, hf, rfl⟩, ev d g f hf (fun _ => rfl)⟩
    · rintro ⟨⟨d, g⟩, ⟨hd, f, hf, he⟩, rfl⟩
      let f' := NNReal.toRealHom.comp f
      have hf' : Monotone f' := hf
      refine ⟨d, hd, f', hf', ev d g f' hf' ?_⟩
      intro A
      exact congrArg NNReal.toReal (congrFun he A).symm
  rw [h]
  exact (isCompact_Icc.prod (Spectrum.compact_points exists_bound)).image hv

end Unification.OmegaNetworks.Spectral.Tensor
end

section
/-!
# Compatible realizations of a finite price placement

A witness on the enlarged marking can have a different scale. Its
scale bound comes from the diameter and the number of names.
-/

namespace Unification.OmegaNetworks.Routing
open Spectral

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
variable {Y : Type*} [MetricSpace Y]

def Realized (x : S → Y) (P : Tensor K S → ℝ) (D : ℝ) : Prop :=
  (∀ a b, dist (x a) (x b) ≤ D) ∧
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (z : U → Y),
    (∀ i j, dist (Sum.elim x z i) (Sum.elim x z j) ≤ 2 * D) →
    ∃ Q ∈ Tensor.ordinary K (S ⊕ U) (2 * D * Fintype.card (S ⊕ U)),
      (∀ A, Q (Tensor.pad U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x z i) (Sum.elim x z j)

theorem Realized.zero {x : S → Y} {P : Tensor K S → ℝ} {D : ℝ} (h : Realized x P D) :
    P 0 = 0 := by
  let i := Classical.arbitrary S
  have hD : 0 ≤ D := dist_nonneg.trans (h.1 i i)
  have hd (a b : S) : dist (x a) (x b) ≤ 2 * D := (h.1 a b).trans (by linarith)
  obtain ⟨_, ⟨d, _, f, _, rfl⟩, he, _⟩ := h.2 S x (fun j k => by cases j <;> cases k <;> exact hd _ _)
  rw [← he, (Tensor.padding S).zero]
  simp [Tensor.values]

variable (K Y) in
def SpectralSpace : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → Y),
    ∃ P : Tensor K S → ℝ, (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
      ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

variable (K) in
def Represents [Fintype T] [DecidableEq T] (P : Tensor K T → ℝ) (x : T → Y) : Prop :=
  (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (z : S → T) (D : ℝ),
      0 < D → (∀ a b, dist (x (z a)) (x (z b)) ≤ D) →
        Realized (x ∘ z) (P ∘ Tensor.place z) D

end Unification.OmegaNetworks.Routing
end

/-! # Preservation of shared labels and wire distances under extension -/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  (U : Type) [Fintype U] [DecidableEq U]

theorem pad_shared (V : Finset S) (n : ℕ) :
    pad U (shared K V n) = shared K (V.image Sum.inl) n := by
  rw [← place_inl, place_shared]

theorem pad_wire (a b : S) (n : ℕ) :
    pad U (wire K a b n) = wire K (.inl a) (.inl b) n := by
  simp [wire, pad_shared]

variable {U}

theorem dist_pad {f : Tensor K S →+* ℝ} {g : Tensor K (S ⊕ U) →+* ℝ}
    (h : ∀ B, g (pad U B) = f B) (a b : S) :
    dist g (.inl a) (.inl b) = dist f a b := by
  unfold dist
  rw [← pad_wire, h]

end Unification.OmegaNetworks.Spectral.Tensor
end

/-!
# Simultaneous geodesic placement

Fold all new sites onto the first and then the second endpoints.
One extension interpolates these evaluations from above. The triangle
inequality forces equality on each of the prescribed endpoint distances.
-/

noncomputable section
namespace Unification.OmegaNetworks.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]

def foldSites (a : U → S) : Tensor K (S ⊕ U) →+* Tensor K S :=
  group (Sum.elim id a) (fun s => ⟨.inl s, rfl⟩)

theorem foldSites_mono (a : U → S) : Monotone (foldSites (K := K) a) := group_mono _ _

theorem foldSites_wire (a : U → S) (x y : S ⊕ U) (n : ℕ) :
    foldSites a (wire K x y n) = wire K (Sum.elim id a x) (Sum.elim id a y) n :=
  group_wire _ _ x y n

theorem foldSites_pad [Nonempty S] (a : U → S) (B : Tensor K S) :
    foldSites a (pad U B) = B := group_pad _ _ (fun _ => rfl) B

/-- Two sharp distance bounds for a geodesic position at parameter t. -/
def Between (f : Tensor K S →+* ℝ) (a x b : S) (t : ℝ) : Prop :=
  dist f a x = t * dist f a b ∧ dist f x b = (1 - t) * dist f a b

theorem between_of_le (f : Tensor K S →+* ℝ) (hf : Monotone f) {a x b : S} {t : ℝ}
    (ha : dist f a x ≤ t * dist f a b) (hb : dist f x b ≤ (1 - t) * dist f a b) :
    Between f a x b t := by
  have h := dist_triangle f hf a x b
  constructor <;> linarith

theorem geodesic [Nonempty S] (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (a b : U → S) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ (∀ B, g (pad U B) = f B) ∧
      (∀ i, Between g (.inl (a i)) (.inr i) (.inl (b i)) t) ∧
      (∀ X, g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t) := by
  let v (c : U → S) := f.comp (foldSites c)
  have hv (c : U → S) : Monotone (v c) := hf.comp (foldSites_mono c)
  have he (c : U → S) (B : Tensor K S) : v c (pad U B) = f B :=
    congrArg f (foldSites_pad c B)
  obtain ⟨g, hg, eg, h⟩ := interpolate f hf (v b) (v a) (hv b) (hv a) (he b) (he a) ht ht'
  have hu (X : Tensor K (S ⊕ U)) : g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t :=
    (h X).trans_eq (mul_comm _ _)
  refine ⟨g, hg, eg, ?_, hu⟩
  have hd (x y : S ⊕ U) : dist g x y ≤
      (1 - t) * dist f (Sum.elim id a x) (Sum.elim id a y) +
      t * dist f (Sum.elim id b x) (Sum.elim id b y) := by
    have hxy := hu (wire K x y 2)
    rw [foldSites_wire, foldSites_wire, price_wire g hg _ _ (by decide),
      price_wire f hf _ _ (by decide), price_wire f hf _ _ (by decide)] at hxy
    have hpos : 0 < (2 : ℝ) := by norm_num
    simp only [Nat.cast_ofNat, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos] at hxy
    have hd := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hxy
    simpa only [mul_comm] using hd
  intro i
  apply between_of_le g hg
  · simpa [dist_pad eg, dist_self] using hd (.inl (a i)) (.inr i)
  · simpa [dist_pad eg, dist_self] using hd (.inr i) (.inl (b i))

end Unification.OmegaNetworks.Spectral.Tensor
end
