-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceExtension
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion

/-!
# Compactness of ordinary prices of bounded scale

We use base-two logarithms. A zero input is assigned a dummy value
of zero, common to every price. It therefore gives no information
in equality or continuity tests.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

variable [Nonempty S]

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

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T]

theorem ordinary_mono {D E : ℝ} (h : D ≤ E) : ordinary K S D ⊆ ordinary K S E := by
  rintro P ⟨d, ⟨hd, hd'⟩, f, hf, rfl⟩
  exact ⟨d, ⟨hd, hd'.trans h⟩, f, hf, rfl⟩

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
  obtain ⟨p, hp, _, hn⟩ := States.exists_power_of_monotone_multiplicative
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

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

section
/-!
# Squared-distance comparison and variance

We use the geodesic comparison form of the CAT(0) inequality.
The expectations are uniform finite averages.
-/

namespace Unification.OmegaNetworks.Compression.Routing

open scoped BigOperators

def Comparison (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ m : Y, dist x m = t * dist x y ∧
      ∀ z, dist m z ^ 2 ≤
        (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2

def Bary {Y A : Type*} [MetricSpace Y] [Fintype A] (x : A → Y) (o : Y) : Prop :=
  ∀ z, (𝔼 i, dist o (x i) ^ 2) + dist o z ^ 2 ≤ (𝔼 i, dist z (x i) ^ 2)

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Geodesic terms

For a fixed fraction, interpolation in a space satisfying squared
distance comparison is uniformly continuous in both endpoints.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open UniformSpace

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
end Unification.OmegaNetworks.Compression.Routing
end

/-! # Evaluations of finite geodesic expressions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral Tensor

variable {K S T V : Type} [Field K] [Fintype T] [DecidableEq T]

/-- A consistent evaluation at the sites named by e, restricted to one
term and all its subterms. -/
def Fits (P : Tensor K T → ℝ) (e : Term S → T) : Term S → Prop
  | .mark _ => True
  | .seg u a b => Fits P e a ∧ Fits P e b ∧ AtFraction P (e a) (e (.seg u a b)) (e b) u

theorem closed_fits (e : Term S → T) (a : Term S) :
    IsClosed {P : Tensor K T → ℝ | Fits P e a} := by
  induction a with
  | mark => exact isClosed_univ
  | seg u a b ha hb =>
    have h (i j : T) : Continuous (fun P : Tensor K T → ℝ => gap P i j) :=
      continuous_apply (wire K i j 2)
    exact ha.inter (hb.inter ((isClosed_eq (h _ _) (continuous_const.mul (h _ _))).inter
      (isClosed_eq (h _ _) (continuous_const.mul (h _ _)))))

variable [Fintype V] [DecidableEq V] [Nonempty T] [Nonempty V]
variable {P : Tensor K T → ℝ} {Q : Tensor K V → ℝ} {D E : ℝ}
    {p : Term S → T} {q : Term S → V}

private def snoc {X Y : Type} (x : X → Y) (z : Y) : X ⊕ Unit → Y := Sum.elim x (fun _ => z)

private theorem append_term (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E)
    (a : Term S) (hp : Fits P p a) (hq : Fits Q q a) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (x : X → T) (y : X → V)
      (m : S → X), (∀ i, x (m i) = p (.mark i)) → (∀ i, y (m i) = q (.mark i)) →
      Agree P Q x y → Agree P Q (snoc x (p a)) (snoc y (q a)) := by
  induction a with
  | mark i =>
    intro X _ _ _ x y m hx hy h
    let e := snoc id (m i)
    have he : x ∘ e = snoc x (p (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hx i
    have he' : y ∘ e = snoc y (q (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hy i
    rw [← he, ← he']
    exact h.comp e
  | seg u a b ha hb =>
    intro X _ _ _ x y m hx hy h
    have ha' := ha hp.1 hq.1 x y m hx hy h
    have hb' := hb hp.2.1 hq.2.1 _ _ (Sum.inl ∘ m) hx hy ha'
    have hc := hb'.extend hP hQ (fun _ : Unit => p (.seg u a b)) (fun _ => q (.seg u a b))
      (fun _ => .inl (.inr ())) (fun _ => .inr ()) (fun _ => u.val)
      (fun _ => hp.2.2) (fun _ => hq.2.2)
    let e : X ⊕ Unit → ((X ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.map (Sum.inl ∘ Sum.inl) id
    have project {W : Type} (z : X → W) (a b c : W) :
        snoc (snoc (snoc z a) b) c ∘ e = snoc z c := by funext i; cases i <;> rfl
    have hc' := hc.comp e
    change Agree P Q (snoc (snoc (snoc x (p a)) (p b)) _ ∘ e)
      (snoc (snoc (snoc y (q a)) (q b)) _ ∘ e) at hc'
    rwa [project, project] at hc'

theorem terms_determine [Fintype S] [DecidableEq S] [Nonempty S]
    (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E) (a b : Term S)
    (hpa : Fits P p a) (hpb : Fits P p b) (hqa : Fits Q q a) (hqb : Fits Q q b)
    (h : Agree P Q (p ∘ Term.mark) (q ∘ Term.mark)) :
    gap P (p a) (p b) = gap Q (q a) (q b) := by
  have ha := append_term hP hQ a hpa hqa _ _ id (fun _ => rfl) (fun _ => rfl) h
  have hb := append_term hP hQ b hpb hqb _ _ Sum.inl (fun _ => rfl) (fun _ => rfl) ha
  exact hb.gap (.inl (.inr ())) (.inr ())

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Finite realizations of geodesic expressions

Every finite set of expressions can be realized at one spectral point.
When a missing expression is added, all previously correct expressions
keep their original sites and prices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral Tensor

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
end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.TermModel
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

end Unification.OmegaNetworks.Compression.Routing.TermModel
end

/-!
# Finite prices on geodesic terms

These constructions precede squared-distance comparison and metric
completion. In particular they can be used to establish comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.TermModel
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

end Unification.OmegaNetworks.Compression.Routing.TermModel
end
