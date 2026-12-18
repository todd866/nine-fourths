-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceTransport

/-!
# Normalization after changing the marked sites

Placement preserves products but may lose additivity. Its action on
full diagonals determines an exponent. Taking the inverse power restores
additivity, as the binomial expansion has only linearly many types.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

private theorem linear_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + 1 : ℝ) * b ^ n) : a ≤ b :=
  States.le_of_pow_le_polynomial_mul_pow b a 1 1 hb ha zero_lt_one zero_le_one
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

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

/-!
# Assignments of added sites at fixed scale

A placement preserving every old name necessarily preserves full
diagonal prices. Its multiplicative evaluation is then additive by the
binomial expansion. Assignments can consequently be restricted or
duplicated without changing the scale.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open ITensor Spectral

variable {K S U V W : Type} [Field K] {O : Subring K}
  [Fintype S] [Nonempty S] {f : ITensor O S →+* ℝ}

structure Assignment (f : ITensor O S →+* ℝ) (U : Type) [Fintype U] where
  val : ITensor O (S ⊕ U) →+* ℝ
  mono : Monotone val
  old : ∀ A, val (pad U A) = f A

namespace Assignment

variable [Fintype U] [Fintype V] [Fintype W]

theorem exists_iff {I : Type*} (hf : Monotone f) (A : I → ITensor O (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Assignment f U, ∀ i, g.val (A i) ≤ p i) ↔
      ∀ w : List I, Prices.assisted (pad U) f (w.map A).prod ≤ (w.map p).prod := by
  refine Iff.trans ?_ ((extensionData f hf).assisted_extension_iff A p)
  exact ⟨fun ⟨g, h⟩ => ⟨g.val, g.mono, g.old, h⟩, fun ⟨g, hg, he, h⟩ => ⟨⟨g, hg, he⟩, h⟩⟩

theorem nonneg (g : Assignment f U) (A : ITensor O (S ⊕ U)) : 0 ≤ g.val A := by
  simpa using g.mono (zero_le A)

variable [DecidableEq S] [DecidableEq U] [DecidableEq V] [DecidableEq W]

private theorem place_nat {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (x : X → Y) (n : ℕ) : place x (n : ITensor O X) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, place_zero]; exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    refine (place_add_le x _ _).trans ?_
    rw [place_one]
    exact ITensor.add_le_add_right _ _ _ ih

theorem place_pad (x : U → V) (A : ITensor O S) : place (Sum.map id x) (pad U A) = pad V A := by
  rw [← place_inl, ← place_comp, show Sum.map (id : S → S) x ∘ Sum.inl = Sum.inl from rfl, place_inl]

private theorem pull_add (g : Assignment f V) (x : U → V) (A B : ITensor O (S ⊕ U)) :
    g.val (place (Sum.map id x) (A + B)) =
      g.val (place (Sum.map id x) A) + g.val (place (Sum.map id x) B) := by
  let e := Sum.map (id : S → S) x
  let p : ITensor O (S ⊕ U) →* ℝ :=
    { toFun := fun X => g.val (place e X)
      map_one' := by rw [place_one, map_one]
      map_mul' := fun X Y => by rw [place_mul, map_mul] }
  have hp : Monotone p := g.mono.comp (place_mono e)
  have hn (n : ℕ) : p n = (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    apply le_antisymm
    · exact (g.mono (place_nat e n)).trans_eq (map_natCast g.val n)
    · have h := hp (place_nat (Sum.inl : S → S ⊕ U) n)
      change g.val (place (Sum.map id x) (place Sum.inl (n : ITensor O S))) ≤ p n at h
      rwa [place_inl, place_pad, g.old, map_natCast] at h
  obtain ⟨q, _, eq⟩ := Tensor.normalize_hom ITensor.add_le_add_right zero_le p hp
    (by change g.val (place e 0) = _; rw [place_zero, map_zero])
    (fun a b => (g.mono (place_add_le _ _ _)).trans_eq (g.val.map_add _ _)) zero_lt_one hn
  simp only [inv_one, Real.rpow_one] at eq
  exact (eq _).symm.trans ((q.map_add A B).trans (congrArg₂ (· + ·) (eq A) (eq B)))

def pull (g : Assignment f V) (x : U → V) : Assignment f U where
  val :=
    { toFun := fun A => g.val (place (Sum.map id x) A)
      map_zero' := by rw [place_zero, map_zero]
      map_one' := by rw [place_one, map_one]
      map_mul' := fun A B => by rw [place_mul, map_mul]
      map_add' := pull_add g x }
  mono := g.mono.comp (place_mono _)
  old A := (congrArg g.val (place_pad x A)).trans (g.old A)

theorem pull_apply (g : Assignment f V) (x : U → V) (A : ITensor O (S ⊕ U)) :
    (g.pull x).val A = g.val (place (Sum.map id x) A) := rfl

theorem pull_comp (g : Assignment f W) (x : U → V) (y : V → W) (A : ITensor O (S ⊕ U)) :
    ((g.pull y).pull x).val A = (g.pull (y ∘ x)).val A := by
  simp only [pull_apply, ← place_comp]
  rw [show Sum.map (id : S → S) y ∘ Sum.map id x = Sum.map id (y ∘ x) by funext z; cases z <;> rfl]

theorem pull_id (g : Assignment f U) (A : ITensor O (S ⊕ U)) : (g.pull id).val A = g.val A := by
  rw [pull_apply, show Sum.map id id = (id : S ⊕ U → S ⊕ U) by funext z; cases z <;> rfl, place_id]

private abbrev unassoc (S U V : Type) := (Equiv.sumAssoc S U V).symm

def chain (g : Assignment f U) (k : Assignment g.val V) : Assignment f (U ⊕ V) where
  val := k.val.comp (group (unassoc S U V) (unassoc S U V).surjective)
  mono := k.mono.comp (group_mono _ _)
  old A := by
    change k.val (place (unassoc S U V) (pad _ A)) = _
    rw [← place_inl, ← place_comp,
      show unassoc S U V ∘ Sum.inl = Sum.inl ∘ Sum.inl from rfl, place_comp,
      place_inl, place_inl, k.old, g.old]

theorem chain_left (g : Assignment f U) (k : Assignment g.val V) (A : ITensor O (S ⊕ U)) :
    ((g.chain k).pull Sum.inl).val A = g.val A := by
  change k.val (place (unassoc S U V) (place (Sum.map id Sum.inl) A)) = _
  rw [← place_comp, show unassoc S U V ∘ Sum.map id Sum.inl = Sum.inl by
    funext z; cases z <;> rfl, place_inl, k.old]

theorem chain_right (g : Assignment f U) (k : Assignment g.val V) (A : ITensor O (S ⊕ V)) :
    ((g.chain k).pull Sum.inr).val A = k.val (place (Sum.map Sum.inl id) A) := by
  change k.val (place (unassoc S U V) (place (Sum.map id Sum.inr) A)) = _
  rw [← place_comp, show unassoc S U V ∘ Sum.map id Sum.inr = Sum.map Sum.inl id by
    funext z; cases z <;> rfl]

private theorem place_prod (e : U → V) (w : List (ITensor O U)) :
    place e w.prod = (w.map (place e)).prod := by
  induction w with
  | nil => exact place_one e
  | cons i w ih => rw [List.prod_cons, place_mul, ih]; rfl

/-- Keep one assignment, bounding every price on the added copy by
its value at the competing assignment. -/
theorem combine (g : Assignment f U) (h : Assignment f V) :
    ∃ k : Assignment f (U ⊕ V), (∀ A, (k.pull Sum.inl).val A = g.val A) ∧
      ∀ B, (k.pull Sum.inr).val B ≤ h.val B := by
  let e : S ⊕ V → (S ⊕ U) ⊕ V := Sum.map Sum.inl id
  have tests (w : List (ITensor O (S ⊕ V))) (A : ITensor O (S ⊕ U))
      (hA : pad V A ≤ (w.map (place e)).prod) : g.val A ≤ (w.map h.val).prod := by
    rw [← place_prod] at hA
    obtain ⟨B, hB, hC⟩ := close_extra hA
    rw [← map_list_prod]
    exact (g.mono hB).trans ((g.old B).trans_le ((h.old B).symm.trans_le (h.mono hC)))
  obtain ⟨k, hk, ek, hle⟩ := (extension_iff g.val g.mono (place e) h.val).mpr tests
  let k' : Assignment g.val V := ⟨k, hk, ek⟩
  exact ⟨g.chain k', g.chain_left k', fun A => (g.chain_right k' A).trans_le (hle A)⟩

end Assignment
end Unification.OmegaNetworks.Compression.Valued
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Assignment
open ITensor Spectral

variable {F K S U V W : Type} [Field F] [Field K] [Algebra F K] {O : Subring K}
  [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {f : ITensor O S →+* ℝ}

omit [DecidableEq S] [DecidableEq U] in
theorem ext {g k : Assignment f U} (h : ∀ A, g.val A = k.val A) : g = k := by
  cases g
  cases k
  congr
  exact RingHom.ext h

theorem pull_pull (g : Assignment f W) (x : U → V) (y : V → W) :
    (g.pull y).pull x = g.pull (y ∘ x) := ext (g.pull_comp x y)

def atSite (g : Assignment f U) (x : U) : Assignment f Unit := g.pull (fun _ => x)

theorem pull_atSite (g : Assignment f V) (x : U → V) (i : U) :
    (g.pull x).atSite i = g.atSite (x i) := g.pull_pull _ _

theorem atUnit (g : Assignment f Unit) : g.atSite () = g := ext g.pull_id

variable (hO : constants F K ≤ O)

def point (g : Assignment f U) : Tensor F (S ⊕ U) →+* ℝ := g.val.comp (fromBase hO)

omit [DecidableEq S] [DecidableEq U] in
theorem point_mono (g : Assignment f U) : Monotone (g.point hO) := g.mono.comp (fromBase_mono hO)

def dist (g : Assignment f U) : S ⊕ U → S ⊕ U → ℝ := Tensor.dist (g.point hO)

def radius (o : S) (g : Assignment f Unit) : ℝ := dist hO g (.inl o) (.inr ())

theorem dist_pull (g : Assignment f V) (x : U → V) (i j : S ⊕ U) :
    dist hO (g.pull x) i j = dist hO g (Sum.map id x i) (Sum.map id x j) := by
  unfold dist Tensor.dist
  change Real.log (g.val (place (Sum.map id x) (wire hO i j 2))) / _ = _
  rw [place_wire]
  rfl

theorem radius_atSite (o : S) (g : Assignment f U) (x : U) :
    radius hO o (g.atSite x) = dist hO g (.inl o) (.inr x) :=
  dist_pull hO _ _ _ _

theorem dist_nonneg (g : Assignment f U) (i j) : 0 ≤ dist hO g i j :=
  Tensor.dist_nonneg _ (g.point_mono hO) _ _

theorem dist_self (g : Assignment f U) (i) : dist hO g i i = 0 := Tensor.dist_self _ _

theorem price_wire (g : Assignment f U) (i j : S ⊕ U) :
    g.val (wire hO i j 2) = (2 : ℝ) ^ dist hO g i j := by
  exact Tensor.price_wire _ (g.point_mono hO) _ _ (by decide)

theorem pull_eq (g : Assignment f V) (x y : U → V)
    (h : ∀ i, dist hO g (.inr (x i)) (.inr (y i)) = 0) : g.pull x = g.pull y := by
  refine ext fun A => price_place_eq hO _ g.mono _ _ ?_ A
  rintro (i | i)
  · exact dist_self _ _ _
  · exact h i

def Supports {I : Type*} (g : Assignment f U) (A : I → ITensor O (S ⊕ U)) (p : I → ℝ) : Prop :=
  ∀ i, g.val (A i) ≤ p i

/-- Constraints at distinct new sites can be imposed independently. -/
theorem separate {I : Type*} (hf : Monotone f) (A : U → I → ITensor O (S ⊕ Unit))
    (p : U → I → ℝ) (hp : ∀ u, ∃ g : Assignment f Unit, g.Supports (A u) (p u)) :
    ∃ g : Assignment f U, ∀ u, (g.atSite u).Supports (A u) (p u) := by
  have H (t : Finset U) : ∃ g : Assignment f U, ∀ u ∈ t, (g.atSite u).Supports (A u) (p u) := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg, he⟩ := (extensionData (U := U) f hf).exists_extension
      exact ⟨⟨g, hg, he⟩, by simp⟩
    | @insert u t hu ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨k, hk⟩ := hp u
      obtain ⟨q, h₁, h₂⟩ := g.combine k
      let x (v : U) : U ⊕ Unit := if v = u then .inr () else .inl v
      refine ⟨q.pull x, fun v hv => ?_⟩
      rw [pull_atSite]
      rcases Finset.mem_insert.mp hv with hv | hv
      · subst v
        rw [show x u = .inr () from ite_eq_left rfl, ← pull_atSite, atUnit]
        exact fun i => (h₂ _).trans (hk i)
      · rw [show x v = .inl v from ite_eq_right (fun e : v = u => hu (e ▸ hv)), ← pull_atSite, ext h₁]
        exact hg v hv
  obtain ⟨g, hg⟩ := H Finset.univ
  exact ⟨g, fun u => hg u (Finset.mem_univ u)⟩

variable (hO : constants F K ≤ O) (o : S) {I : Type*}

/-- Combine tensor constraints with an upper bound on the anchor distance. -/
def pinned (A : I → ITensor O (S ⊕ Unit)) : Option I → ITensor O (S ⊕ Unit)
  | none => wire hO (.inl o) (.inr ()) 2
  | some i => A i

def bounds (p : I → ℝ) (r : ℝ) : Option I → ℝ
  | none => (2 : ℝ) ^ r
  | some i => p i

theorem pinned_iff (g : Assignment f Unit) (A : I → ITensor O (S ⊕ Unit)) (p : I → ℝ) (r : ℝ) :
    g.Supports (pinned hO o A) (bounds p r) ↔ g.Supports A p ∧ radius hO o g ≤ r := by
  have H : g.val (pinned hO o A none) ≤ bounds p r none ↔ radius hO o g ≤ r := by
    rw [pinned, bounds, price_wire, Real.rpow_le_rpow_left_iff (by norm_num)]
    rfl
  exact ⟨fun h => ⟨fun i => h (some i), H.mp (h none)⟩,
    fun h i => by cases i with
      | none => exact H.mpr h.2
      | some i => exact h.1 i⟩

theorem pin_exists {J : Type*} [Nonempty J] (hf : Monotone f)
    (A : J → I → ITensor O (S ⊕ Unit)) (p : I → ℝ)
    (hp : ∀ j, ∃ g : Assignment f Unit, g.Supports (A j) p) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, IsLeast
      {v | ∀ j, ∃ g : Assignment f Unit, g.Supports (pinned hO o (A j)) (bounds p v)} r := by
  let R := {v | ∀ j, ∃ g : Assignment f Unit, g.Supports (pinned hO o (A j)) (bounds p v)}
  have hi : 1 ∈ R := fun j => by
    obtain ⟨g, hg⟩ := hp j
    exact ⟨g, (pinned_iff _ _ _ _ _ _).mpr ⟨hg, Tensor.dist_le_one _ (g.point_mono hO) _ _⟩⟩
  have lo : 0 ∈ lowerBounds R := by
    intro r h
    obtain ⟨g, hg⟩ := h (Classical.arbitrary J)
    exact (dist_nonneg hO g _ _).trans ((pinned_iff _ _ _ _ _ _).mp hg).2
  have hb (i : Option I) : Continuous (fun v => bounds p v i) := by
    cases i with
    | none => simp only [bounds, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; fun_prop
    | some _ => exact continuous_const
  have hw (w : List (Option I)) : Continuous (fun v => (w.map (bounds p v)).prod) := by
    induction w with
    | nil => exact continuous_const
    | cons i w ih => exact (hb i).mul ih
  have hc : IsClosed R := by
    unfold R Supports
    simp only [exists_iff hf, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun w => isClosed_le continuous_const (hw w)
  have hs := hc.isLeast_csInf ⟨1, hi⟩ ⟨0, lo⟩
  exact ⟨_, ⟨lo hs.1, hs.2 hi⟩, hs⟩

end Unification.OmegaNetworks.Compression.Valued.Assignment
end
