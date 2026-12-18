import Mathlib.Tactic

/-!
# Collisions in a single-wave placement of matrix multiplication

Each of the three matrix edges has one wave and one weight. The desired
cycles have zero wave sum and zero weight. A closed off-cycle with nonzero
coefficient must have positive weight to disappear under diagonal scaling.
The argument counts forced zeros without making assumptions on their cause.
It does not apply to arbitrary linear combinations of Fourier modes.
-/

noncomputable section
namespace Whole.WaveCollisions
open Finset
open scoped Classical

abbrev Triple (ι : Type*) := ι × ι × ι
abbrev Edges (ι : Type*) := (ι × ι) × (ι × ι) × (ι × ι)

structure Labels (ι G : Type*) where
  p : ι → ι → G
  q : ι → ι → G
  r : ι → ι → G

variable {ι G W R : Type*} [AddCommGroup G]

/-- For x=(i,j,k) and y=(l,m,n), take the three edges (i,m), (j,n), (k,l). -/
def cross (x y : Triple ι) : Edges ι :=
  ((x.1,y.2.1), (x.2.1,y.2.2), (x.2.2,y.1))

def unpack (e : Edges ι) : Triple ι × Triple ι :=
  ((e.1.1,e.2.1.1,e.2.2.1), (e.2.2.2,e.1.2,e.2.1.2))

theorem unpack_cross (x y : Triple ι) : unpack (cross x y) = (x,y) := rfl

def total (a : Labels ι G) (e : Edges ι) :=
  a.p e.1.1 e.1.2 + a.q e.2.1.1 e.2.1.2 + a.r e.2.2.1 e.2.2.2

def Closed (a : Labels ι G) : Prop := ∀ i j k, a.p i j + a.q j k + a.r k i = 0

/-- One sum per desired cycle, using a single fixed reference index. -/
def tag (a : Labels ι G) (o : ι) (x : Triple ι) :=
  a.p x.1 o + a.q x.2.1 o - a.q o x.2.2

theorem cross_total {a : Labels ι G} (ha : Closed a) (o : ι) (x y : Triple ι) :
    total a (cross x y) = tag a o x - tag a o y := by
  rcases x with ⟨i,j,k⟩
  rcases y with ⟨l,m,n⟩
  let t := fun i j k => a.p i j + a.q j k + a.r k i
  have zero (i j k) : t i j k = 0 := ha i j k
  calc
    _ = tag a o (i,j,k) - tag a o (l,m,n) +
        (t i m o - t i o o + t o j n - t o j o - t o o n + t o o o + t l o k) := by
      dsimp only [total, cross, tag, t]
      abel
    _ = _ := by simp only [zero, sub_zero, add_zero]

theorem cross_closed {a : Labels ι G} (ha : Closed a) {o : ι} {x y : Triple ι}
    (h : tag a o x = tag a o y) :
    total a (cross x y) = 0 ∧ total a (cross y x) = 0 := by
  rw [cross_total ha o, cross_total ha o, h, sub_self]
  exact ⟨rfl, rfl⟩

variable [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Zero R]

def Suppressed (a : Labels ι G) (w : Labels ι W) (c : Edges ι → R) : Prop :=
  ∀ x y, x ≠ y → total a (cross x y) = 0 → c (cross x y) ≠ 0 → 0 < total w (cross x y)

variable {a : Labels ι G} {w : Labels ι W} {c : Edges ι → R}

theorem forced_zero (ha : Closed a) (hw : Closed w) (hs : Suppressed a w c)
    {o : ι} {x y : Triple ι} (hxy : x ≠ y) (h : tag a o x = tag a o y) :
    c (cross x y) = 0 ∨ c (cross y x) = 0 := by
  obtain ⟨hf,hb⟩ := cross_closed ha h
  by_cases hz : c (cross x y) = 0
  · exact Or.inl hz
  right
  by_contra hn
  have f := hs x y hxy hf hz
  have b := hs y x (Ne.symm hxy) hb hn
  rw [cross_total hw o, sub_pos] at f b
  exact lt_asymm f b

variable [Fintype ι]

def collisions (a : Labels ι G) (o : ι) : Finset (Triple ι × Triple ι) :=
  univ.filter fun z => tag a o z.1 = tag a o z.2

def killed (a : Labels ι G) (c : Edges ι → R) : Finset (Edges ι) :=
  univ.filter fun e => (unpack e).1 ≠ (unpack e).2 ∧ total a e = 0 ∧ c e = 0

/-- Ordered collisions consist of diagonal pairs and at most two orientations
for each closed off-cycle that was already zero before weighting. -/
theorem collision_bound (ha : Closed a) (hw : Closed w) (hs : Suppressed a w c) (o : ι) :
    (collisions a o).card ≤ (Fintype.card ι)^3 + 2 * (killed a c).card := by
  let diag := fun x : Triple ι => (x,x)
  have cover : collisions a o ⊆ univ.image diag ∪
      ((killed a c).image unpack ∪ (killed a c).image (Prod.swap ∘ unpack)) := by
    rintro ⟨x,y⟩ h
    have he : tag a o x = tag a o y := (mem_filter.mp h).2
    by_cases hxy : x = y
    · subst y
      exact mem_union_left _ (mem_image_of_mem diag (mem_univ x))
    apply mem_union_right
    obtain ⟨hf,hb⟩ := cross_closed ha he
    rcases forced_zero ha hw hs hxy he with hz | hz
    · have hmem : cross x y ∈ killed a c :=
        mem_filter.mpr ⟨mem_univ _, hxy, hf, hz⟩
      exact mem_union_left _ (mem_image_of_mem unpack hmem)
    · have hmem : cross y x ∈ killed a c :=
        mem_filter.mpr ⟨mem_univ _, (Ne.symm hxy), hb, hz⟩
      exact mem_union_right _ (mem_image_of_mem (Prod.swap ∘ unpack) hmem)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans (by simp [Triple, pow_succ, Nat.mul_assoc])
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- Counting equal tags by fibers gives a lower bound independently of the weights. -/
theorem collision_lower (a : Labels ι G) (o : ι) (s : Finset G)
    (ht : ∀ x, tag a o x ∈ s) :
    (Fintype.card ι)^6 ≤ s.card * (collisions a o).card := by
  let fiber := fun z => univ.filter (fun x => tag a o x = z)
  have count : (Fintype.card ι)^3 = ∑ z ∈ s, (fiber z).card := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := s) (f := tag a o) (fun x _ => ht x)
    simpa [Triple, fiber, pow_succ, Nat.mul_assoc] using h
  have pairs : (collisions a o).card = ∑ z ∈ s, (fiber z).card^2 := by
    rw [card_eq_sum_card_fiberwise (s := collisions a o) (t := s)
      (f := fun z => tag a o z.1) (fun z _ => ht z.1)]
    refine sum_congr rfl fun z _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [collisions, fiber, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h,e⟩ => ⟨e,h.symm.trans e⟩, fun ⟨e,f⟩ => ⟨e.trans f.symm,e⟩⟩
  rw [show (6:ℕ) = 3*2 by decide, pow_mul, count, pairs]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1 (fun z => (fiber z).card)

theorem packing_with_zeros (ha : Closed a) (hw : Closed w) (hs : Suppressed a w c)
    (o : ι) (s : Finset G) (ht : ∀ x, tag a o x ∈ s) :
    (Fintype.card ι)^6 ≤ s.card * ((Fintype.card ι)^3 + 2 * (killed a c).card) :=
  (collision_lower a o s ht).trans (Nat.mul_le_mul_left _ (collision_bound ha hw hs o))

/-- If no closed off-cycle can vanish, all cycle tags must be distinct. -/
theorem packing_bound (ha : Closed a) (hw : Closed w) (hs : Suppressed a w c)
    (hn : ∀ x y, x ≠ y → total a (cross x y) = 0 → c (cross x y) ≠ 0)
    (o : ι) (s : Finset G) (ht : ∀ x, tag a o x ∈ s) : (Fintype.card ι)^3 ≤ s.card := by
  have hi : Function.Injective (tag a o) := by
    intro x y h
    by_contra hxy
    obtain ⟨hf,hb⟩ := cross_closed ha h
    exact (forced_zero ha hw hs hxy h).elim (hn x y hxy hf) (hn y x (Ne.symm hxy) hb)
  have h := card_le_card_of_injOn (s := univ) (t := s) (tag a o) (fun x _ => ht x) hi.injOn
  simpa [Triple, pow_succ, Nat.mul_assoc] using h

/-! ## A three-dimensional cutoff

All differences of tags are sums of three waves. Reduction modulo 3K+1
therefore preserves equality on the image of the tags. -/

variable {u : Labels ι (Fin 3 → ℤ)} {K : ℕ}

/-- Each leg is supported in the integer cube of radius K. -/
def InCube (u : Labels ι (Fin 3 → ℤ)) (K : ℕ) : Prop :=
  ∀ i j d, (-(K : ℤ) ≤ u.p i j d ∧ u.p i j d ≤ K) ∧
    (-(K : ℤ) ≤ u.q i j d ∧ u.q i j d ≤ K) ∧
    (-(K : ℤ) ≤ u.r i j d ∧ u.r i j d ≤ K)

theorem tag_count (hu : Closed u) (hk : InCube u K) (o : ι) :
    (univ.image (tag u o)).card ≤ (3 * K + 1) ^ 3 := by
  let m := 3 * K + 1
  let reduce : (Fin 3 → ℤ) → (Fin 3 → ZMod m) := fun k d => (k d : ZMod m)
  have inj : Set.InjOn reduce ↑(univ.image (tag u o)) := by
    intro a ha b hb he
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    suffices total u (cross x y) = 0 by
      rwa [cross_total hu o, sub_eq_zero] at this
    funext d
    have hd : ((total u (cross x y) d : ℤ) : ZMod m) = 0 := by
      rw [cross_total hu o, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
      exact congrFun he d
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd)
    have hp := (hk x.1 y.2.1 d).1
    have hq := (hk x.2.1 y.2.2 d).2.1
    have hr := (hk x.2.2 y.1 d).2.2
    simp only [total, cross, Pi.add_apply, m, Int.natAbs_natCast]
    omega
  have h := card_le_card_of_injOn (s := univ.image (tag u o)) (t := univ)
    reduce (fun _ _ => mem_univ _) inj
  simpa [m, ZMod.card, Fintype.card_fun] using h

/-- Finite obstruction allowing vanishing coefficients and diagonal weights. -/
theorem cube_packing (hu : Closed u) (hk : InCube u K) (hw : Closed w)
    (hs : Suppressed u w c) (o : ι) :
    (Fintype.card ι)^6 ≤ (3 * K + 1)^3 * ((Fintype.card ι)^3 + 2 * (killed u c).card) := by
  exact (packing_with_zeros hu hw hs o _ (fun x => mem_image_of_mem _ (mem_univ x))).trans
    (Nat.mul_le_mul_right _ (tag_count hu hk o))

/-- With closure as the only selector the matrix side is at most 3K+1. -/
theorem side_le_of_no_zeros (hu : Closed u) (hk : InCube u K) (hw : Closed w)
    (hs : Suppressed u w c)
    (hn : ∀ x y, x ≠ y → total u (cross x y) = 0 → c (cross x y) ≠ 0)
    (o : ι) : Fintype.card ι ≤ 3 * K + 1 := by
  have bound := (packing_bound hu hw hs hn o _ (fun x => mem_image_of_mem _ (mem_univ x))).trans
    (tag_count hu hk o)
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge bound

end Whole.WaveCollisions
