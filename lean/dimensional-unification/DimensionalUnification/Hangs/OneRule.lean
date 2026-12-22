import DimensionalUnification.Hangs.ChainWitness

/-!
# Area is the only thing that one rule can count

`Chain.Registers.area_counts` assumes that horizon area counts what crossings register. This file replaces it by an input that does not
mention area: **what a crossing registers is read from the curvature by one linear rule, the same for every observer and at every
point** (`Reads`).

There is only one such rule, up to a factor (`Rule.eq_focusing`). Take a crossing along a light ray.
1. **Boosts** along the ray leave only the tide across it (`read_eq_zero`).
2. **Turns** around the ray leave only the trace of that tide (`read_wave`), which is how fast the light is focused.
3. Focusing is the change of area.

So area counts what is registered, at one rate `η` everywhere, and Einstein's equation holds exactly when nothing is wasted
(`Reads.einstein_iff_nothing_wasted`). The sign of `η` takes one crossing that registers something and adds area. Its size, and so
Newton's constant, is left free.

**How much this gains.** The two inputs are equally strong. Wherever area counts what is registered, such a rule exists
(`Reads.of_registers`). What is gained is that area is not chosen: nothing else is available to a rule that has no favourite
observer. **Still assumed:** that what matter registers is read from the curvature at all; that the rule is linear (small curvature)
and grows as the square of the crossing, as the heat does; and the horizon kinematics of the core. "Every observer" here includes
mirror images.

Comparison: Lovelock's theorem singles out Einstein's tensor among those made from the metric. This is a smaller, pointwise statement
about light rays, and does not use it.
-/

namespace DimensionalUnification.OneRule

open DimensionalUnification.S0 DimensionalUnification.S6 DimensionalUnification.Chain
open Matrix Finset

noncomputable section

variable {d : ℕ}

/-! ## Curvature, and what an observer's frame does to it -/

/-- Curvature at a point: linear in the first slot, odd in each pair, even under exchange of the pairs, and cyclic. Linearity in
the other slots follows. -/
def curvatures (d : ℕ) : Submodule ℝ ((Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) where
  carrier := {C | (∀ u u' v w z, C (u + u') v w z = C u v w z + C u' v w z) ∧
    (∀ (a : ℝ) u v w z, C (a • u) v w z = a * C u v w z) ∧ (∀ u v w z, C u v w z = -C v u w z) ∧
    (∀ u v w z, C u v w z = C w z u v) ∧ (∀ u v w z, C u v w z + C v w u z + C w u v z = 0)}
  add_mem' := by
    rintro C D ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨fun u u' v w z => ?_, fun a u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_⟩ <;>
      simp only [Pi.add_apply]
    · rw [h1, k1]; ring
    · rw [h2, k2]; ring
    · rw [h3, k3]; ring
    · rw [h4, k4]
    · linarith [h5 u v w z, k5 u v w z]
  zero_mem' := by simp
  smul_mem' := by
    rintro a C ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun u u' v w z => ?_, fun b u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul]
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring
    · rw [h4]
    · linear_combination a * h5 u v w z

/-- Curvature at a point. -/
abbrev Curvature (d : ℕ) : Type := curvatures d

namespace Curvature

variable (C : Curvature d) (a : ℝ) (u u' v w z : Fin d → ℝ)

theorem swap : C.1 u v w z = -C.1 v u w z := C.2.2.2.1 u v w z
theorem pairs : C.1 u v w z = C.1 w z u v := C.2.2.2.2.1 u v w z
theorem swap' : C.1 u v w z = -C.1 u v z w := by rw [C.pairs, C.swap, C.pairs z w]
theorem add₁ : C.1 (u + u') v w z = C.1 u v w z + C.1 u' v w z := C.2.1 u u' v w z
theorem smul₁ : C.1 (a • u) v w z = a * C.1 u v w z := C.2.2.1 a u v w z
theorem add₂ : C.1 v (u + u') w z = C.1 v u w z + C.1 v u' w z := by
  rw [C.swap, C.add₁, C.swap u, C.swap u']; ring
theorem smul₂ : C.1 v (a • u) w z = a * C.1 v u w z := by rw [C.swap, C.smul₁, C.swap u]; ring
theorem add₃ : C.1 v w (u + u') z = C.1 v w u z + C.1 v w u' z := by
  rw [C.pairs, C.add₁, C.pairs u, C.pairs u']
theorem smul₃ : C.1 v w (a • u) z = a * C.1 v w u z := by rw [C.pairs, C.smul₁, C.pairs u]
theorem add₄ : C.1 v w z (u + u') = C.1 v w z u + C.1 v w z u' := by
  rw [C.pairs, C.add₂, C.pairs z u, C.pairs z u']
theorem smul₄ : C.1 v w z (a • u) = a * C.1 v w z u := by rw [C.pairs, C.smul₂, C.pairs z u]
theorem self : C.1 u u w z = 0 := by linarith [C.swap u u w z]
theorem self' : C.1 w z u u = 0 := by rw [C.pairs, C.self]

/-- The same curvature, read in the frame that `A` makes. -/
def pull (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (C : Curvature d) : Curvature d :=
  ⟨fun u v w z => C.1 (A u) (A v) (A w) (A z),
    fun u u' v w z => by simp only [map_add]; exact C.add₁ _ _ _ _ _,
    fun a u v w z => by simp only [map_smul]; exact C.smul₁ _ _ _ _ _,
    fun u v w z => C.swap _ _ _ _, fun u v w z => C.pairs _ _ _ _, fun u v w z => C.2.2.2.2.2 _ _ _ _⟩

/-- The bilinear form `C(u, p, v, p)`. -/
def along (C : Curvature d) (p : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => C.1 u p v p) (fun _ _ _ => C.add₁ _ _ _ _ _) (fun _ _ _ => C.smul₁ _ _ _ _ _)
    (fun _ _ _ => C.add₃ _ _ _ _ _) (fun _ _ _ => C.smul₃ _ _ _ _ _)

/-- The Ricci curvature along `k`: how fast light along `k` is focused. -/
def focusing (C : Curvature d) (k : Fin d → ℝ) : ℝ :=
  ∑ a, minkowskiMatrix d a a * C.1 (basisVec a) k (basisVec a) k

end Curvature

/-- A change of observer: a linear map that keeps the interval. -/
def IsFrameChange (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  ∀ u v, minkowskiForm (A u) (A v) = minkowskiForm u v

/-- **One rule for every observer.** A crossing along `k` reads the curvature linearly. The rule is the same in every frame, and it
grows as the square of the size of the crossing, as the heat does. -/
structure Rule (d : ℕ) where
  read : (Fin d → ℝ) → Curvature d →ₗ[ℝ] ℝ
  same : ∀ A, IsFrameChange A → ∀ C k, read k (C.pull A) = read (A k) C
  size : ∀ (a : ℝ) k C, read (a • k) C = a ^ 2 * read k C

theorem form_eq (u v : Fin d → ℝ) : minkowskiForm u v = ∑ i, minkowskiMatrix d i i * (u i * v i) := by
  simp only [minkowskiForm, dotProduct, minkowskiMatrix, mulVec_diagonal, diagonal_apply_eq]
  exact sum_congr rfl fun i _ => by ring

/-! ## A standard light ray -/

section Ray

variable {m : ℕ}

theorem form_split (u v : Fin (m + 2) → ℝ) :
    minkowskiForm u v = -(u 0 * v 0) + u 1 * v 1 + ∑ i : Fin m, u i.succ.succ * v i.succ.succ := by
  rw [form_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [minkowskiMatrix, add_assoc]

/-- The ray `e₀ + e₁`. -/
def ray (m : ℕ) : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else if i = 1 then 1 else 0
theorem ray_succ (i : Fin m) : ray m i.succ.succ = 0 := by simp [ray, Fin.ext_iff]
theorem ray_zero : ray m 0 = 1 := by simp [ray]
theorem ray_one : ray m 1 = 1 := by simp [ray]
/-- The ray the other way, `e₀ - e₁`. -/
def back (m : ℕ) : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
/-- A direction across the ray. -/
def across (i : Fin m) : Fin (m + 2) → ℝ := basisVec i.succ.succ

/-- Neither along the ray nor back along it. -/
def Across (t : Fin (m + 2) → ℝ) : Prop := t 0 = 0 ∧ t 1 = 0

theorem split (u : Fin (m + 2) → ℝ) : ∃ t, Across t ∧
    u = ((u 0 + u 1) / 2) • ray m + (((u 0 - u 1) / 2) • back m + t) := by
  refine ⟨fun i => if i = 0 then 0 else if i = 1 then 0 else u i, ⟨by simp, by simp⟩, ?_⟩
  ext i
  by_cases h0 : i = 0
  · subst h0; simp [ray, back]; ring
  · by_cases h1 : i = 1
    · subst h1; simp [ray, back]; ring
    · simp [ray, back, h0, h1]

/-- The boost that doubles the ray. -/
def boost (m : ℕ) : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) where
  toFun u i := if i = 0 then 5 / 4 * u 0 + 3 / 4 * u 1 else if i = 1 then 3 / 4 * u 0 + 5 / 4 * u 1 else u i
  map_add' u v := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a u := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem boost_frame : IsFrameChange (boost m) := by
  intro u v
  have h : ∀ (w : Fin (m + 2) → ℝ) (i : Fin m), boost m w i.succ.succ = w i.succ.succ := by
    intro w i
    have h1 : i.succ.succ ≠ (1 : Fin (m + 2)) := by simp [Fin.ext_iff]
    simp [boost, h1]
  rw [form_split, form_split]
  simp only [h]
  simp only [boost, LinearMap.coe_mk, AddHom.coe_mk, ite_true, one_ne_zero, ite_false]
  ring

theorem boost_ray : boost m (ray m) = (2 : ℝ) • ray m := by
  ext i
  simp only [boost, ray, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ite_true, one_ne_zero, ite_false]
  split_ifs <;> norm_num

theorem boost_back : boost m (back m) = (1 / 2 : ℝ) • back m := by
  ext i
  simp only [boost, back, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ite_true, one_ne_zero, ite_false]
  split_ifs <;> norm_num

theorem boost_across {t : Fin (m + 2) → ℝ} (ht : Across t) : boost m t = (1 : ℝ) • t := by
  ext i
  simp only [boost, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ht.1, ht.2]
  split_ifs with h0 h1
  · subst h0; rw [ht.1]; ring
  · subst h1; rw [ht.2]; ring
  · ring

/-- Curvature is fixed by its values on the ray, the ray back, and the directions across. -/
theorem eq_zero_of_frame (D : Curvature (m + 2))
    (h : ∀ a b c e, (a = ray m ∨ a = back m ∨ Across a) → (b = ray m ∨ b = back m ∨ Across b) →
      (c = ray m ∨ c = back m ∨ Across c) → (e = ray m ∨ e = back m ∨ Across e) → D.1 a b c e = 0) : D = 0 := by
  apply Subtype.ext
  funext u v w z
  have h1 : ∀ a b c, (a = ray m ∨ a = back m ∨ Across a) → (b = ray m ∨ b = back m ∨ Across b) →
      (c = ray m ∨ c = back m ∨ Across c) → D.1 a b c z = 0 := by
    intro a b c ha hb hc
    obtain ⟨t, ht, e⟩ := split z
    rw [e, D.add₄, D.add₄, D.smul₄, D.smul₄, h a b c _ ha hb hc (.inl rfl), h a b c _ ha hb hc (.inr (.inl rfl)),
      h a b c _ ha hb hc (.inr (.inr ht))]; ring
  have h2 : ∀ a b, (a = ray m ∨ a = back m ∨ Across a) → (b = ray m ∨ b = back m ∨ Across b) → D.1 a b w z = 0 := by
    intro a b ha hb
    obtain ⟨t, ht, e⟩ := split w
    rw [e, D.add₃, D.add₃, D.smul₃, D.smul₃, h1 a b _ ha hb (.inl rfl), h1 a b _ ha hb (.inr (.inl rfl)),
      h1 a b _ ha hb (.inr (.inr ht))]; ring
  have h3 : ∀ a, (a = ray m ∨ a = back m ∨ Across a) → D.1 a v w z = 0 := by
    intro a ha
    obtain ⟨t, ht, e⟩ := split v
    rw [e, D.add₂, D.add₂, D.smul₂, D.smul₂, h2 a _ ha (.inl rfl), h2 a _ ha (.inr (.inl rfl)),
      h2 a _ ha (.inr (.inr ht))]; ring
  obtain ⟨t, ht, e⟩ := split u
  rw [e, D.add₁, D.add₁, D.smul₁, D.smul₁, h3 _ (.inl rfl), h3 _ (.inr (.inl rfl)), h3 _ (.inr (.inr ht))]
  simp

/-- **Boosts leave only the tide across the ray.** Curvature whose tide across the ray is zero is read as zero. -/
theorem read_eq_zero (S : Rule (m + 2)) (D : Curvature (m + 2))
    (hD : ∀ s t, Across s → Across t → D.1 (ray m) s (ray m) t = 0) : S.read (ray m) D = 0 := by
  set P := Curvature.pull (boost m)
  have hP : ∀ X, S.read (ray m) (P X) = 4 * S.read (ray m) X := by
    intro X; rw [S.same _ boost_frame, boost_ray, S.size]; norm_num
  have key : P (P (P (P D))) - (15 / 4 : ℝ) • P (P (P D)) + (35 / 8 : ℝ) • P (P D) - (15 / 8 : ℝ) • P D + (1 / 4 : ℝ) • D = 0 := by
    apply eq_zero_of_frame
    have ev : ∀ {a : Fin (m + 2) → ℝ}, (a = ray m ∨ a = back m ∨ Across a) →
        (a = ray m ∧ boost m a = (2 : ℝ) • a) ∨ (a = back m ∧ boost m a = (1 / 2 : ℝ) • a) ∨
          (Across a ∧ boost m a = (1 : ℝ) • a) := by
      rintro a (rfl | rfl | h)
      · exact .inl ⟨rfl, boost_ray⟩
      · exact .inr (.inl ⟨rfl, boost_back⟩)
      · exact .inr (.inr ⟨h, boost_across h⟩)
    have val : ∀ (p q r s : ℝ) a b c e, boost m a = p • a → boost m b = q • b → boost m c = r • c → boost m e = s • e →
        ∀ X : Curvature (m + 2), (P X).1 a b c e = p * q * r * s * X.1 a b c e := by
      intro p q r s a b c e ha hb hc he X
      change X.1 (boost m a) (boost m b) (boost m c) (boost m e) = _
      rw [ha, hb, hc, he, X.smul₁, X.smul₂, X.smul₃, X.smul₄]; ring
    intro a b c e ha hb hc he
    have fin : ∀ p q r s : ℝ, boost m a = p • a → boost m b = q • b → boost m c = r • c → boost m e = s • e →
        ((p * q * r * s - 2) * (p * q * r * s - 1) * (p * q * r * s - 1 / 2) * (p * q * r * s - 1 / 4) = 0 ∨
          D.1 a b c e = 0) →
        (P (P (P (P D))) - (15 / 4 : ℝ) • P (P (P D)) + (35 / 8 : ℝ) • P (P D) - (15 / 8 : ℝ) • P D + (1 / 4 : ℝ) • D).1
          a b c e = 0 := by
      intro p q r s h1 h2 h3 h4 h
      have v := val p q r s a b c e h1 h2 h3 h4
      change (P (P (P (P D)))).1 a b c e - 15 / 4 * (P (P (P D))).1 a b c e + 35 / 8 * (P (P D)).1 a b c e
        - 15 / 8 * (P D).1 a b c e + 1 / 4 * D.1 a b c e = 0
      rw [v, v (P (P D)), v (P D), v D]
      rcases h with h | h
      · linear_combination D.1 a b c e * h
      · rw [h]; ring
    rcases ev ha with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases ev hb with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
      rcases ev hc with ⟨hc, ec⟩ | ⟨hc, ec⟩ | ⟨hc, ec⟩ <;> rcases ev he with ⟨he, ee⟩ | ⟨he, ee⟩ | ⟨he, ee⟩ <;>
      refine fin _ _ _ _ ea eb ec ee ?_ <;>
      first
      | (left; norm_num; done)
      | (right; subst ha hb; exact D.self _ _ _)
      | (right; subst hc he; exact D.self' _ _ _)
      | (right; subst ha hc; exact hD _ _ hb he)
      | (right; subst ha he; rw [D.swap', hD _ _ hb hc, neg_zero])
      | (right; subst hb hc; rw [D.swap, hD _ _ ha he, neg_zero])
      | (right; subst hb he; rw [D.swap, D.swap', hD _ _ ha hc]; norm_num)
  have h := congrArg (S.read (ray m)) key
  simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul, hP] at h
  linarith

/-! ### The tide itself -/

/-- The area element spanned with the ray and the direction `i` across it. -/
def tilt (i : Fin m) (u v : Fin (m + 2) → ℝ) : ℝ :=
  (u 0 + u 1) * v i.succ.succ - (v 0 + v 1) * u i.succ.succ

/-- A plane wave along the ray, with a tide in the directions `i` and `j`. -/
def wave (i j : Fin m) : Curvature (m + 2) :=
  ⟨fun u v w z => (tilt i u v * tilt j w z + tilt j u v * tilt i w z) / 8, by
    refine ⟨fun u u' v w z => ?_, fun a u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_⟩ <;>
      simp only [tilt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring⟩

/-- A quarter turn from `i` to `j`, both across the ray. -/
def turn (i j : Fin m) : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) where
  toFun u a := if a = i.succ.succ then u j.succ.succ else if a = j.succ.succ then -u i.succ.succ else u a
  map_add' u v := by ext a; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a u := by ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem turn_apply (i j : Fin m) (u : Fin (m + 2) → ℝ) (a) : turn i j u a =
    if a = i.succ.succ then u j.succ.succ else if a = j.succ.succ then -u i.succ.succ else u a := rfl

theorem turn_low (i j : Fin m) (u : Fin (m + 2) → ℝ) : turn i j u 0 = u 0 ∧ turn i j u 1 = u 1 := by
  have h : ∀ k : Fin m, (1 : Fin (m + 2)) ≠ k.succ.succ := by intro k; simp [Fin.ext_iff]
  have h' : ∀ k : Fin m, (0 : Fin (m + 2)) ≠ k.succ.succ := by intro k; simp [Fin.ext_iff]
  constructor <;> simp [turn_apply, h, h']

theorem turn_frame {i j : Fin m} : IsFrameChange (turn i j) := by
  intro u v
  rw [form_split, form_split, (turn_low i j u).1, (turn_low i j u).2, (turn_low i j v).1, (turn_low i j v).2]
  congr 1
  refine Finset.sum_equiv (Equiv.swap i j) (by simp) fun a _ => ?_
  simp only [turn_apply, Fin.succ_inj]
  by_cases hi : a = i
  · subst hi; simp
  · by_cases hj : a = j
    · subst hj; simp [hi]
    · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem turn_ray (i j : Fin m) : turn i j (ray m) = ray m := by
  ext a
  rw [turn_apply, ray_succ, ray_succ]
  split_ifs with h1 h2
  · rw [h1, ray_succ]
  · rw [h2, ray_succ, neg_zero]
  · rfl

theorem tilt_turn {i j : Fin m} (hij : i ≠ j) (u v : Fin (m + 2) → ℝ) :
    tilt i (turn i j u) (turn i j v) = tilt j u v ∧ tilt j (turn i j u) (turn i j v) = -tilt i u v := by
  simp only [tilt, (turn_low i j u).1, (turn_low i j u).2, (turn_low i j v).1, (turn_low i j v).2, turn_apply,
    Fin.succ_inj, ite_true, hij.symm, ite_false]
  exact ⟨trivial, by ring⟩

/-- **Turns leave only the trace.** A mixed tide is read as zero, and every direction across the ray is read alike. -/
theorem read_wave (S : Rule (m + 2)) {i j : Fin m} (hij : i ≠ j) :
    S.read (ray m) (wave i j) = 0 ∧ S.read (ray m) (wave i i) = S.read (ray m) (wave j j) := by
  have h1 : (wave i j).pull (turn i j) = -wave i j := by
    apply Subtype.ext; funext u v w z
    change (tilt i _ _ * tilt j _ _ + tilt j _ _ * tilt i _ _) / 8 = -((tilt i u v * tilt j w z + tilt j u v * tilt i w z) / 8)
    rw [(tilt_turn hij u v).1, (tilt_turn hij u v).2, (tilt_turn hij w z).1, (tilt_turn hij w z).2]; ring
  have h2 : (wave i i).pull (turn i j) = wave j j := by
    apply Subtype.ext; funext u v w z
    change (tilt i _ _ * tilt i _ _ + tilt i _ _ * tilt i _ _) / 8 = (tilt j u v * tilt j w z + tilt j u v * tilt j w z) / 8
    rw [(tilt_turn hij u v).1, (tilt_turn hij w z).1]
  constructor
  · have := S.same _ (turn_frame (i := i) (j := j)) (wave i j) (ray m)
    rw [h1, turn_ray, map_neg] at this
    linarith
  · rw [← h2, S.same _ turn_frame, turn_ray]

theorem across_sum {t : Fin (m + 2) → ℝ} (ht : Across t) : t = ∑ i : Fin m, t i.succ.succ • across i := by
  ext a
  rw [Finset.sum_apply]
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · rw [ht.1]; exact (sum_eq_zero fun i _ => by simp [across, basisVec, Fin.ext_iff]).symm
  · have : t (Fin.succ 0) = 0 := ht.2
    rw [this]; exact (sum_eq_zero fun i _ => by simp [across, basisVec, Fin.ext_iff]).symm
  · rw [sum_eq_single a (fun b _ hb => by simp [across, basisVec, hb.symm]) (by simp)]
    simp [across, basisVec]

/-- The curvature is a sum of plane waves, as far as the ray can read it. -/
theorem read_ray (S : Rule (m + 2)) (C : Curvature (m + 2)) : S.read (ray m) C =
    ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * S.read (ray m) (wave i j) := by
  have h := read_eq_zero S (C - ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) • wave i j) ?_
  · rw [map_sub, sub_eq_zero] at h
    rw [h]; simp only [map_sum, map_smul, smul_eq_mul]
  · intro s t hs ht
    have ev : ∀ i j : Fin m, (wave i j).1 (ray m) s (ray m) t =
        (s i.succ.succ * t j.succ.succ + s j.succ.succ * t i.succ.succ) / 2 := by
      intro i j
      change (tilt i _ _ * tilt j _ _ + tilt j _ _ * tilt i _ _) / 8 = _
      simp only [tilt, ray_succ, ray_zero, ray_one]; ring
    have hC : C.1 (ray m) s (ray m) t = ∑ i : Fin m, ∑ j : Fin m,
        s i.succ.succ * (t j.succ.succ * C.1 (across i) (ray m) (across j) (ray m)) := by
      have : C.1 (ray m) s (ray m) t = C.along (ray m) s t := by
        change _ = C.1 s (ray m) t (ray m); rw [C.swap, C.swap', neg_neg]
      rw [this]
      conv_lhs => rw [across_sum hs, across_sum ht]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by change _ = s _ * (t _ * C.along (ray m) _ _); ring
    have hsub : ∀ X : Curvature (m + 2), (C - X).1 (ray m) s (ray m) t = C.1 (ray m) s (ray m) t - X.1 (ray m) s (ray m) t :=
      fun _ => rfl
    have hsum : (∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) • wave i j).1 (ray m) s (ray m) t =
        ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * (wave i j).1 (ray m) s (ray m) t := by
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsub, hsum, hC, sub_eq_zero]
    simp only [ev]
    have hsymm : ∀ i j : Fin m, C.1 (across i) (ray m) (across j) (ray m) = C.1 (across j) (ray m) (across i) (ray m) :=
      fun i j => C.pairs _ _ _ _
    have e : ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * (s j.succ.succ * t i.succ.succ) =
        ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * (s i.succ.succ * t j.succ.succ) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm]
    have e2 : ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) *
        ((s i.succ.succ * t j.succ.succ + s j.succ.succ * t i.succ.succ) / 2) =
        (∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * (s i.succ.succ * t j.succ.succ) +
          ∑ i : Fin m, ∑ j : Fin m, C.1 (across i) (ray m) (across j) (ray m) * (s j.succ.succ * t i.succ.succ)) / 2 := by
      simp only [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e2, e, add_self_div_two]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem focusing_ray (C : Curvature (m + 2)) :
    C.focusing (ray m) = ∑ i : Fin m, C.1 (across i) (ray m) (across i) (ray m) := by
  have hr : ray m = basisVec 0 + basisVec 1 := by
    ext i; simp only [ray, basisVec, Pi.add_apply, Pi.single_apply]
    split_ifs with h0 h1 h1 <;> simp_all
  rw [Curvature.focusing, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
  have e0 : C.1 (basisVec 0) (ray m) (basisVec 0) (ray m) = C.1 (basisVec 0) (basisVec 1) (basisVec 0) (basisVec 1) := by
    rw [hr, C.add₂, C.self, C.add₄, C.self']; ring
  have e1 : C.1 (basisVec 1) (ray m) (basisVec 1) (ray m) = C.1 (basisVec 0) (basisVec 1) (basisVec 0) (basisVec 1) := by
    rw [hr, C.add₂, C.self, C.add₄, C.self', C.swap, C.swap']; ring
  rw [h1, e0, e1]
  simp [minkowskiMatrix, across]

/-- On the standard ray, the only thing a rule can read is the focusing. -/
theorem exists_const (S : Rule (m + 1 + 2)) :
    ∃ c : ℝ, ∀ C, S.read (ray (m + 1)) C = c * C.focusing (ray (m + 1)) := by
  refine ⟨S.read (ray _) (wave 0 0), fun C => ?_⟩
  rw [read_ray, focusing_ray, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by rw [(read_wave S hj.symm).1, mul_zero]) (by simp)]
  have : S.read (ray (m + 1)) (wave i i) = S.read (ray (m + 1)) (wave 0 0) := by
    by_cases h : i = 0
    · rw [h]
    · exact (read_wave S h).2
  rw [this, mul_comm]

end Ray

/-! ## Every light ray -/

/-- Reflection in the direction `u`. -/
def mirror (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v := v - (2 * minkowskiForm u v / minkowskiForm u u) • u
  map_add' v w := by
    ext i; simp only [minkowskiForm, mulVec_add, dotProduct_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' a v := by
    ext i; simp only [minkowskiForm, mulVec_smul, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

theorem form_comm (u v : Fin d → ℝ) : minkowskiForm u v = minkowskiForm v u := by
  rw [form_eq, form_eq]; exact sum_congr rfl fun i _ => by ring

theorem form_sub_smul (v w u : Fin d → ℝ) (a b : ℝ) : minkowskiForm (v - a • u) (w - b • u) =
    minkowskiForm v w - b * minkowskiForm v u - a * minkowskiForm u w + a * b * minkowskiForm u u := by
  simp only [form_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem mirror_frame {u : Fin d → ℝ} (hu : minkowskiForm u u ≠ 0) : IsFrameChange (mirror u) := by
  intro v w
  change minkowskiForm (v - (2 * minkowskiForm u v / minkowskiForm u u) • u)
    (w - (2 * minkowskiForm u w / minkowskiForm u u) • u) = _
  rw [form_sub_smul, form_comm v u]
  field_simp
  ring

/-- The focusing does not depend on the frame. -/
theorem focusing_pull {A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hA : IsFrameChange A) (C : Curvature d) (k : Fin d → ℝ) :
    (C.pull A).focusing k = C.focusing (A k) := by
  set M := LinearMap.toMatrix' A
  set g := minkowskiMatrix d
  have hAe : ∀ i, A (basisVec i) = ∑ j, M j i • basisVec j := by
    intro i; ext a
    simp [M, basisVec, LinearMap.toMatrix'_apply, Finset.sum_apply, Pi.single_apply]
  have hgg : g * g = 1 := by
    simp only [g, minkowskiMatrix, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; ext i; split_ifs <;> norm_num
  have h1 : Mᵀ * g * M = g := by
    ext i j
    have h := hA (basisVec i) (basisVec j)
    have hv : ∀ v, A v = M *ᵥ v := fun v => (LinearMap.toMatrix'_mulVec A v).symm
    rw [minkowskiForm, minkowskiForm, basisVec_dotProduct_mulVec, hv, hv, mulVec_mulVec, ← vecMul_transpose,
      ← dotProduct_mulVec, mulVec_mulVec, basisVec_dotProduct_mulVec, ← Matrix.mul_assoc] at h
    exact h
  have h2 : M * g * Mᵀ = g := by
    have h3 : (g * Mᵀ * g) * M = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h1, hgg]
    have h4 : M * (g * Mᵀ * g) = 1 := mul_eq_one_comm.mp h3
    calc M * g * Mᵀ = M * (g * Mᵀ * g) * g := by simp only [Matrix.mul_assoc, hgg, Matrix.mul_one]
      _ = g := by rw [h4, Matrix.one_mul]
  have h5 : ∀ i j, ∑ a, g a a * (M i a * M j a) = g i j := by
    intro i j
    rw [← congrFun (congrFun h2 i) j, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    simp only [g, minkowskiMatrix, mul_diagonal, diagonal_apply_eq, transpose_apply]; ring
  have h6 : ∀ a, (C.pull A).1 (basisVec a) k (basisVec a) k =
      ∑ i, ∑ j, M i a * (M j a * C.along (A k) (basisVec i) (basisVec j)) := by
    intro a
    change C.along (A k) (A (basisVec a)) (A (basisVec a)) = _
    rw [hAe]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [Curvature.focusing, Curvature.focusing]
  simp only [h6, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · change _ = g i i * C.along (A k) (basisVec i) (basisVec i)
    rw [← h5 i i, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  · intro j _ hj
    have : ∑ a, g a a * (M i a * (M j a * C.along (A k) (basisVec i) (basisVec j))) =
        (∑ a, g a a * (M i a * M j a)) * C.along (A k) (basisVec i) (basisVec j) := by
      rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
    rw [this, h5 i j]
    simp [g, minkowskiMatrix, diagonal_apply_ne _ hj.symm]
  · simp

theorem focusing_smul (C : Curvature d) (a : ℝ) (k : Fin d → ℝ) : C.focusing (a • k) = a ^ 2 * C.focusing k := by
  simp only [Curvature.focusing, C.smul₂, C.smul₄, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Two light rays that are orthogonal are the same ray. -/
theorem parallel_of_form_zero {m : ℕ} {k : Fin (m + 2) → ℝ} (hk : IsNull k) (h : minkowskiForm (ray m) k = 0) :
    k = k 0 • ray m := by
  have h01 : k 1 = k 0 := by
    rw [form_split] at h
    simp only [ray_succ, ray_zero, ray_one, zero_mul, sum_const_zero] at h
    linarith
  have h2 : ∑ i : Fin m, k i.succ.succ * k i.succ.succ = 0 := by
    have := hk.1; rw [form_split, h01] at this; linarith
  have h3 : ∀ i : Fin m, k i.succ.succ = 0 := fun i =>
    mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp h2 i (mem_univ _))
  ext a
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · simp [ray_zero]
  · have : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
    rw [this, h01]; simp [ray_one]
  · rw [h3, Pi.smul_apply, ray_succ, smul_zero]

/-- **The focusing is the only thing that one rule can read.** With three or more dimensions, any linear reading of the curvature
along light that is the same for every observer is a fixed multiple of the focusing. -/
theorem Rule.eq_focusing (hd : 3 ≤ d) (S : Rule d) :
    ∃ c : ℝ, ∀ C k, IsNull k → S.read k C = c * C.focusing k := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + 2 := ⟨d - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_const S
  refine ⟨c, fun C k hk => ?_⟩
  set r := ray (m + 1)
  have hrr : minkowskiForm r r = 0 := by
    rw [form_split]; simp only [r, ray_succ, ray_zero, ray_one, mul_zero, sum_const_zero]; ring
  by_cases h : minkowskiForm r k = 0
  · rw [parallel_of_form_zero hk h, S.size, focusing_smul, hc]; ring
  · have huu : minkowskiForm (r - k) (r - k) = -2 * minkowskiForm r k := by
      have := form_sub_smul r r k 1 1
      rw [one_smul, hrr, hk.1, form_comm k r] at this
      rw [this]; ring
    have hu : minkowskiForm (r - k) (r - k) ≠ 0 := by rw [huu]; exact mul_ne_zero (by norm_num) h
    have hur : minkowskiForm (r - k) r = -minkowskiForm r k := by
      have := form_sub_smul r r k 1 0
      rw [one_smul, zero_smul, sub_zero, hrr, form_comm k r] at this
      rw [this]; ring
    have hm : mirror (r - k) r = k := by
      change r - (2 * minkowskiForm (r - k) r / minkowskiForm (r - k) (r - k)) • (r - k) = k
      rw [hur, huu, show 2 * -minkowskiForm r k / (-2 * minkowskiForm r k) = 1 by field_simp, one_smul]
      abel
    have hA := mirror_frame hu
    rw [← hm, ← S.same _ hA, hc, focusing_pull hA]

/-- The focusing itself is such a rule. -/
def focusRule (d : ℕ) (a : ℝ) : Rule d where
  read k :=
    { toFun := fun C => a * C.focusing k
      map_add' := fun C D => by
        change a * ∑ i, _ * (C.1 _ _ _ _ + D.1 _ _ _ _) = _
        simp only [mul_add, sum_add_distrib]; rfl
      map_smul' := fun b C => by
        change a * ∑ i, _ * (b * C.1 _ _ _ _) = b * (a * ∑ i, _ * C.1 _ _ _ _)
        simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring }
  same A hA C k := by change a * _ = a * _; rw [focusing_pull hA]
  size b k C := by change a * _ = b ^ 2 * (a * _); rw [focusing_smul]; ring

/-- Every symmetric matrix is, along light, the focusing of some curvature. -/
theorem exists_curvature (hd : 3 ≤ d) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm) :
    ∃ C : Curvature d, ∀ k, IsNull k → C.focusing k = k ⬝ᵥ (R *ᵥ k) := by
  set h : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun u v => u ⬝ᵥ (R *ᵥ v)
  have hs : ∀ u v, h u v = h v u := fun u v => symm_dotProduct_mulVec_comm hR v u
  have ha : ∀ u u' v, h (u + u') v = h u v + h u' v := fun _ _ _ => add_dotProduct _ _ _
  have hm : ∀ (a : ℝ) u v, h (a • u) v = a * h u v := fun _ _ _ => by simp [h]
  have fa : ∀ u u' v : Fin d → ℝ, minkowskiForm (u + u') v = minkowskiForm u v + minkowskiForm u' v :=
    fun _ _ _ => add_dotProduct _ _ _
  have fm : ∀ (a : ℝ) (u v : Fin d → ℝ), minkowskiForm (a • u) v = a * minkowskiForm u v := fun _ _ _ => by simp [minkowskiForm]
  have hd' : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨⟨fun u v w z => (h u w * minkowskiForm v z + h v z * minkowskiForm u w - h u z * minkowskiForm v w
    - h v w * minkowskiForm u z) / (d - 2), ?_⟩, fun k hk => ?_⟩
  · refine ⟨fun u u' v w z => ?_, fun a u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_, fun u v w z => ?_⟩
    · simp only [ha, fa]; ring
    · simp only [hm, fm]; ring
    · ring
    · beta_reduce; rw [hs w u, hs z v, hs w v, hs z u, form_comm w u, form_comm z v, form_comm w v, form_comm z u]; ring
    · beta_reduce; rw [hs w u, hs v u, hs w v, form_comm w u, form_comm v u, form_comm w v]; ring
  · have e1 : ∀ a, minkowskiForm (basisVec a) (basisVec a) = minkowskiMatrix d a a := fun a =>
      basisVec_dotProduct_mulVec _ _ _
    have e2 : ∀ a, minkowskiForm k (basisVec a) = minkowskiMatrix d a a * k a := by
      intro a
      rw [form_comm]
      simp [minkowskiForm, basisVec, minkowskiMatrix, mulVec_diagonal, single_dotProduct]
    have e3 : ∀ a, minkowskiForm (basisVec a) k = minkowskiMatrix d a a * k a := fun a => by rw [form_comm, e2]
    have e4 : ∀ a, minkowskiMatrix d a a * minkowskiMatrix d a a = 1 := by
      intro a; simp only [minkowskiMatrix, diagonal_apply_eq]; split_ifs <;> norm_num
    have e5 : ∑ a, k a * h (basisVec a) k = h k k := by
      simp only [h, basisVec, single_dotProduct, one_mul]; rfl
    change ∑ a, minkowskiMatrix d a a * ((h (basisVec a) (basisVec a) * minkowskiForm k k
      + h k k * minkowskiForm (basisVec a) (basisVec a) - h (basisVec a) k * minkowskiForm k (basisVec a)
      - h k (basisVec a) * minkowskiForm (basisVec a) k) / (d - 2)) = h k k
    have e6 : ∀ a, minkowskiMatrix d a a * ((h (basisVec a) (basisVec a) * minkowskiForm k k
      + h k k * minkowskiForm (basisVec a) (basisVec a) - h (basisVec a) k * minkowskiForm k (basisVec a)
      - h k (basisVec a) * minkowskiForm (basisVec a) k) / (d - 2)) = (h k k - 2 * (k a * h (basisVec a) k)) / (d - 2) := by
      intro a
      rw [hk.1, e1, e2, e3, hs k (basisVec a)]
      linear_combination (h k k - 2 * (k a * h (basisVec a) k)) / (d - 2) * e4 a
    simp only [e6]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, e5]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-! ## Area is what the crossings count -/

/-- **The inputs of the core, without area.** A crossing registers what one rule, the same for every observer and at every point,
reads of the curvature there. -/
structure Reads {M : Type*} (F : SpacetimeHorizonField M d) where
  crossing : ∀ x k, IsNull k → Crossing (horizonBath (F.horizon x))
  /-- The heat through the horizon is the heat of clearing the record. -/
  heat_eq : ∀ x k hk, (F.horizon x).deltaQ k = (crossing x k hk).clear.heat
  curvature : M → Curvature d
  /-- `F.R` is the Ricci curvature of `curvature`. -/
  ricci : ∀ x k, IsNull k → (curvature x).focusing k = k ⬝ᵥ (F.R x *ᵥ k)
  rule : Rule d
  reads : ∀ x k hk, (crossing x k hk).registered = rule.read k (curvature x)

/-- The same horizons, with `η` for the count per unit of area. -/
def withEta {M : Type*} (F : SpacetimeHorizonField M d) (η : ℝ) (hη : 0 < η) : SpacetimeHorizonField M d :=
  { F with
    η := η
    η_pos := hη
    horizon := fun x => { F.horizon x with η := η, η_pos := hη }
    horizon_η := fun _ => rfl
    horizon_T := F.horizon_T
    horizon_R := F.horizon_R
    horizon_ħ := F.horizon_ħ
    horizon_c := F.horizon_c }

namespace Reads

variable {M : Type*} {F : SpacetimeHorizonField M d}

/-- **Area is the only thing it can count.** One constant relates what every crossing registers to the area it adds. -/
theorem counts_area (hd : 3 ≤ d) (R : Reads F) :
    ∃ σ : ℝ, ∀ x k hk, (R.crossing x k hk).registered = σ * (F.horizon x).deltaA k := by
  obtain ⟨c, hc⟩ := R.rule.eq_focusing hd
  refine ⟨c / F.c, fun x k hk => ?_⟩
  rw [R.reads, hc _ _ hk, R.ricci x k hk, (F.horizon x).raychaudhuri_area k hk, F.horizon_R, F.horizon_c]
  have := F.c_pos.ne'
  field_simp

/-- **Einstein's equation, from one rule.** Let one crossing register something and add area. Then area counts what
every crossing registers, at one positive rate `η`, and nothing is wasted exactly when Einstein's equation holds with
`G = 1/(4ħη)`. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) (R : Reads F)
    (hsome : ∃ x k hk, 0 < (R.crossing x k hk).registered ∧ 0 < (F.horizon x).deltaA k) :
    ∃ η : ℝ, 0 < η ∧ (∀ x k hk, η * (F.horizon x).deltaA k = (R.crossing x k hk).registered) ∧
      ((∀ x k hk, (R.crossing x k hk).waste = 0) ↔
        ∃ Λ : ℝ, ∀ x : M,
          F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
            (8 * Real.pi * newtonG F.ħ η) • F.T x) := by
  obtain ⟨σ, hσ⟩ := R.counts_area hd
  obtain ⟨x, k, hk, h1, h2⟩ := hsome
  have hpos : 0 < σ := by rw [hσ] at h1; exact (pos_iff_pos_of_mul_pos h1).mpr h2
  refine ⟨σ, hpos, fun x k hk => (hσ x k hk).symm, ?_⟩
  let S : Registers (withEta F σ hpos) :=
    { crossing := R.crossing, heat_eq := R.heat_eq, area_counts := fun x k hk => (hσ x k hk).symm }
  exact S.einstein_iff_nothing_wasted hd

/-- **Nothing is lost.** Wherever area counts what crossings register, they do read the curvature by one rule. -/
theorem of_registers (hd : 3 ≤ d) (R : Registers F) : ∃ S : Reads F, S.crossing = R.crossing := by
  have h : ∀ x, ∃ C : Curvature d, ∀ k, IsNull k → C.focusing k = k ⬝ᵥ (F.R x *ᵥ k) := fun x =>
    exists_curvature hd (F.horizon_R x ▸ (F.horizon x).R_symm)
  choose C hC using h
  refine ⟨⟨R.crossing, R.heat_eq, C, hC, focusRule d (F.η * F.c), fun x k hk => ?_⟩, rfl⟩
  change _ = F.η * F.c * _
  rw [← R.area_counts, (F.horizon x).raychaudhuri_area k hk, F.horizon_R, F.horizon_c, hC x k hk]
  ring

/-- **The inputs hold together with matter present.** Dust meets them, with a crossing that registers something and adds area. -/
theorem exists_reads (hd : 3 ≤ d) : ∃ R : Reads (dustField d), (∀ x k hk, (R.crossing x k hk).waste = 0) ∧
    ∃ x k hk, 0 < (R.crossing x k hk).registered ∧ 0 < ((dustField d).horizon x).deltaA k := by
  obtain ⟨⟨R, hR⟩, -⟩ := exists_registers (d := d) (by omega)
  obtain ⟨S, hS⟩ := of_registers hd R
  have hk := isNull_time_add_space hd ⟨1, by omega⟩ one_ne_zero 1 (by norm_num)
  have hA : 0 < ((dustField d).horizon ()).deltaA ((1 : ℝ) • basisVec ⟨0, by omega⟩ + (1 : ℝ) • basisVec ⟨1, by omega⟩) := by
    change 0 < _ ⬝ᵥ (((2 * Real.pi) • dust d) *ᵥ _)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, symm_quad_two (dust_symm d)]
    have : 0 < Real.pi := Real.pi_pos
    simp [dust, this]
  refine ⟨S, fun x k hk => by rw [hS]; exact hR x k hk, (), _, hk, ?_, hA⟩
  rw [hS, ← R.area_counts]
  exact mul_pos one_pos hA

end Reads

end

end DimensionalUnification.OneRule

#print axioms DimensionalUnification.OneRule.Rule.eq_focusing
#print axioms DimensionalUnification.OneRule.Reads.counts_area
#print axioms DimensionalUnification.OneRule.Reads.einstein_iff_nothing_wasted
#print axioms DimensionalUnification.OneRule.Reads.of_registers
#print axioms DimensionalUnification.OneRule.Reads.exists_reads
