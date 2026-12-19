import Unification.RegistrationHeat.LinkArea
import Unification.RegistrationHeat.AreaMetricLorentz
import Unification.Geometry

/-!
# The metric the link counts define, and its light rays

Section W, step 3. Section R's (iii), `LinkMetric`, says that the area change of a horizon
pencil, `δA = c k·R k` (Raychaudhuri), is `a ×` the links the cross-section gains, to within one
link. Here the metric is taken to be the one whose areas count exchange links, and it is shown
that its Ricci tensor, and so the focusing that the library's light-ray theorems compute from a
metric, is a function of the link counts alone.

**§1 At a point: the Lorentzian metric is fixed exactly.**
* `neg_not_lorentzian` (THEOREM): in `d ≥ 3`, if `g` has signature `(−, +, …, +)` then `−g` does
  not. So the sign left open by `AreaMetricLorentz.gram_unique` is fixed by the signature.
* `AreasCountLinks count g` (definition): a 2-plane is spacelike for `g` exactly when links cross
  it (`count > 0`), and then its squared area is the squared count (area in units of the area per
  link).
* `areasCountLinks_unique` (THEOREM): two Lorentzian forms whose areas count the same links are
  equal. `areasCountLinks_self` (THEOREM): every form's own areas satisfy it, so the hypothesis is
  inhabited by every Lorentzian `g`.

**§2 A field.** `gAt m x` is the matrix of a `Geometry.Metric` at `x`.
* `LinkMetricField count m` (NAMED HYPOTHESIS, the content of steps 1–2 at every point): at every
  `x`, `gAt m x` is Lorentzian and its areas count the links `count x`.
* `linkMetricField_unique`, `inv_unique`, `ricci_unique` (THEOREMS): two smooth metrics with the same
  link counts have the same components, the same inverse, and the same Ricci tensor. The library's
  focusing theorems (`raychaudhuri_focusing_jet`, D¹³, any metric, first order;
  `conformal_clausius_iff_einstein`, exact rays for `e^{2φ}η`) compute `dθ/dλ = −Ric(u,u)` from the
  metric; with the metric fixed by the counts, that rate is a property of the counts.

**§3 What then remains of `LinkMetric`: whole links.**
* `WholeLinks` (NAMED HYPOTHESIS): each cross-section of a pencil holds the whole part of its link
  count (`B.start k = ⌊N₀ k⌋`, `B.linksStop k = ⌊N₁ k⌋`, real counts `N₀, N₁ ≥ 0`), and `δA` is
  `a ×` the change of the real count. The second clause is what Raychaudhuri for the link metric
  supplies (the real count is the metric area over `a`), at the order the library proves it.
* `linkMetric_of_wholeLinks` (THEOREM): `WholeLinks` ⇒ `LinkMetric`. The error is two roundings,
  each in `[0, a)`, whose difference lies in `(−a, a)`.
* `einstein_of_whole_links` (THEOREM): Einstein's equation from `NoInterior`, (ii) and `WholeLinks`.

What the Lean statement of `WholeLinks` does not contain: it takes the real counts `N₀, N₁` as
data and does not compute them as integrals of the link density over the pencil's cross-sections;
that integral (the Crofton count of a finite surface, and the whole number of links that cross it)
is NOT SHOWN.
-/

namespace Unification.RegistrationCore.LinkMetricField

open Matrix Unification.Jacobson HorizonPencil BoundaryRecord GrowingRecord LinkArea
open Unification.RegistrationCore.AreaMetricLorentz

/-! ## §1 At a point -/

section Point

variable {d : ℕ}

theorem minkowski_form_nonneg_of_zero {w : Fin d → ℝ} (hw : ∀ h : 0 < d, w ⟨0, h⟩ = 0) :
    0 ≤ w ⬝ᵥ minkowskiMatrix d *ᵥ w := by
  simp only [minkowskiMatrix, mulVec_diagonal, dotProduct]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with h
  · have : i = ⟨0, by omega⟩ := Fin.ext h
    rw [this, hw (by omega)]; simp
  · nlinarith [mul_self_nonneg (w i)]

theorem lorentz_symm {g : Matrix (Fin d) (Fin d) ℝ} (hg : IsLorentzian g) : g.IsSymm := by
  obtain ⟨P, _, rfl⟩ := hg
  unfold IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp [minkowskiMatrix, Matrix.mul_assoc]

/-- **THEOREM** (the signature fixes the sign). In `d ≥ 3`, if `g` is Lorentzian then `−g` is
not: `g` has a positive-definite 2-plane, and `η` has no negative-definite one. -/
theorem neg_not_lorentzian (hd : 3 ≤ d) {g : Matrix (Fin d) (Fin d) ℝ} (hg : IsLorentzian g) :
    ¬ IsLorentzian (-g) := by
  rintro ⟨Q, hQ, hQg⟩
  obtain ⟨P, hP, rfl⟩ := hg
  set z : Fin d := ⟨0, by omega⟩
  set b : Fin d := ⟨1, by omega⟩
  set c : Fin d := ⟨2, by omega⟩
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  set u := P⁻¹ *ᵥ e b
  set v := P⁻¹ *ᵥ e c
  have PP : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have gform : ∀ x y, x ⬝ᵥ (Pᵀ * minkowskiMatrix d * P) *ᵥ y =
      (P *ᵥ x) ⬝ᵥ minkowskiMatrix d *ᵥ (P *ᵥ y) := form_congr _ _
  have Pu : P *ᵥ u = e b := by
    show P *ᵥ (P⁻¹ *ᵥ e b) = e b; rw [mulVec_mulVec, PP, one_mulVec]
  have Pv : P *ᵥ v = e c := by
    show P *ᵥ (P⁻¹ *ᵥ e c) = e c; rw [mulVec_mulVec, PP, one_mulVec]
  have ηbb : e b ⬝ᵥ minkowskiMatrix d *ᵥ e b = 1 := by
    rw [form_e]; simp [minkowskiMatrix, b]
  have ηcc : e c ⬝ᵥ minkowskiMatrix d *ᵥ e c = 1 := by
    rw [form_e]; simp [minkowskiMatrix, c]
  have ηbc : e b ⬝ᵥ minkowskiMatrix d *ᵥ e c = 0 := by
    rw [form_e]; simp [minkowskiMatrix, diagonal_apply, hbc]
  -- the forms through `Q`
  have qform : ∀ x y, -(x ⬝ᵥ (Pᵀ * minkowskiMatrix d * P) *ᵥ y) =
      (Q *ᵥ x) ⬝ᵥ minkowskiMatrix d *ᵥ (Q *ᵥ y) := by
    intro x y
    rw [← form_congr, ← hQg, neg_mulVec, dotProduct_neg]
  have quu := qform u u
  have qvv := qform v v
  have quv := qform u v
  rw [gform, Pu, ηbb] at quu
  rw [gform, Pv, ηcc] at qvv
  rw [gform, Pu, Pv, ηbc, neg_zero] at quv
  set U := Q *ᵥ u
  set V := Q *ᵥ v
  set w := (V z) • U - (U z) • V
  have hw0 : ∀ h : 0 < d, w ⟨0, h⟩ = 0 := fun h => by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : (⟨0, h⟩ : Fin d) = z := rfl
    rw [this]; ring
  have hww : w ⬝ᵥ minkowskiMatrix d *ᵥ w = -(V z ^ 2 + U z ^ 2) := by
    have hs : (minkowskiMatrix d).IsSymm := by simp [minkowskiMatrix, IsSymm]
    simp only [w, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [form_symm hs V U, ← quu, ← qvv, ← quv]; ring
  have nn := minkowski_form_nonneg_of_zero hw0
  have hU0 : U z = 0 := by nlinarith [sq_nonneg (V z), sq_nonneg (U z)]
  have hUU : 0 ≤ U ⬝ᵥ minkowskiMatrix d *ᵥ U :=
    minkowski_form_nonneg_of_zero fun h => by
      have : (⟨0, h⟩ : Fin d) = z := rfl
      rw [this]; exact hU0
  linarith

/-- **THEOREM** (uniqueness, exact). In `d ≥ 3`, two Lorentzian forms that give every 2-plane
the first calls spacelike the same squared area are equal. -/
theorem lorentz_unique_exact (hd : 3 ≤ d) {g h : Matrix (Fin d) (Fin d) ℝ} (hg : IsLorentzian g)
    (hh : IsLorentzian h) (H : ∀ u v, 0 < gram g u v → gram h u v = gram g u v) : h = g := by
  rcases spacelike_counts_fix_metric hd hg (lorentz_symm hh) H with h' | h'
  · exact h'
  · exact absurd (h' ▸ hh) (neg_not_lorentzian hd hg)

/-- **The areas of `g` count the links `count`.** A 2-plane is spacelike for `g` exactly when
links cross it, and then its squared area is the squared count (area in units of the area per
link). -/
def AreasCountLinks (count : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  (∀ u v, 0 < gram g u v ↔ 0 < count u v) ∧ ∀ u v, 0 < count u v → gram g u v = count u v ^ 2

/-- **THEOREM** (inhabited). Every form's own areas count `√(max(gram, 0))`. -/
theorem areasCountLinks_self (g : Matrix (Fin d) (Fin d) ℝ) :
    AreasCountLinks (fun u v => Real.sqrt (max (gram g u v) 0)) g := by
  refine ⟨fun u v => ?_, fun u v hc => ?_⟩
  · rw [Real.sqrt_pos]; constructor
    · intro h; exact lt_max_of_lt_left h
    · intro h; rcases lt_max_iff.1 h with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
  · have : 0 < gram g u v := by
      rw [Real.sqrt_pos] at hc
      rcases lt_max_iff.1 hc with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    rw [Real.sq_sqrt (le_max_right _ _), max_eq_left this.le]

/-- **THEOREM** (the link counts fix the Lorentzian form exactly). -/
theorem areasCountLinks_unique (hd : 3 ≤ d) {count : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {g h : Matrix (Fin d) (Fin d) ℝ} (hg : IsLorentzian g) (hh : IsLorentzian h)
    (Cg : AreasCountLinks count g) (Ch : AreasCountLinks count h) : h = g :=
  lorentz_unique_exact hd hg hh fun u v hs => by
    have hc := (Cg.1 u v).1 hs
    rw [Cg.2 u v hc, Ch.2 u v hc]

end Point

/-! ## §2 A field of link counts -/

section Field

variable {d : ℕ}

/-- The components of a metric at a point. -/
def gAt (m : Geometry.Metric d) (x : Geometry.Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (m.g i j).val x

/-- **NAMED HYPOTHESIS** (`LinkMetricField`): at every point the metric is Lorentzian and its areas
count the exchange links through the 2-planes there. -/
def LinkMetricField (count : Geometry.Vec d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (m : Geometry.Metric d) : Prop :=
  ∀ x, IsLorentzian (gAt m x) ∧ AreasCountLinks (count x) (gAt m x)

/-- **THEOREM** (the link metric is unique). Two smooth metrics whose areas count the same links at
every point have the same components. -/
theorem linkMetricField_unique (hd : 3 ≤ d) {count} {m m' : Geometry.Metric d}
    (hm : LinkMetricField count m) (hm' : LinkMetricField count m') : m'.g = m.g := by
  ext i j x
  have := areasCountLinks_unique hd (hm x).1 (hm' x).1 (hm x).2 (hm' x).2
  exact congrFun (congrFun this i) j

/-- **THEOREM**. Equal components give equal inverses. -/
theorem inv_unique {m m' : Geometry.Metric d} (h : m'.g = m.g) : m'.inv = m.inv := by
  have h1 : m.g * m'.inv = 1 := h ▸ m'.inverse
  have h2 : m.inv * m.g = 1 := mul_eq_one_comm.1 m.inverse
  calc m'.inv = (m.inv * m.g) * m'.inv := by rw [h2, Matrix.one_mul]
    _ = m.inv := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **THEOREM** (Raychaudhuri's input is a property of the link counts). Two smooth metrics whose
areas count the same links at every point have the same Ricci tensor. -/
theorem ricci_unique (hd : 3 ≤ d) {count} {m m' : Geometry.Metric d}
    (hm : LinkMetricField count m) (hm' : LinkMetricField count m') :
    Geometry.ricci m' = Geometry.ricci m := by
  have hg := linkMetricField_unique hd hm hm'
  have hi := inv_unique hg
  have hfk : ∀ a b c, Geometry.firstKind m' a b c = Geometry.firstKind m a b c := fun a b c => by
    simp only [Geometry.firstKind, hg]
  have hga : ∀ a b c, Geometry.gamma m' a b c = Geometry.gamma m a b c := fun a b c => by
    simp only [Geometry.gamma, hi, hfk]
  ext b t
  simp only [Geometry.ricci, Geometry.riemann, hga]

/-- The flat metric `η` on the chart. -/
noncomputable def flat (d : ℕ) : Geometry.Metric d :=
  Geometry.Metric.ofComponents (fun _ => minkowskiMatrix d) (fun _ _ => contDiff_const)
    (fun _ => by simp [minkowskiMatrix, IsSymm])
    (fun _ => by
      simp only [minkowskiMatrix, det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => minkowski_ne i)

/-- **THEOREM** (`LinkMetricField` is inhabited). The flat metric's areas count the links
`√(max(gram η, 0))` at every point. -/
theorem linkMetricField_flat (d : ℕ) :
    LinkMetricField (fun _ => fun u v => Real.sqrt (max (gram (minkowskiMatrix d) u v) 0))
      (flat d) := by
  intro x
  have : gAt (flat d) x = minkowskiMatrix d := rfl
  rw [this]
  exact ⟨⟨1, by simp, by simp⟩, areasCountLinks_self _⟩

end Field

/-! ## §3 Whole links -/

section Whole

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-- **NAMED HYPOTHESIS** (`WholeLinks`). On every null generator: the pencil's cross-section at
the start holds `⌊N₀⌋` links and at the end `⌊N₁⌋` (real link counts `N₀, N₁ ≥ 0`), and the area
change is `a ×` the change of the real count. The last clause is Raychaudhuri for the link metric
when `a N` is that metric's cross-section area; the real counts are data here, not integrals. -/
structure WholeLinks {L : LostRegistrars H ι} (B : BoundaryPencils L) (a : ℝ) where
  N₀ : (Fin d → ℝ) → ℝ
  N₁ : (Fin d → ℝ) → ℝ
  N₀_nonneg : ∀ k, 0 ≤ N₀ k
  N₁_nonneg : ∀ k, 0 ≤ N₁ k
  start_whole : ∀ k, IsNull k → B.start k = ⌊N₀ k⌋₊
  stop_whole : ∀ k, IsNull k → B.linksStop k = ⌊N₁ k⌋₊
  area_change : ∀ k, IsNull k → H.deltaA k = a * (N₁ k - N₀ k)

/-- **THEOREM** (`LinkMetric` from whole links). -/
theorem linkMetric_of_wholeLinks {L : LostRegistrars H ι} (B : BoundaryPencils L) {a : ℝ}
    (ha : 0 < a) (W : WholeLinks B a) : LinkMetric B a := by
  intro k hk
  have hgain : (B.linkGain k : ℝ) = (B.linksStop k : ℝ) - B.start k := by
    rw [B.linkGain_eq, B.linksStop_eq]; push_cast; ring
  rw [hgain, W.area_change k hk, W.start_whole k hk, W.stop_whole k hk]
  have f0 := Nat.floor_le (W.N₀_nonneg k)
  have f0' := Nat.lt_floor_add_one (W.N₀ k)
  have f1 := Nat.floor_le (W.N₁_nonneg k)
  have f1' := Nat.lt_floor_add_one (W.N₁ k)
  have e : a * (W.N₁ k - W.N₀ k) - a * ((⌊W.N₁ k⌋₊ : ℝ) - ⌊W.N₀ k⌋₊) =
      a * ((W.N₁ k - ⌊W.N₁ k⌋₊) - (W.N₀ k - ⌊W.N₀ k⌋₊)) := by ring
  rw [e, abs_mul, abs_of_pos ha]
  have : |(W.N₁ k - ⌊W.N₁ k⌋₊) - (W.N₀ k - ⌊W.N₀ k⌋₊)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  nlinarith

/-- **THEOREM** (Einstein's equation from whole links). As `einstein_of_boundary_record`, with
(iii) replaced by `WholeLinks`. -/
theorem einstein_of_whole_links {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (B : ∀ x, BoundaryPencils (L x)) {a : ℝ}
    (ha : 0 < a) (hR : ∀ x, (L x).Reversible) (hX : ∀ x, CrossedAreLost (B x))
    (W : ∀ x, WholeLinks (B x) a) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ (1 / a * Real.log 2) • F.T x :=
  einstein_of_boundary_record hd F L B ha hR hX fun x => linkMetric_of_wholeLinks (B x) ha (W x)

end Whole

end Unification.RegistrationCore.LinkMetricField

#print axioms Unification.RegistrationCore.LinkMetricField.minkowski_form_nonneg_of_zero
#print axioms Unification.RegistrationCore.LinkMetricField.lorentz_symm
#print axioms Unification.RegistrationCore.LinkMetricField.neg_not_lorentzian
#print axioms Unification.RegistrationCore.LinkMetricField.lorentz_unique_exact
#print axioms Unification.RegistrationCore.LinkMetricField.areasCountLinks_self
#print axioms Unification.RegistrationCore.LinkMetricField.areasCountLinks_unique
#print axioms Unification.RegistrationCore.LinkMetricField.linkMetricField_unique
#print axioms Unification.RegistrationCore.LinkMetricField.inv_unique
#print axioms Unification.RegistrationCore.LinkMetricField.ricci_unique
#print axioms Unification.RegistrationCore.LinkMetricField.linkMetricField_flat
#print axioms Unification.RegistrationCore.LinkMetricField.linkMetric_of_wholeLinks
#print axioms Unification.RegistrationCore.LinkMetricField.einstein_of_whole_links
