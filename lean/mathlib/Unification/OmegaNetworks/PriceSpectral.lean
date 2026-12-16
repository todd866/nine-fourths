-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSectors
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation

/-! # Limits of spectral wire metrics -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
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

theorem segment_convex (h : WireModels K Y) : SegmentConvex Y := by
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
  have H := Tensor.segment_convex f hf (cancel hx.1) (cancel hx.2) (cancel ha.1) (cancel ha.2)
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
end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Rescaled limits of spectral wire metrics

Take the ultralimit on sequences of bounded rescaled displacement.
Distance zero need not be quotiented out for wire tests or segments.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.WireModels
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
    have e := h.segment_convex t _ _ _ _ _ _ (hm n) (Divides.same t o)
    linarith only [mul_le_mul_of_nonneg_left e (pos n),
      mul_le_mul_of_nonneg_left (hA n) (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left (hB n) t.2.1]
  let z : Z := ⟨m, _, hm'⟩
  have aux (a b : Z) (u : ℝ) (hh : ∀ n, dist (a.val n) (b.val n) = u * dist (x.val n) (y.val n)) :
      dist a b = u * dist x y := by
    refine tendsto_nhds_unique (hd a b) ((tendsto_const_nhds.mul (hd x y)).congr' ?_)
    exact Eventually.of_forall fun n => by unfold q; rw [hh, mul_left_comm]
  exact ⟨z, aux x z _ (fun n => (hm n).1), aux z y _ (fun n => (hm n).2)⟩

end Unification.OmegaNetworks.Compression.Routing.WireModels
end

/-!
# Interpolation and the midpoint criterion

Subdivision and uniqueness give constant speed. Doubling a segment
parameter halves the maximal defect in squared-distance comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

variable {Y : Type*} [PseudoMetricSpace Y] (h : SegmentConvex Y) (s : Segments Y)

def Segments.pt (t : Fraction) (x y : Y) : Y := (s t x y).choose

theorem Segments.divides (t : Fraction) (x y : Y) : Divides t x y (s.pt t x y) :=
  (s t x y).choose_spec

theorem Divides.rev {x y m : Y} {t : Fraction} (hm : Divides t x y m) :
    Divides t.rev y x m := by
  simp only [Divides, Fraction.rev, sub_sub_cancel, dist_comm y m, dist_comm y x, dist_comm m x]
  exact ⟨hm.2, hm.1⟩

include h s in
theorem nested {x y a b : Y} {t u v : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) (he : t.val = v.val * u.val) : Divides v x b a := by
  obtain ⟨m, hm⟩ := s v x b
  have hm' : Divides t x y m := by
    apply Divides.of_le
    · rw [hm.1, hb.1, he, mul_assoc]
    · have hd := dist_triangle m b y
      rw [hm.2, hb.1, hb.2] at hd
      rw [he]
      linarith only [hd]
  exact hm.replace (h.unique hm' ha)

include h s in
theorem speed {x y a b : Y} {t u : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) : dist a b = |t.val - u.val| * dist x y := by
  wlog hle : t.val ≤ u.val generalizing a b t u
  · rw [dist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  rcases u.2.1.eq_or_lt with hz | hp
  · have he : t = u := Subtype.ext (le_antisymm hle (hz ▸ t.2.1))
    subst t
    rw [h.unique ha hb, sub_self, neg_zero, zero_mul]
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  rw [(nested h s ha hb he).2, hb.1, he]
  ring

include h in
theorem Segments.radial (x y z : Y) {t u : Fraction} (hle : t.val ≤ u.val) :
    u.val * dist (s.pt t x y) (s.pt t x z) ≤ t.val * dist (s.pt u x y) (s.pt u x z) := by
  rcases u.2.1.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact mul_nonneg t.2.1 dist_nonneg
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  have hv (w : Y) := nested h s (s.divides t x w) (s.divides u x w) he
  have hh := h v _ _ _ _ _ _ (hv y) (hv z)
  rw [dist_self, mul_zero, zero_add] at hh
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

def half : Fraction := ⟨1 / 2, by norm_num, by norm_num⟩

def MidpointBound (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y m : Y, Divides half x y m → Along half x y m

private def excess (x y z m : Y) (t : Fraction) :=
  dist m z ^ 2 - (1 - t.val) * dist x z ^ 2 - t.val * dist y z ^ 2 +
    t.val * (1 - t.val) * dist x y ^ 2

private theorem excess_rev (x y z m : Y) (t : Fraction) :
    excess y x z m t.rev = excess x y z m t := by
  unfold excess Fraction.rev
  rw [dist_comm y x]
  ring

include h s in
private theorem double_excess (hm : MidpointBound Y) (x y z m : Y) (t : Fraction)
    (ht : Divides t x y m) (hle : t.val ≤ 1 / 2) :
    ∃ b u, Divides u x y b ∧ 2 * excess x y z m t ≤ excess x y z b u := by
  let u : Fraction := ⟨2 * t.val, mul_nonneg (by norm_num) t.2.1, by linarith⟩
  obtain ⟨b, hb⟩ := s u x y
  have he : t.val = half.val * u.val := by dsimp [u, half]; ring
  have hh := hm x b m (nested h s ht hb he) z
  rw [hb.1] at hh
  refine ⟨b, u, hb, ?_⟩
  dsimp only [excess, half, u] at hh ⊢
  linarith only [hh]

include h s in
theorem MidpointBound.all (hm : MidpointBound Y) {x y m : Y} {t : Fraction}
    (ht : Divides t x y m) : Along t x y m := by
  intro z
  let E := {a : ℝ | ∃ b u, Divides u x y b ∧ a = excess x y z b u}
  have ht' : excess x y z m t ∈ E := ⟨m, t, ht, rfl⟩
  have hbd : BddAbove E := by
    refine ⟨(dist x y + dist x z) ^ 2 + dist x y ^ 2, ?_⟩
    rintro _ ⟨b, u, hb, rfl⟩
    have hu := u.2.1
    have hu' := sub_nonneg.mpr u.2.2
    have hd : dist b z ≤ dist x y + dist x z := by
      have := dist_triangle b x z
      rw [dist_comm b x, hb.1] at this
      linarith [mul_nonneg hu' (dist_nonneg (x := x) (y := y))]
    have he : u.val * (1 - u.val) ≤ 1 := by nlinarith
    unfold excess
    linarith only [pow_le_pow_left₀ dist_nonneg hd 2, mul_nonneg hu' (sq_nonneg (dist x z)),
      mul_nonneg hu (sq_nonneg (dist y z)), mul_le_mul_of_nonneg_right he (sq_nonneg (dist x y))]
  have hsup : sSup E ≤ sSup E / 2 := by
    apply csSup_le ⟨_, ht'⟩
    rintro _ ⟨b, u, hb, rfl⟩
    by_cases hu : u.val ≤ 1 / 2
    · obtain ⟨c, v, hc, he⟩ := double_excess h s hm x y z b u hb hu
      exact (le_div_iff₀ (by norm_num)).mpr (by linarith [le_csSup hbd ⟨c, v, hc, rfl⟩])
    · have hu' : u.rev.val ≤ 1 / 2 := by change 1 - u.val ≤ _; linarith
      obtain ⟨c, v, hc, he⟩ := double_excess h s hm y x z b u.rev hb.rev hu'
      rw [excess_rev, ← excess_rev y x z c] at he
      linarith [le_csSup hbd ⟨c, v.rev, hc.rev, rfl⟩]
  have he := le_csSup hbd ht'
  unfold excess at he
  linarith only [hsup, he]

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Distances on affine sectors

Sliding both endpoints along parallel segments does not change their
distance. This gives a seminorm on the whole coordinate plane, also
when the sector collapses to a line.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

variable {Y : Type*} [PseudoMetricSpace Y] {F : Coord → Y}

private theorem slide_le (hf : AffineSector F) (hb : SegmentConvex Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) ≤ dist (F x) (F y) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := dist (F a) (F x) + dist (F b) (F y) + 1
  have hM : 0 < M := by unfold M; positivity
  let t : Fraction := ⟨min 1 (ε / M), (lt_min zero_lt_one (div_pos hε hM)).le, min_le_left _ _⟩
  have ht : 0 < t.val := lt_min zero_lt_one (div_pos hε hM)
  have heps : t.val * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  let A := mix t a x
  let B := mix t b y
  have hA : 0 ≤ A := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) ha) (smul_nonneg ht.le hx)
  have hB : 0 ≤ B := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hb') (smul_nonneg ht.le hy)
  have hh : mix t A B = mix t a y := by
    have eqb : b = a - x + y := by rw [show a - x + y = a - (x - y) by abel, ← he]; abel
    unfold A B mix
    rw [eqb]
    module
  have h₁ := hf t a x ha hx
  have h₂ := hf t b y hb' hy
  have hd : dist (F A) (F B) ≤ dist (F x) (F y) := by
    apply le_of_mul_le_mul_left _ ht
    rw [← (hf t A B hA hB).1, hh]
    simpa only [dist_self, mul_zero, zero_add] using hb t _ _ _ _ _ _ h₁ (hf t a y ha hy)
  have ht' := dist_triangle4 (F a) (F A) (F B) (F b)
  rw [dist_comm (F B), h₁.1, h₂.1] at ht'
  unfold M at heps
  linarith

/-- A common translation into the quadrant induces the same distance. -/
private theorem same_length (hf : AffineSector F) (hb : SegmentConvex Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) = dist (F x) (F y) :=
  le_antisymm (slide_le hf hb ha hb' hx hy he) (slide_le hf hb hx hy ha hb' he.symm)

private theorem translate (s : Finset Coord) : ∃ z, ∀ x ∈ s, 0 ≤ x + z := by
  obtain ⟨y, hy⟩ := s.finite_toSet.bddBelow
  exact ⟨-y, fun x hx => by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hy hx)⟩

theorem AffineSector.seminorm (hf : AffineSector F) (hb : SegmentConvex Y) :
    ∃ p : Seminorm ℝ Coord, ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y) := by
  have hdec (x : Coord) : ∃ a b : Coord, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b := by
    obtain ⟨z, hz⟩ := translate {0, x}
    exact ⟨x + z, z, hz _ (by simp), by simpa using hz 0 (by simp), by abel⟩
  choose a b ha hb' heq using hdec
  let p := fun x => dist (F (a x)) (F (b x))
  have hp (x y : Coord) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x - y) = dist (F x) (F y) :=
    same_length hf hb (ha _) (hb' _) hx hy (heq _).symm
  have hneg (x : Coord) : p (-x) = p x := by
    rw [heq x, neg_sub, hp _ _ (hb' _) (ha _), hp _ _ (ha _) (hb' _), dist_comm]
  have hadd (x y : Coord) : p (x + y) ≤ p x + p y := by
    obtain ⟨z, hz⟩ := translate {0, x, x + y}
    have hz' : 0 ≤ z := by simpa using hz 0 (by simp)
    have hx := hz x (by simp)
    have hy := hz (x + y) (by simp)
    have h := dist_triangle (F (x + y + z)) (F (x + z)) (F z)
    rw [← hp _ _ hy hz', ← hp _ _ hy hx, ← hp _ _ hx hz'] at h
    rwa [add_sub_cancel_right, show x + y + z - (x + z) = y by abel, add_sub_cancel_right, add_comm (p y)] at h
  have hsmul (t : Fraction) (x : Coord) : p (t.val • x) = t.val * p x := by
    have h := (hf t (b x) (a x) (hb' x) (ha x)).1
    have hy : 0 ≤ mix t (b x) (a x) :=
      add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) (hb' x)) (smul_nonneg t.2.1 (ha x))
    have he : mix t (b x) (a x) - b x = t.val • x := by
      rw [show t.val • x = t.val • (a x - b x) by rw [← heq]]
      unfold mix
      module
    rw [dist_comm (F (b x)), ← hp _ _ hy (hb' x), he, dist_comm (F (b x))] at h
    exact h
  have hpos (r : ℝ) (hr : 0 ≤ r) (x : Coord) : p (r • x) = r * p x := by
    rcases le_total r 1 with hl | hl
    · exact hsmul ⟨r, hr, hl⟩ x
    have h₀ : r ≠ 0 := (zero_lt_one.trans_le hl).ne'
    have h := hsmul ⟨r⁻¹, inv_nonneg.mpr hr, inv_le_one_of_one_le₀ hl⟩ (r • x)
    dsimp only at h
    rw [inv_smul_smul₀ h₀] at h
    rw [h, mul_inv_cancel_left₀ h₀]
  refine ⟨Seminorm.of p hadd ?_, hp⟩
  intro r x
  rw [Real.norm_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, hpos r hr]
  · rw [abs_of_nonpos hr, ← hpos (-r) (neg_nonneg.mpr hr), neg_smul, hneg]

theorem sector_cuts (h : CutBound (dist : Y → Y → ℝ)) (p : Seminorm ℝ Coord)
    (hf : ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y)) :
    CutBound (fun x y => p (x - y)) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hh
  let S : Finset Coord := {x, x', y, y', z, z', w, w'}
  obtain ⟨a, ha⟩ := translate S
  let f := fun v => F (v + a)
  have he (v v' : Coord) (hv : v ∈ S) (hv' : v' ∈ S) :
      dist (f v) (f v') = p (v - v') := by
    rw [← hf _ _ (ha v hv) (ha v' hv'), add_sub_add_right_eq_sub]
  have H := h (f x) (f x') (f y) (f y') (f z) (f z') (f w) (f w') t u α β ht hu hα hβ hh
  simpa (disch := simp [S]) only [he] using H

end Unification.OmegaNetworks.Compression.Routing
end

section
/-!
# Comparison for three rays

The parallelogram law makes the second differences constant along
integer translates of an axis. For opposite rays the triangle
inequality then controls the linear coefficient.
-/

namespace Unification.OmegaNetworks.Compression.Routing

private theorem quadratic (p : Seminorm ℝ Coord) (hc : CutBound (fun x y => p (x - y)))
    (x y : Coord) (n : ℕ) :
    p ((n : ℝ) • x - y) ^ 2 =
      n * p (x - y) ^ 2 + n * ((n : ℝ) - 1) * p x ^ 2 - ((n : ℝ) - 1) * p y ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have h := parallelogram_of_cuts p hc (((n : ℝ) + 1) • x - y) x
    have he : ((n : ℝ) + 1) • x - y + x = ((n : ℝ) + 2) • x - y := by module
    have he' : ((n : ℝ) + 1) • x - y - x = (n : ℝ) • x - y := by module
    push_cast at h₁ ⊢
    rw [he, he', h₀, h₁] at h
    linarith only [h]

variable {Y : Type*} [PseudoMetricSpace Y]

theorem dist_match {x y z t : Y} (h : dist x z = 0) (h' : dist y t = 0) :
    dist x y = dist z t := by
  linarith only [h, h', dist_triangle4 x z t y, dist_triangle4 z x y t, dist_comm x z, dist_comm y t]

theorem ray_polynomial (h : SegmentConvex Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) (n : ℕ) :
    dist (a n) (b 1) ^ 2 = n * c ^ 2 + n * ((n : ℝ) - 1) * A ^ 2 - ((n : ℝ) - 1) * B ^ 2 := by
  obtain ⟨F, hF, hab⟩ := exists_sector h hs ha hb he
  obtain ⟨p, hp⟩ := hF.seminorm h
  have h₁ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      p ((r, 0) - (0, s)) = dist (a r) (b s) :=
    (hp (r, 0) (0, s) ⟨hr, le_rfl⟩ ⟨le_rfl, hs⟩).trans (dist_match (hab r hr).1 (hab s hs).2)
  have h₀ : dist (a 0) (b 0) = 0 := by simpa using he 0 le_rfl
  have hA : p (1, 0) = A := by
    have hx := h₁ 1 0 zero_le_one le_rfl
    rw [← dist_match (dist_self (a 1)) h₀, ha 1 0 zero_le_one le_rfl] at hx
    simpa using hx
  have hB : p (0, 1) = B := by
    have hx := h₁ 0 1 le_rfl zero_le_one
    rw [dist_match h₀ (dist_self (b 1)), hb 0 1 le_rfl zero_le_one] at hx
    change p (0 - (0, 1)) = _ at hx
    rw [zero_sub, map_neg_eq_map] at hx
    simpa using hx
  have H := quadratic p (sector_cuts hc p hp) (1, 0) (0, 1) n
  rw [show (n : ℝ) • ((1, 0) : Coord) = ((n : ℝ), 0) by simp,
    h₁ _ _ (by positivity) zero_le_one, h₁ _ _ zero_le_one zero_le_one, he 1 zero_le_one,
    one_mul, hA, hB] at H
  exact H

/-- Midpoint comparison at the common origin in the infinitesimal geometry. -/
theorem opposite_rays (h : SegmentConvex Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b z : ℝ → Y} {A B X Z : ℝ} (ha : Ray a A) (hb : Ray b A) (hz : Ray z B)
    (ho : ∀ r, 0 ≤ r → dist (a r) (b r) = 2 * r * A)
    (hx : ∀ r, 0 ≤ r → dist (a r) (z r) = r * X)
    (hy : ∀ r, 0 ≤ r → dist (b r) (z r) = r * Z) :
    2 * (A ^ 2 + B ^ 2) ≤ X ^ 2 + Z ^ 2 := by
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B ^ 2 / (2 * (A ^ 2 + B ^ 2) - (X ^ 2 + Z ^ 2)))
  rw [div_lt_iff₀ (sub_pos.mpr bad)] at hn
  have hh := pow_le_pow_left₀ dist_nonneg (dist_triangle (a n) (z 1) (b n)) 2
  rw [ho _ (Nat.cast_nonneg _), dist_comm (z 1)] at hh
  linarith only [hh, hn, ray_polynomial h hs hc ha hz hx n, ray_polynomial h hs hc hb hz hy n,
    sq_nonneg (dist (a n) (z 1) - dist (b n) (z 1))]

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Infinitesimal rays from scaled segment distances

The distance of two equal-time points, divided by elapsed time,
is nondecreasing by convexity of distance. Its limiting slope is
therefore independent of the parametrization used in the limit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Filter
open scoped Topology

private def time (n : ℕ) (r : ℝ) : Fraction :=
  if h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1
  then ⟨r / (n + 1), div_nonneg h.1 (by positivity), (div_le_one (by positivity)).mpr h.2⟩
  else ⟨0, le_rfl, zero_le_one⟩

private theorem time_scale {n : ℕ} {r : ℝ} (h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1) :
    ((n : ℝ) + 1) * (time n r).val = r := by
  rw [time, dite_eq_left h]
  exact mul_div_cancel₀ _ (by positivity)

private theorem eventually_large (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN.le.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_right zero_le_one)

variable {Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def rescale (s : Segments Y) (o : Y) (n : ℕ) (p : Y × ℝ) := s.pt (time n p.2) o p.1

theorem rescale_bound (s : Segments Y) (o : Y) (p : Y × ℝ) :
    ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (rescale s o n p) o ≤ D := by
  refine ⟨|p.2| * dist o p.1, fun n => ?_⟩
  unfold rescale
  rw [dist_comm, (s.divides _ _ _).1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  by_cases h : 0 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1
  · rw [time_scale h]; exact le_abs_self _
  · simp only [time, dite_eq_right h, mul_zero]; exact abs_nonneg _

def Rescaled (s : Segments Y) (o : Y) (g : Y × ℝ → Z) (v : Filter ℕ) : Prop :=
  ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (rescale s o n a) (rescale s o n b))
    v (𝓝 (dist (g a) (g b)))

namespace Rescaled

variable {s : Segments Y} {o : Y} {g : Y × ℝ → Z} {v : Filter ℕ} [v.NeBot]
  (h : Rescaled s o g v) (hv : v ≤ atTop) (hb : SegmentConvex Y)

include h hv hb in
theorem ray (x : Y) : Ray (fun r => g (x, r)) (dist o x) := by
  intro r t hr ht
  refine tendsto_nhds_unique (h (x, r) (x, t)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [hv (eventually_large r), hv (eventually_large t)] with n hn hn'
  simp only [rescale]
  rw [speed hb s (s.divides _ _ _) (s.divides _ _ _), ← mul_assoc,
    show ((n : ℝ) + 1) * |(time n r).val - (time n t).val| =
      |((n : ℝ) + 1) * ((time n r).val - (time n t).val)| by rw [abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)],
    mul_sub, time_scale ⟨hr, hn⟩, time_scale ⟨ht, hn'⟩]

include h hv hb in
private theorem lower (x y : Y) {r : ℝ} (hr : 0 ≤ r) (u : Fraction) (hu : 0 < u.val) :
    u.val * dist (g (x, r)) (g (y, r)) ≤ r * dist (s.pt u o x) (s.pt u o y) := by
  apply le_of_tendsto ((h (x, r) (y, r)).const_mul u.val)
  filter_upwards [hv (eventually_large r), hv (eventually_large (r / u.val))] with n hn hn'
  rw [div_le_iff₀ hu] at hn'
  have he := time_scale ⟨hr, hn⟩
  have hl : (time n r).val ≤ u.val :=
    le_of_mul_le_mul_left (he.le.trans hn') (by positivity)
  have hd := mul_le_mul_of_nonneg_left (Segments.radial hb s o x y hl)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc _ (time n r).val, he, mul_left_comm] at hd
  exact hd

include h hv hb in
private theorem slope (x y : Y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    t * dist (g (x, r)) (g (y, r)) ≤ r * dist (g (x, t)) (g (y, t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact mul_nonneg hr dist_nonneg
  apply ge_of_tendsto ((h (x, t) (y, t)).const_mul r)
  filter_upwards [hv (eventually_large t)] with n hn
  have he := time_scale ⟨ht.le, hn⟩
  have hu : 0 < (time n t).val := by
    apply pos_of_mul_pos_right (he.symm ▸ ht) (by positivity)
  have hd := mul_le_mul_of_nonneg_left (h.lower hv hb x y hr _ hu)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc, he, mul_left_comm] at hd
  exact hd

include h hv hb in
theorem linear (x y : Y) (r : ℝ) (hr : 0 ≤ r) :
    dist (g (x, r)) (g (y, r)) = r * dist (g (x, 1)) (g (y, 1)) := by
  simpa only [one_mul] using le_antisymm (h.slope hv hb x y hr zero_le_one)
    (h.slope hv hb x y zero_le_one hr)

include h hb in
theorem contract (x y : Y) : dist (g (x, 1)) (g (y, 1)) ≤ dist x y := by
  apply le_of_tendsto' (h (x, 1) (y, 1))
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := hb t _ _ _ _ _ _ (s.divides t o x) (s.divides t o y)
  rw [dist_self, mul_zero, zero_add] at hh
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ) + 1 by positivity)

include h hb in
theorem opposite {x y : Y} (heq : dist x o + dist o y = dist x y) :
    dist (g (x, 1)) (g (y, 1)) = dist x y := by
  refine le_antisymm (h.contract hb _ _) (ge_of_tendsto' (h (x, 1) (y, 1)) ?_)
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := dist_triangle4 x (s.pt t o x) (s.pt t o y) y
  rw [dist_comm x (s.pt t o x), (s.divides t o x).2, (s.divides t o y).2,
    dist_comm o x, ← heq] at hh
  have hd : t.val * dist x y ≤ dist (s.pt t o x) (s.pt t o y) := by rw [← heq]; linarith
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (n : ℝ) + 1 by positivity)

end Rescaled
end Unification.OmegaNetworks.Compression.Routing
end

section
/-!
# Spectral squared-distance comparison

Blow up three segments about their common origin. In the limit the
first two rays are opposite, and each pair spans an affine sector.
The shifted crossing theorem forces the parallelogram law on these
sectors. The comparison for opposite rays gives the midpoint
inequality downstairs, which implies the inequality at every fraction.
-/

namespace Unification.OmegaNetworks.Compression.Routing

open Filter

theorem WireModels.midpoints {K Y : Type} [Field K] [PseudoMetricSpace Y]
    (h : WireModels K Y) (s : Segments Y) : MidpointBound Y := by
  intro x y m hm z
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z, _, g, hg, hs, hu⟩ := h.zoom s m (rescale s m) (rescale_bound s m) v
  change Rescaled s m g v at hu
  have hb := h.segment_convex
  have hx := hm.1
  have hy := hm.2
  dsimp only [half] at hx hy ⊢
  have he : dist m y = dist m x := by rw [dist_comm m x]; linarith
  have ho := hu.opposite hb (show dist x m + dist m y = dist x y by linarith)
  have hy' := hu.ray hv hb y
  rw [he] at hy'
  have hc (t : ℝ) (ht : 0 ≤ t) : dist (g (x, t)) (g (y, t)) = 2 * t * dist m x := by
    rw [hu.linear hv hb _ _ t ht, ho, dist_comm m x, hx]
    ring
  have hbnd := opposite_rays hg.segment_convex hs (hg.cuts (Sphere.shifted_crossing K))
    (hu.ray hv hb x) hy' (hu.ray hv hb z) hc (hu.linear hv hb x z) (hu.linear hv hb y z)
  rw [dist_comm m x, hx] at hbnd
  linarith only [hbnd, pow_le_pow_left₀ dist_nonneg (hu.contract hb x z) 2,
    pow_le_pow_left₀ dist_nonneg (hu.contract hb y z) 2]

/-- Comparison holds at any spectral site which divides a wire in the
prescribed ratio. The argument applies over every coefficient field. -/
theorem spectralComparison (K : Type) [Field K] : SpectralComparison K := by
  intro S _ _ _ f hf a m b u hm z
  let := TermModel.termMetric hf 1 zero_le_one
  have hd (x y : Term S) : dist x y = TermModel.length hf x y := one_mul _
  have h : WireModels K (Term S) := by
    intro B _ _ _ x D hD hx
    simp only [hd] at hx ⊢
    exact TermModel.length_ordinary hf B x D hD hx
  have hs : Segments (Term S) := by
    intro t x y
    refine ⟨.seg t x y, ?_⟩
    simp only [Divides, hd]
    exact TermModel.length_seg hf t x y
  have ht : Divides u (Term.mark a) (.mark b) (.mark m) := by
    simp only [Divides, hd, TermModel.length_mark]
    exact hm
  have he := (h.midpoints hs).all h.segment_convex hs ht (.mark z)
  simpa only [hd, TermModel.length_mark] using he

end Unification.OmegaNetworks.Compression.Routing
end
