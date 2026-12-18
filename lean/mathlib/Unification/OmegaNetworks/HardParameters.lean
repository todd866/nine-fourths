-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCrossing
import Unification.OmegaNetworks.HardDecor
import Unification.OmegaNetworks.HardSector

/-!
# A fixed schedule of local interventions

There is one unit of injection at every round. Use all locally
available moves, even when the mean price is low. At high prices the
aggregate saving pays for an entire injection. No global price test
or packing algorithm is required by the schedule.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Stock Finset

section Run

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (L : Finset I) (a : I → ℝ) (Q : (I → ℕ) → Intervention I E) (budget : ℝ)

def Runs : ℕ → (I → ℕ) → ℝ → Prop
  | 0, z, v => v + total a z ≤ budget
  | k + 1, z, v => (Q z).take ≤ z ∧ ∀ j,
      Runs k ((Q z).next z j + Stock.copies L 1) (v + (Q z).cost j)

theorem Runs.plan {P : Intervention I E → Prop} (hp : ∀ z, P (Q z))
    (k : ℕ) (z : I → ℕ) (v : ℝ) (h : Runs L a Q budget k z v) :
    Plan a P budget k (z + Stock.copies L k) v := by
  induction k generalizing z v with
  | zero =>
    rw [show Stock.copies L 0 = 0 by ext i; simp [Stock.copies], add_zero]
    exact Plan.close h
  | succ k ih =>
    obtain ⟨hz, hn⟩ := h
    apply Plan.step (z := z + Stock.copies L (k + 1)) (Q z) (hp z) (fun i => (hz i).trans (Nat.le_add_right _ _))
    intro j
    have he : (Q z).next (z + Stock.copies L (k + 1)) j = ((Q z).next z j + Stock.copies L 1) + Stock.copies L k := by
      funext i
      have hh : (Q z).take i ≤ z i := hz i
      by_cases h : i ∈ L <;> simp [Intervention.next, Stock.copies, h]
      omega
    rw [he]
    exact ih _ _ (hn j)

private theorem runs_of_change {μ : ℝ} (hμ : 0 < μ) (r : ℝ)
    (h : ∀ z, (Q z).take ≤ z ∧ ∀ j,
      potential μ a ((Q z).next z j + Stock.copies L 1) + (Q z).cost j ≤ potential μ a z + r)
    (k : ℕ) (z : I → ℕ) (v : ℝ)
    (hv : v + potential μ a z + r * k + μ * (∑ i, a i ^ 2) / 2 ≤ budget) : Runs L a Q budget k z v := by
  induction k generalizing z v with
  | zero =>
    have he : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
      simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ
    change v + total a z ≤ budget
    simp only [Nat.cast_zero, mul_zero, add_zero] at hv
    linarith
  | succ k ih =>
    obtain ⟨hq, hg⟩ := h z
    refine ⟨hq, fun j => ih _ _ ?_⟩
    rw [Nat.cast_succ] at hv
    linarith only [hv, hg j]

end Run

theorem schedule (N B A m₀ : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ h μ W : ℕ, m₀ ≤ 2 ^ h ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (Q : (I → ℕ) → Intervention I E),
        Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ z : I → ℕ, let p := fun i => price μ (a i) (z i)
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            (C * L.card < ∑ i ∈ L, p i → ρ * L.card ≤ Fintype.card J) ∧
            Intervention.Overlap q N ∧ (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧
            Q z = Intervention.parallel q) →
        Runs L a Q ((C + 2) * L.card * W) W 0 0 := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (max (m₀ : ℝ) (A / (ρ * δ))) (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := 2 ^ h
  have hm : m₀ ≤ 2 ^ h := by exact_mod_cast ((le_max_left _ _).trans_lt hh).le
  have hpay : (A : ℝ) ≤ (m : ℝ) * (ρ * δ) := by
    simpa [m] using ((div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hh)).le
  let R := N * (B * m)
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max ((R : ℝ) / δ) ((A : ℝ) * ((R : ℝ) + 1) ^ 2))
  have hsize := ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hμ)).le
  have herr := ((le_max_right _ _).trans_lt hμ).le
  have hμpos : (0 : ℝ) < μ := (show (0 : ℝ) ≤ _ by positivity).trans_lt hμ
  let W := μ * (A ^ 3 + 4)
  have hW : 4 ≤ W := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.cast_pos.mp hμpos))
  refine ⟨h, μ, W, hm, Nat.cast_pos.mp hμpos, hW, ?_⟩
  intro I E _ _ _ L a Q hi ha hact
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hl : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have error : (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) ≤ L.card := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left herr hl, mul_nonneg hl hμpos.le,
      mul_le_mul_of_nonneg_right hi' (sq_nonneg ((R : ℝ) + 1))]
  apply runs_of_change L a Q _ hμpos ((C + 1) * L.card)
  · intro z
    let p i := price (μ : ℝ) (a i) (z i)
    obtain ⟨J, _, _, q, hd, ho, he, hq⟩ := hact z
    rw [hq]
    obtain ⟨hz, ht⟩ := Intervention.parallel_change q (Stock.copies L 1) (M := 1)
      (by intro i; unfold Stock.copies; split <;> omega) hμpos ho he hsize
    have cost : ∑ i ∈ L, p i ≤ C * L.card + Fintype.card J * ((m : ℝ) * δ) := by
      by_cases hp : C * L.card < ∑ i ∈ L, p i
      · have hmax : ∑ i ∈ L, p i ≤ L.card * (A : ℝ) := by
          simpa using sum_le_sum (s := L) (fun i _ => (show p i ≤ (A : ℝ) from price_le.trans (ha i).2))
        linarith only [hmax, mul_nonneg hC hl, mul_le_mul_of_nonneg_left hpay hl,
          mul_le_mul_of_nonneg_right (hd hp) (by positivity : 0 ≤ (m : ℝ) * δ)]
      · exact (le_of_not_gt hp).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨hz, fun j => ?_⟩
    have hg := ht j
    rw [total_copies, Nat.cast_one, one_mul] at hg
    change _ + _ + Fintype.card J * ((m : ℝ) * δ) ≤ _ + ∑ i ∈ L, p i +
      (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) at hg
    linarith only [hg, error, cost]
  · have hsum : ∑ i, a i ^ 2 ≤ L.card * (A : ℝ) ^ 3 := calc
      _ ≤ ∑ _ : I, (A : ℝ) ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg (A : ℝ))]
    rw [potential_zero (fun i => (ha i).1)]
    unfold W
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsum hμpos.le, mul_nonneg hl hμpos.le,
      show 0 ≤ (L.card : ℝ) * (μ : ℝ) * (A : ℝ) ^ 3 by positivity]

end Unification.OmegaNetworks.Routing
end

/-!
# Reserving extra supplies to round each frequency

Add one repetition per alphabet symbol on the supply side. A large
enough fixed number of repetitions absorbs this slack.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Proposal

open Spectral Stock Finset

variable {K S I E J : Type} [Field K] [Fintype S] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

/-- Stock consumption is unchanged. Outcomes and supplies have rounding room. -/
def flex : Intervention I E :=
  { q.trade g u (m + Fintype.card q.move.letter) with take := (q.trade g u m).take }

theorem flex_support {i : I} (h : (q.flex g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | h
  · exact q.trade_support g u m (.inl h)
  · exact q.trade_support g u _ (.inr h)

variable [Fintype I] [Fintype E]

theorem flex_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B)
    (hm : Fintype.card q.move.letter ≤ m)
    (hm' : (Fintype.card q.move.letter : ℝ) * q.move.block *
      (∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j) ≤ m * (δ / 2)) :
    (q.flex g u m).Efficient p (δ / 2) (2 * B) m := by
  let k := Fintype.card q.move.letter
  have he (n) := q.trade_efficient g u n hg hd hu hc hδ hw hb ho
  constructor
  · intro i
    obtain ⟨hi, hk⟩ := (he m).1 i
    exact ⟨hi.trans (by rw [mul_assoc]; omega), fun e => (half_le_self hδ).trans (hk e)⟩
  intro j
  obtain ⟨hi, hs⟩ := (he (m + k)).2 j
  refine ⟨fun i => (hi i).trans ?_, ?_⟩
  · calc
      _ ≤ B * (m + m) := Nat.mul_le_mul_left B (Nat.add_le_add_left hm _)
      _ = _ := by ring
  let v := ∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j
  have cost (n : ℕ) : total p (q.trade g u n).take = (q.move.block * n : ℕ) * v := by
    unfold v
    rw [← total_copies, ← total_collect, total_split]
    simp only [q.take_core g n hd, sum_const_zero, Nat.cast_zero, add_zero]
    rfl
  change total p ((q.trade g u (m + k)).put j) + (q.trade g u (m + k)).cost j + _ ≤
    total p (q.trade g u m).take
  rw [cost] at hs ⊢
  change (k : ℝ) * q.move.block * v ≤ m * (δ / 2) at hm'
  push_cast at hs ⊢
  linarith only [hs, hm', mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ]

end Unification.OmegaNetworks.Routing.Proposal
end

/-!
# Interpolation and the midpoint criterion

Subdivision and uniqueness give constant speed. Doubling a segment
parameter halves the maximal defect in squared-distance comparison.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

variable {Y : Type*} [PseudoMetricSpace Y] (h : Busemann Y) (s : Segments Y)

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

end Unification.OmegaNetworks.Routing
end

/-!
# Distances on affine sectors

Sliding both endpoints along parallel segments does not change their
distance. This gives a seminorm on the whole coordinate plane, also
when the sector collapses to a line.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

variable {Y : Type*} [PseudoMetricSpace Y] {F : Coord → Y}

private theorem slide_le (hf : AffineSector F) (hb : Busemann Y)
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
private theorem same_length (hf : AffineSector F) (hb : Busemann Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) = dist (F x) (F y) :=
  le_antisymm (slide_le hf hb ha hb' hx hy he) (slide_le hf hb hx hy ha hb' he.symm)

private theorem translate (s : Finset Coord) : ∃ z, ∀ x ∈ s, 0 ≤ x + z := by
  obtain ⟨y, hy⟩ := s.finite_toSet.bddBelow
  exact ⟨-y, fun x hx => by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hy hx)⟩

theorem AffineSector.seminorm (hf : AffineSector F) (hb : Busemann Y) :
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

end Unification.OmegaNetworks.Routing
end

section
/-!
# Comparison for three rays

The parallelogram law makes the second differences constant along
integer translates of an axis. For opposite rays the triangle
inequality then controls the linear coefficient.
-/

namespace Unification.OmegaNetworks.Routing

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

theorem ray_polynomial (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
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
theorem opposite_rays (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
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

end Unification.OmegaNetworks.Routing
end

/-!
# Infinitesimal rays from scaled segment distances

The distance of two equal-time points, divided by elapsed time,
is nondecreasing by convexity along geodesics. Its limiting slope is
therefore independent of the parametrization used in the limit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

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
  (h : Rescaled s o g v) (hv : v ≤ atTop) (hb : Busemann Y)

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
end Unification.OmegaNetworks.Routing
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

namespace Unification.OmegaNetworks.Routing

open Filter

theorem WireModels.midpoints {K Y : Type} [Field K] [PseudoMetricSpace Y]
    (h : WireModels K Y) (s : Segments Y) : MidpointBound Y := by
  intro x y m hm z
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z, _, g, hg, hs, hu⟩ := h.zoom s m (rescale s m) (rescale_bound s m) v
  change Rescaled s m g v at hu
  have hb := h.busemann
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
  have hbnd := opposite_rays hg.busemann hs (hg.cuts (Sphere.shifted_crossing K))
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
  have he := (h.midpoints hs).all h.busemann hs ht (.mark z)
  simpa only [hd, TermModel.length_mark] using he

end Unification.OmegaNetworks.Routing
end

/-! Fusion candidates at the actual collision blocks of an affine arrangement. -/

noncomputable section

namespace Unification.OmegaNetworks.Routing.Motion

open Polynomial Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] (a : A → Fin 2 → F) (d : Option F)

def centers : Finset F := univ.image fun i => projection (a i) d

abbrev Index := Fin (centers a d).card

def label : Index a d ≃ ↥(centers a d) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def point (j : Index a d) : F := (label a d j).1

def group (i : A) := (label a d).symm
  ⟨projection (a i) d, mem_image_of_mem (fun j => projection (a j) d) (mem_univ i)⟩

theorem group_spec (i : A) : point a d (group a d i) = projection (a i) d := by
  simp [point, group]

theorem point_inj : Function.Injective (point a d) :=
  Subtype.val_injective.comp (label a d).injective

theorem point_mem (j : Index a d) : point a d j ∈ centers a d := (label a d j).2

theorem at_block (j : Index a d) (i : A) :
    group a d i = j ↔ i ∈ pointsOn a (d, point a d j) := by
  rw [← (point_inj a d).eq_iff, group_spec]
  simp [pointsOn]

theorem block_index (k : Option F × F) (h : k ∈ blocks a) : ∃ j, point a k.1 j = k.2 := by
  obtain ⟨i, hi⟩ := (mem_blocks.mp h).2
  exact ⟨group a k.1 i, (group_spec _ _ _).trans (mem_filter.mp hi).2⟩

theorem sum_blocks {R : Type*} [AddCommMonoid R] (b : Option F × F → R) :
    ∑ k ∈ blocks a, b k = ∑ d ∈ directions a, ∑ j, b (d, point a d j) := by
  rw [← sum_fiberwise_of_maps_to (fun k h => (mem_blocks.mp h).1) b]
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_bij (fun j _ => (d, point a d j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (point_mem a d j)
    exact mem_filter.mpr ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
  · exact fun _ _ _ _ h => point_inj a d (congrArg Prod.snd h)
  · intro k h
    obtain ⟨hk, rfl⟩ := mem_filter.mp h
    obtain ⟨j, hj⟩ := block_index a k hk
    exact ⟨j, mem_univ _, Prod.ext rfl hj⟩

abbrev Choice (M : ℕ) := Pattern (centers a d).card M

variable {M : ℕ}

def budget (t : Choice a d M) := ∑ j, (t j).val

def term (t : Choice a d M) {e : A → ℕ} : States 1 e → F :=
  fusedTerm (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t i).val)

def form (e : A → ℕ) (s : F) (x : States 1 e) : F :=
  wick (fun i j => fieldKernel (position (a i.1) s 1, i.2) (position (a j.1) s 1, j.2)) (inputs x)

def degree (e : A → ℕ) := ((directions a).card - 1) * ((∑ i, e i) / 2)

theorem jets (hd : d ∈ directions a) (e : A → ℕ) (hM : 2 * degree a e < M)
    {i : ℕ} (hi : i ≤ degree a e) :
    (fun b : States 1 e => jetAt (degree a e) d i (correlatorPoly a (X : F[X]) 1 (inputs b))) ∈
      Submodule.span F {v | ∃ t : Choice a d M, budget a d t ≤ 2 * i ∧ term a d t = v} := by
  obtain ⟨c, hc⟩ := fusion_terms (r := 1) (e := e) (point a d) (point_inj a d)
    (group a d) (fun j => collisionOffset (a j) d) (jetVar F M) M (jetVar_pow F M)
  rw [show point a d ∘ group a d = fun j => projection (a j) d from funext (group_spec a d)] at hc
  have h := jets_of_fusion a (inputs (r := 1) (e := e)) d hd ((∑ i, e i) / 2)
    (degree a e) M (fun b => by rw [weight_inputs]) rfl hM
    (fun t : Choice a d M => c • term a d t) (budget a d) hc _ hi
  apply (Submodule.span_le.mpr ?_) h
  rintro _ ⟨t, ht, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

theorem select (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ t : ∀ d, Choice a d M, (∀ d ∈ directions a, term a d (t d) ∉ W) ∧
      ∑ d ∈ directions a, budget a d (t d) ≤ 2 * degree a e := by
  let P (x : States 1 e) := correlatorPoly a (X : F[X]) 1 (inputs x)
  refine select_fusions (directions a) P (degree a e)
    (fun d (t : Choice a d M) => term a d t (e := e)) (fun d t => budget a d t)
    ?_ (fun d hd _ hi => jets a d hd e hM hi) W s ?_
  · intro b
    simpa [P, degree, weight_inputs] using (correlator_form a (inputs b)).1
  · have eqn : (fun b => (P b).eval s) =
        (denominator (directions a) s 1 ^ ((∑ i, e i) / 2)) • form a e s := by
      funext b
      have e := correlator_map (aeval s) a (X : F[X]) 1 (inputs b)
      simp only [aeval_X, map_one, correlator_specialize a s 1 hs, weight_inputs] at e
      simpa [P, form] using e
    rw [eqn, W.smul_mem_iff (pow_ne_zero _ hs)]
    exact he

def menu (e : A → ℕ) (M : ℕ) : Finset (States 1 e → F) :=
  (directions a).biUnion fun d => univ.image (fun t : Choice a d M => term a d t)

theorem menu_size (e : A → ℕ) (M : ℕ) :
    (menu a e M).card ≤ (directions a).card * (M + 1) ^ Fintype.card A := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => card_image_le.trans ?_
  simp only [card_univ, Choice, Pattern, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) card_image_le

/-- Every block has its own cut decomposition of an expensive term, paid
for from a common budget of doubled energy. -/
theorem select_cuts (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ b : Option F × F → ℕ, (∑ k ∈ blocks a, b k) ≤ 2 * degree a e ∧
      ∀ k ∈ blocks a, ∃ T ∈ menu a e M, T ∉ W ∧
        ∃ L R : Level 1 (b k) → States 1 e → F,
          (∀ x, T x = ∑ j, L j x * R j x) ∧
          (∀ j x y, (∀ i ∈ pointsOn a k, x i = y i) → L j x = L j y) ∧
          (∀ j x y, (∀ i ∉ pointsOn a k, x i = y i) → R j x = R j y) := by
  obtain ⟨t, ht, hcost⟩ := select a e hM W s hs he
  let b (k : Option F × F) := if h : k.2 ∈ centers a k.1 then
    (t k.1 ((label a k.1).symm ⟨k.2, h⟩)).val else 0
  have hb (d : Option F) (j : Index a d) : b (d, point a d j) = (t d j).val := by
    simp [b, point]
  refine ⟨b, ?_, ?_⟩
  · simpa [sum_blocks, hb, budget] using hcost
  · rintro ⟨d, v⟩ hk
    have hd := (mem_blocks.mp hk).1
    obtain ⟨j, hj⟩ := block_index a _ hk
    change Index a d at j
    change point a d j = v at hj
    subst v
    refine ⟨term a d (t d), mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_univ _)⟩, ht d hd, ?_⟩
    rw [hb]
    simp_rw [← at_block a d j]
    exact fused_separates (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t d i).val) j

end Unification.OmegaNetworks.Routing.Motion
end

/-!
# Uniform intervention depth and batch size

Price caps, volume limits, overlap and density determine a fixed
number of steps. The same dyadic repetition count works at every
center and for every choice of branches at a given payload width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

private theorem dyadic {Q w : ℕ} (hq : 0 < Q) (hw : Q ≤ w) :
    ∃ h : ℕ, Q * 2 ^ h ≤ w ∧ w < 2 * (Q * 2 ^ h) := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp; omega⟩
  | succ w _ ih =>
    obtain ⟨h, h₁, h₂⟩ := ih
    by_cases hh : w + 1 < 2 * (Q * 2 ^ h)
    · exact ⟨h, by omega, hh⟩
    refine ⟨h + 1, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem plan_of_overlap (N B A : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (P : Intervention I E → Prop),
        L.Nonempty → Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ a i) → C * L.card < ∑ i ∈ L, p i →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            ρ * L.card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
            (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧ P (Intervention.parallel q)) →
        Plan a P ((C + 2) * L.card * w) k (Stock.copies L w) 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max ((N : ℝ) * B / δ) ((A : ℝ) * ((N : ℝ) * B) ^ 2 / (ρ * δ)))
  have hM₁ := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hM)
  have hM₂ := (div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hM)
  have hMpos : 0 < M := Nat.cast_pos.mp ((show (0 : ℝ) ≤ _ by positivity).trans_lt hM)
  let Q := (A ^ 3 + 1) * M
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * Q * (C + 1) / (ρ * δ))
  rw [div_lt_iff₀ (mul_pos hρ hδ)] at hk
  refine ⟨k, Q, fun w hw => ?_⟩
  obtain ⟨h, hlow, hupp⟩ := dyadic hQ hw
  refine ⟨h, (Nat.le_mul_of_pos_left _ hQ).trans hlow, ?_⟩
  intro I E _ _ _ L a P hL hi ha hact
  let m : ℕ := 2 ^ h
  have hm : (0 : ℝ) < (m : ℝ) := by unfold m; positivity
  have hl : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL.card_pos
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hw₁ : (Q : ℝ) * m ≤ w := by exact_mod_cast hlow
  have hw₂ : (w : ℝ) < 2 * ((Q : ℝ) * m) := by exact_mod_cast hupp
  let μ := (M : ℝ) * m
  have hμ : 1 ≤ μ := by
    unfold μ
    exact_mod_cast (show 1 ≤ M * m from Nat.mul_pos hMpos (Nat.cast_pos.mp hm))
  let s := ρ * (L.card : ℝ) * m * δ / 2
  have hcap : μ * ∑ i, a i ^ 2 ≤ 2 * L.card * w := calc
    _ ≤ μ * ∑ _ : I, (A : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hμ)
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
    _ ≤ μ * (A * (L.card : ℝ) * (A : ℝ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
    _ ≤ L.card * ((Q : ℝ) * m) := by
      unfold μ Q
      push_cast
      nlinarith only [show 0 ≤ (L.card : ℝ) * ((M : ℝ) * m) by positivity]
    _ ≤ 2 * L.card * w := by
      linarith only [mul_le_mul_of_nonneg_left hw₁ hl.le, show 0 ≤ (L.card : ℝ) * w by positivity]
  have depth : (C + 1) * L.card * w < k * s := by
    unfold s
    linarith only [mul_lt_mul_of_pos_left hw₂ (by positivity : 0 < (C + 1) * L.card),
      mul_lt_mul_of_pos_right hk (mul_pos hl hm)]
  have size : (N * (B * m) : ℕ) ≤ μ * δ := by
    unfold μ
    push_cast
    linarith only [mul_lt_mul_of_pos_right hM₁ hm]
  have error : (Fintype.card I : ℝ) * ((N * (B * m) : ℕ) : ℝ) ^ 2 / (2 * μ) ≤ s := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * μ)]
    unfold s μ
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg ((N : ℝ) * B * m)),
      mul_lt_mul_of_pos_right hM₂ (by positivity : 0 < (L.card : ℝ) * (m : ℝ) ^ 2)]
  apply plan L w k hμ (fun i => (ha i).1) hC hcap depth
  intro z hz
  let p i := price μ (a i) (z i)
  have hp (i) : 0 ≤ p i ∧ p i ≤ a i :=
    ⟨price_nonneg (zero_lt_one.trans_le hμ) (ha i).1 (Nat.cast_nonneg _), price_le⟩
  obtain ⟨J, _, _, q, hj, ho, he, hq⟩ := hact p hp hz
  obtain ⟨hs, ht⟩ := Intervention.parallel_gain q (zero_lt_one.trans_le hμ) ho he size
  refine ⟨_, hq, hs, fun u => ?_⟩
  have hs' : 2 * s ≤ Fintype.card J * ((m : ℝ) * δ) := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hm hδ).le]
  exact le_trans (by linarith only [hs'] : _ ≤
    potential μ a ((Intervention.parallel q).next z u) + (Intervention.parallel q).cost u +
      Fintype.card J * ((m : ℝ) * δ) - s) (by linarith only [ht u, error])

end Unification.OmegaNetworks.Routing
end

/-! # A routing plan gives an exact tensor comparison -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Plan

open Stock Spectral Finset

variable {I E K S : Type} [Field K] [Fintype S] [Fintype I] [Fintype E]

/-- Unroll the interventions. At a leaf install the remaining stock
directly. Width bounds count both the installed and the residual copies. -/
theorem cover {a : I → ℝ} {P : Intervention I E → Prop} {budget : ℝ}
    {k : ℕ} {x : I → ℕ} {u : ℝ} (plan : Plan a P budget k x u)
    (T : I → Tensor K S) (V : E → Tensor K S) (B : ℕ) (hb : 0 < B)
    (z₀ : I → E → ℕ) (h : ∀ i, (∑ e, z₀ i e : ℕ) ≤ a i ∧ T i ≤ bundle V (z₀ i))
    (hq : ∀ q, P q → q.Covers T V ∧ Fintype.card q.choice ≤ B)
    {D W W' : ℕ} (hD : ∀ e, ∑ i, z₀ i e ≤ D) (hW : ∀ i, x i ≤ W)
    (hw' : ∀ q, P q → ∀ j, (∀ e, q.core j e ≤ W') ∧ ∀ i, q.put j i ≤ W') :
    ∃ (A : Type) (_ : Fintype A) (z : A → E → ℕ),
      Fintype.card A ≤ B ^ k ∧ (∀ j, u + (∑ e, z j e : ℕ) ≤ budget) ∧
      (∀ j e, z j e ≤ k * W' + (W + k * W') * D) ∧ bundle T x ≤ ∑ j, bundle V (z j) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left a b c h⟩
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by simpa only [add_comm] using Tensor.add_le_add_right a b c h⟩
  induction plan generalizing W with
  | @close k x u hu =>
    let z (e : E) := ∑ i, z₀ i e * x i
    refine ⟨Unit, inferInstance, fun _ => z, ?_, fun _ => ?_, fun _ e => ?_, ?_⟩
    · simpa using Nat.one_le_pow k B hb
    · have hz : (∑ e, z e : ℕ) ≤ total a x := by
        simp only [z, Nat.cast_sum, Nat.cast_mul, total]
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← sum_mul, ← Nat.cast_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (h i).1 (Nat.cast_nonneg _)
      linarith
    · calc
        _ ≤ ∑ i, z₀ i e * W := sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hW i))
        _ ≤ W * D := by rw [← sum_mul, mul_comm]; exact Nat.mul_le_mul_left W (hD e)
        _ ≤ _ := by rw [add_mul]; omega
    · rw [Fintype.sum_unique, show bundle V z = _ from bundle_sum V z₀ x]
      exact prod_le_prod (fun i _ => pow_le_pow_left' (h i).2 (x i))
  | @step k x u q hp ht _ ih =>
    have hn (j) (i) : q.next x j i ≤ W + W' :=
      Nat.add_le_add ((Nat.sub_le _ _).trans (hW i)) ((hw' q hp j).2 i)
    choose A fi z hc hz hw hs using fun j => ih j (hn j)
    let _ : ∀ j, Fintype (A j) := fi
    refine ⟨Sigma A, inferInstance, fun j e => z j.1 j.2 e + q.core j.1 e, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma, pow_succ']
      calc
        _ ≤ ∑ _ : q.choice, B ^ k := sum_le_sum (fun j _ => hc j)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (B ^ k) (hq q hp).2
    · rintro ⟨j, t⟩
      rw [sum_add_distrib, Nat.cast_add]
      simpa only [Intervention.cost, add_comm, add_left_comm, add_assoc] using hz j t
    · rintro ⟨j, t⟩ e
      refine (Nat.add_le_add (hw j t e) ((hw' q hp j).1 e)).trans_eq ?_
      ring
    · refine (q.covers_next (hq q hp).1 x ht).trans ?_
      rw [Fintype.sum_sigma]
      apply sum_le_sum
      intro j _
      simp only [bundle_add, ← sum_mul]
      exact mul_le_mul_left (hs j) _

end Unification.OmegaNetworks.Routing.Plan
end

section
/-! The three-stage routing problem on packed permutations. -/

namespace Unification.OmegaNetworks.Coloring

/-- A single controller works for every input permutation preserving
the base of the given product chart. Entries outside the packed set
are unspecified. The cost exponent is uniform over all charts. -/
def Factors (F : Type) [Field F] (cost : ℕ) : Prop :=
  ∀ (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h),
    ∃ f, Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) f cost ∧
      ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (f y).1 (e i) = e (u i)) ∧ (∀ i, (f y).2.1 (e i) = e (v i)) ∧
        (∀ i, (f y).2.2 (e i) = e (w i))

end Unification.OmegaNetworks.Coloring
end

/-!
# A bounded-overlap market from a finite set of group elements
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical Pointwise

variable {G I K S : Type} [Group G] [MulAction G I] (H : Finset G) (hH : 1 ∈ H)
  (r : ℕ) (g : G) (hg : g ∈ H ^ r)

abbrev board (i : I) : Board H r := Board.choose H r hH g hg ⟨I, i⟩

def labels (i : I) : (board H hH r g hg i).Site ≃ ball H r i :=
  Equiv.ofBijective (Board.name ⟨I, i⟩ (board H hH r g hg i))
    ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).1

def market : Market I (H ^ r).card where
  size i := (board H hH r g hg i).1.1
  shape i := (board H hH r g hg i).1.2
  name i := (labels H hH r g hg i).toEmbedding.trans (Function.Embedding.subtype _)
  origin i := ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.1
  overlap x := by
    refine ⟨(H ^ r).image (fun a => a • x), Finset.card_image_le, fun i t ht => ?_⟩
    have hx : x ∈ ball H r i := ht ▸ (labels H hH r g hg i t).property
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, ha, by simp [← he]⟩

variable [Field K] [Fintype S] [DecidableEq S] (A : Finset (Tensor K S))

theorem market_dst (i : I) :
    (market H hH r g hg).name i ((market H hH r g hg).shape i).dst = g⁻¹ • i :=
  ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.1

theorem market_link (i : I) (e : ((market H hH r g hg).shape i).edges) :
    let n := (market H hH r g hg).name i
    link H (n e.val.1) (n e.val.2) ∨ link H (n e.val.2) (n e.val.1) :=
  (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mp e.property

theorem market_edge (i : I) (x y : ball H r i) (he : link H x.val y.val) :
    ((labels H hH r g hg i).symm x, (labels H hH r g hg i).symm y) ∈
      ((market H hH r g hg).shape i).edges := by
  let e := labels H hH r g hg i
  apply (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mpr
  left
  change link H (e (e.symm x)).val (e (e.symm y)).val
  simpa using he

variable [Fintype I]

theorem market_passes (p : (market (I := I) H hH r g hg).Request A → ℝ) (ρ : ℝ) (i : I)
    (hp : let b := market H hH r g hg
      NearPrices ((b.shape i).tensor A) ((b.shape i).demands A) ρ (b.rates A p ∘ b.assign A i)) :
    ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
      Passes A (ball H r i) (link H) i (g⁻¹ • i) (p (.inl i)) ((market H hH r g hg).quote A p) ρ P := by
  let b := market (I := I) H hH r g hg
  let e := (labels H hH r g hg i).symm
  change NearPrices _ _ _ (b.rates A p ∘ b.assign A i) at hp
  rw [b.rates_assign] at hp
  obtain ⟨P, hP, he⟩ := BallShape.near_passes A (b.shape i) e (link H)
    (market_edge H hH r g hg i) (p (.inl i)) (b.quote A p) ρ hp
  change Passes _ _ _ (b.name i (b.shape i).src) (b.name i (b.shape i).dst) _ _ _ _ at he
  rw [b.origin, show b.name i (b.shape i).dst = _ from market_dst H hH r g hg i] at he
  exact ⟨P, hP, he⟩

end Unification.OmegaNetworks.Routing
end

/-!
# Direct transport along an orbit path

The baseline price of a payload is its path length. The path stays
inside its own center's ball, even when the radius is larger.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical Pointwise

variable {I G K B : Type} [Group G] [MulAction G I] [Field K] [Fintype B] [DecidableEq B]

namespace BallShape

variable (K) (b : BallShape B)

def wire (e : b.edges) := Tensor.wire K e.val.1 e.val.2 2

def Direct (D : Tensor K B) (d : ℕ) : Prop :=
  ∃ z : b.edges → ℕ, (∑ e, z e) ≤ d ∧ D ≤ Stock.bundle (b.wire K) z

theorem direct_self (x : B) : b.Direct K (Tensor.wire K x x 2) 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  simp [Stock.bundle, Tensor.wire_self K x (n := 2) (by decide)]

theorem direct_step (x y t : B) (d : ℕ) (h : (y, t) ∈ b.edges)
    (h' : b.Direct K (Tensor.wire K x y 2) d) : b.Direct K (Tensor.wire K x t 2) (d + 1) := by
  obtain ⟨z, hz, hz'⟩ := h'
  let e : b.edges := ⟨(y, t), h⟩
  refine ⟨fun i => Stock.copies {e} 1 i + z i, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have he : (∑ i, Stock.copies {e} 1 i) = 1 := by simp [Stock.copies]
    rw [he]
    omega
  · rw [Stock.bundle_add, Stock.bundle_copies, Finset.prod_singleton, pow_one]
    refine (Tensor.wire_triangle K x y t 2).trans ?_
    rw [mul_comm]
    exact Tensor.mul_le_mul_left _ _ _ hz'

end BallShape

theorem market_path (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (d : ℕ) (hd : d ≤ r) (hgd : g ∈ H ^ d) (i : I) :
    let b := (market H hH r g hg).shape i
    b.Direct K (Tensor.wire K b.src b.dst 2) d := by
  let V := ball H r i
  let e := (labels H hH r g hg i).symm
  let b := (market H hH r g hg).shape i
  let Q (x : I) (n : ℕ) := ∀ hx : x ∈ V, b.Direct K (Tensor.wire K b.src (e ⟨x, hx⟩) 2) n
  have q : Q (g⁻¹ • i) d := by
    refine ball_path hH i (Q := Q) ?_ ?_ hd hgd
    · intro hi
      have he : e ⟨i, hi⟩ = b.src := (labels H hH r g hg i).symm_apply_eq.mpr
        (Subtype.ext ((market H hH r g hg).origin i).symm)
      change b.Direct K (Tensor.wire K b.src (e ⟨i, hi⟩) 2) 0
      rw [he]
      exact b.direct_self K _
    · intro x hx y hy n hxy hx' _
      have he := market_edge H hH r g hg i ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact b.direct_step K _ _ _ n he (hx' hx)
  have he : e ⟨g⁻¹ • i, mem_ball i hg⟩ = b.dst := (labels H hH r g hg i).symm_apply_eq.mpr
    (Subtype.ext (market_dst H hH r g hg i).symm)
  change b.Direct K (Tensor.wire K b.src b.dst 2) d
  rw [← he]
  exact q (mem_ball i hg)

end Unification.OmegaNetworks.Routing
end

/-!
# Uniform cost of supplying a local tensor

On a fixed shape a connected core can broadcast as many labels as
the coordinate expansion requires. There are only finitely many
shapes and tuple commodities, so a uniform cap suffices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical

variable {K S B : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

theorem BallShape.Direct.mono {b : BallShape B} {D : Tensor K B} {d e : ℕ}
    (h : b.Direct K D d) (he : d ≤ e) : b.Direct K D e := by
  obtain ⟨z, h, h'⟩ := h
  exact ⟨z, h.trans he, h'⟩

theorem BallShape.direct_exists (b : BallShape B) (D : Tensor K B) : ∃ n, b.Direct K D n := by
  let _ : Nonempty B := ⟨b.src⟩
  have hc := b.broadcast (∅ : Finset (Tensor K B))
  rw [BallShape.links, Finset.prod_map] at hc
  change (2 : Tensor K B) ≤ ∏ e, b.wire K e at hc
  obtain ⟨n, hn⟩ := Tensor.exists_bound D
  have he := (Tensor.natCast_le (K := K) (S := B) (Nat.lt_two_pow_self (n := n)).le)
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  refine ⟨_, fun _ => n, le_rfl, (hn.trans he).trans ?_⟩
  rw [Stock.bundle, Finset.prod_pow]
  exact Tensor.powers_le hc _

def UniformCap (N : ℕ) (A : Finset (Tensor K S)) (M : ℕ) : Prop :=
  ∀ (b : Shape N) (j : b.2.Goods A), b.2.Direct K (b.2.tensor A j) M

theorem uniform_cap (N : ℕ) (A : Finset (Tensor K S)) (d : ℕ) :
    ∃ M : ℕ, d ≤ M ∧ UniformCap N A M := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let J := Σ b : Shape N, b.2.Goods A
  choose n hn using fun j : J => j.1.2.direct_exists (j.1.2.tensor A j.2)
  refine ⟨d + ∑ j, n j, Nat.le_add_right _ _, fun b j => ?_⟩
  refine (hn ⟨b, j⟩).mono ?_
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ _)).trans
    (Nat.le_add_left _ _)

end Unification.OmegaNetworks.Routing
end

/-!
# Many admissible substitutions when payload prices are high
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral
open scoped BigOperators Classical Pointwise

variable {I G K S : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [Nonempty I]

def Market.Frequent {N : ℕ} (b : Market I N) (A : Finset (Tensor K S)) (ρ d : ℝ) : Prop :=
  ∀ p : b.Request A → ℝ, (∀ i, |p (.inl i)| ≤ d) → 1201 < (𝔼 i, p (.inl i)) →
    ∃ J : Finset I, ρ * Fintype.card I < J.card ∧ ∀ i ∈ J, b.Fails A p ρ i

variable [Group G] [MulAction G I]

theorem market_frequent (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (A : Finset (Tensor K S)) (ρ d : ℝ)
    (h : ∀ (v : I → ℝ) (x : (S → I) → Tensor K S → ℝ) (good : Set I),
      (∀ i, |v i| ≤ d) → badFraction good ≤ ρ →
      (∀ i ∈ good, ∃ P : Tensor K (ball H r i) → ℝ,
        (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
        Passes A (ball H r i) (link H) i (g⁻¹ • i) (v i) x ρ P) →
      (𝔼 i, v i) ≤ 1201) : (market (I := I) H hH r g hg).Frequent A ρ d := by
  let b := market (I := I) H hH r g hg
  intro p hp h₀
  let J := Finset.univ.filter (b.Fails A p ρ)
  let good := {i | ¬ b.Fails A p ρ i}
  refine ⟨J, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  by_contra! hsmall
  apply h₀.not_ge
  apply h _ (b.quote A p) good hp
  · rw [badFraction, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    simp only [J, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hsmall
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsmall
    by_cases h : b.Fails A p ρ i <;> simp [good, h]
  · intro i hi
    exact market_passes H hH r g hg A p ρ i (not_not.mp hi)

end Unification.OmegaNetworks.Routing
end

/-!
# Certified rounds in a bounded-overlap market
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Market

open Spectral
open scoped Classical BigOperators

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def payload : Finset (b.Request A) := Finset.univ.map Function.Embedding.inl

omit [DecidableEq I] [DecidableEq S] in
theorem card_payload : (b.payload A).card = Fintype.card I := by simp [payload]

def cap (d M : ℕ) : b.Request A → ℝ := Sum.elim (fun _ => d) (fun _ => M)

variable {A} {M : ℕ} {ρ : ℝ}

/-- Record the actual local moves, besides the induced order relation and
the volume bound for each newly issued request. -/
def Allowed (a : Atlas N A M ρ) (m : ℕ) (q : Intervention (b.Request A) b.Edge) : Prop :=
  q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
  (∀ u i, q.put u i ≤ N * (a.capacity * m)) ∧
  ∃ (J : Finset I) (moves : (i : J) → (b.code i).Move A),
    (∀ i : J, moves i ∈ a.menu (b.code i)) ∧
    q = Intervention.parallel (fun i : J => b.batch A i (moves i) m)

theorem high_price_round [Nonempty I] [Nonempty S]
    (a : Atlas N A M ρ) (hM : 1 ≤ M) (m d : ℕ) (hd : d ≤ M)
    (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ b.cap A d M i)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention (b.Request A) b.Edge),
      ρ * (b.payload A).card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
      (∀ j, (q j).Efficient p a.margin a.capacity m) ∧ b.Allowed a m (Intervention.parallel q) := by
  have hp' (i) : p i ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨(hp i).1, (hp i).2.trans ?_⟩
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have hp'' (i) : |p (.inl i)| ≤ d := by
    rw [abs_of_nonneg (hp _).1]
    exact (hp _).2
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hp'' h'
  choose moves hmove htrade using fun i : J =>
    b.choose_batch a (by exact_mod_cast hM) p hp' i (hj _ i.property)
  let q := fun i : J => b.batch A i (moves i) m
  have ho : Intervention.Overlap q N := b.batch_overlap J moves m
  have he (i : J) : (q i).Efficient p a.margin a.capacity m := (htrade i m).2
  refine ⟨J, inferInstance, inferInstance, q, ?_, ho, he,
    Intervention.parallel_covers q (fun i => (htrade i m).1), ?_, J, moves, hmove, rfl⟩
  · simpa only [card_payload, Fintype.card_coe] using hJ.le
  · exact fun u i => (Intervention.parallel_bounds q ho he i).2.2 u

end Unification.OmegaNetworks.Routing.Market
end

/-!
# Width at each core slot

Slots of different centers carry separate labels. Within a center the
selector communication is paid on top of the stock for the supplied
link tensors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Stock Finset
open scoped Classical

variable {I E J K S : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Fintype J] [DecidableEq J]
  [Field K] [Fintype S]

omit [Fintype I] in
theorem Proposal.trade_core {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (hg : Function.Injective g) (u : Finset J) (m C : ℕ)
    (ho : ∀ j, ∑ k, q.move.count j k ≤ C) (h : (q.trade g u m).choice) (e : E) :
    (q.trade g u m).core h e ≤ (q.move.bits + C) * m := by
  by_cases hz : (q.trade g u m).core h e = 0
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨j, hj, _⟩ := collect_nonzero hz
  change collect g _ (.inr e) ≤ _
  rw [← hj, collect_inj hg, Proposal.output, add_mul]
  apply Nat.add_le_add
  · unfold Stock.copies
    split <;> simp
  · calc
      _ ≤ ∑ k, C * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]

omit [Fintype I] in
theorem Proposal.trade_edge {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (u : Finset J) (m : ℕ) (h : (q.trade g u m).choice) (e : E)
    (hn : (q.trade g u m).core h e ≠ 0) : ∃ j, g j = .inr e := by
  obtain ⟨j, hj, _⟩ := collect_nonzero hn
  exact ⟨j, hj⟩

variable [DecidableEq S] {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ}

theorem Market.width (b : Market I N) (a : Atlas N A M ρ) (C : ℕ)
    (hc : ∀ s q, q ∈ a.menu s → q.move.bits ≤ C)
    (m : ℕ) (q : Intervention (b.Request A) b.Edge) (hq : b.Allowed a m q)
    (h : q.choice) (e : b.Edge) : q.core h e ≤ (C + a.capacity) * m := by
  obtain ⟨_, _, J, moves, hm, rfl⟩ := hq
  let v (j : J) := (b.batch A j (moves j) m).core (h j) e
  have zero (j : J) (hj : j.val ≠ e.1) : v j = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := (moves j).trade_edge _ _ _ _ _ hn
    rcases i with x | y
    · contradiction
    · exact hj (congrArg Sigma.fst (Sum.inr.inj hi))
  change (∑ j, v j) ≤ _
  by_cases he : e.1 ∈ J
  · let j : J := ⟨e.1, he⟩
    rw [Fintype.sum_eq_single j (fun i hi => zero i fun h => hi (Subtype.ext h))]
    exact ((moves j).trade_core _ (b.assign_injective _ _) _ _ _ (a.small _ _ (hm j)).2 _ e).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hc _ _ (hm j)) _))
  · rw [sum_eq_zero (fun j _ => zero j fun h => he (h ▸ j.property))]
    exact Nat.zero_le _

end Unification.OmegaNetworks.Routing
end

/-! # Polynomial cost of choosing histograms in parallel -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Atlas

open Spectral Finset

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]
  {N : ℕ} {A : Finset (Tensor K S)} {ρ : ℝ}

/-- The atlas has finitely many shapes and finitely many moves at each shape. -/
theorem bound {M : ℝ} (a : Atlas N A M ρ) (f : (b : Shape N) → b.Move A → ℕ) :
    ∃ D, ∀ b q, q ∈ a.menu b → f b q ≤ D := by
  classical
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let g (b : Shape N) := (a.menu b).sup (f b)
  exact ⟨univ.sup g, fun b q h =>
    (le_sup (f := f b) h).trans (le_sup (f := g) (mem_univ b))⟩

/-- Each selected center contributes a histogram on a bounded alphabet. -/
theorem card_choice {M : ℕ} (a : Atlas N A M ρ) :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (b : Market I N) (m : ℕ)
      (q : Intervention (b.Request A) b.Edge),
      b.Allowed a m q → Fintype.card q.choice ≤ (m + 1) ^ (C * Fintype.card I) := by
  classical
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  refine ⟨C, fun I _ _ b m q h => ?_⟩
  obtain ⟨_, _, J, moves, hm, rfl⟩ := h
  change Fintype.card (∀ i : J, ↥(histograms (moves i).move.letter m)) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : J, (m + 1) ^ C := by
      apply prod_le_prod
      intro i _
      rw [Fintype.card_coe]
      exact (card_histograms _ _).trans (Nat.pow_le_pow_right (by omega) (hC _ _ (hm i)))
    _ = (m + 1) ^ (C * J.card) := by rw [prod_const, card_univ, Fintype.card_coe, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left C (card_le_univ J))

end Unification.OmegaNetworks.Routing.Atlas
end

/-!
# A bounded-depth plan independent of the number of centers
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral
open scoped Classical Pointwise

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.plan (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d → Plan (b.cap A d M) (b.Allowed a (2 ^ h))
          (1203 * Fintype.card I * w) k (Stock.copies (b.payload A) w) 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨k, t, ht⟩ := plan_of_overlap N a.capacity C a.positive hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  refine ⟨k, t, fun w hw => ?_⟩
  obtain ⟨h, hh, hplan⟩ := ht w hw
  refine ⟨h, hh, fun I _ _ _ b d hd hf => ?_⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hplan
  · rw [← Finset.card_pos, b.card_payload]
    exact Fintype.card_pos
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · intro i
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hd.trans (le_max_left _ _))⟩
    | inr x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (le_max_left _ _)⟩
  · exact b.high_price_round a hM (2 ^ h) d hd hf

end Unification.OmegaNetworks.Routing
end

/-!
# Terminal supply of outstanding requests

Each request can be assigned a route wholly inside one ball. Thus
each edge is charged by only boundedly many request types.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Market
open Spectral
open scoped Classical

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N d M : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def ready (d : ℕ) : Prop :=
  ∀ i, (b.shape i).Direct K ((b.shape i).tensor A (.inl none)) d

theorem supply_route (i : I) (j : BallShape.Requests (b.Site i) A)
    (h : (b.shape i).Direct K ((b.shape i).tensor A (.inl j)) d) :
    ∃ z : b.Edge → ℕ, (∑ e, z e) ≤ d ∧
      b.tensor A (.inl (b.request A i j)) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → e.1 = i := by
  obtain ⟨z, hz, hz'⟩ := h
  let g : (b.shape i).edges → b.Edge := fun e => ⟨i, e⟩
  refine ⟨Stock.collect g z, ?_, ?_, ?_⟩
  · rw [show (∑ e, Stock.collect g z e) = ∑ e, z e from Finset.sum_fiberwise _ _ _]
    exact hz
  · rw [Stock.bundle_collect]
    let F : Tensor K (b.Site i) →* Tensor K I :=
      { toFun := Tensor.place (b.name i)
        map_one' := Tensor.place_one _
        map_mul' := Tensor.place_mul _ }
    have he : F ((b.shape i).tensor A (.inl j)) ≤ F (Stock.bundle ((b.shape i).wire K) z) :=
      Tensor.place_mono _ hz'
    refine (b.place_tensor A i (.inl j)).symm.le.trans (he.trans_eq ?_)
    unfold Stock.bundle
    rw [map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [map_pow]
    exact congrArg (· ^ z e) (b.place_tensor A i (.inr e))
  · intro e he
    obtain ⟨k, hk, _⟩ := Stock.collect_nonzero he
    exact congrArg Sigma.fst hk.symm

omit [Fintype I] [DecidableEq I] in
theorem local_count (i : I) :
    Fintype.card (BallShape.Requests (b.Site i) A) ≤ 1 + N ^ Fintype.card S * A.card := by
  simp only [BallShape.Requests, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Site, Fintype.card_fin, add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _)) _

theorem supply (h : b.ready A d) (hd : d ≤ M) (hM : UniformCap N A M) :
    ∃ z : b.Request A → b.Edge → ℕ,
      (∀ x, (∑ e, z x e : ℕ) ≤ b.cap A d M x ∧
        b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) (z x)) ∧
      ∀ e, ∑ x, z x e ≤ (1 + N ^ Fintype.card S * A.card) * M := by
  let U (i : I) := Finset.univ.image (b.request A i)
  have hu (i) : (U i).card ≤ 1 + N ^ Fintype.card S * A.card :=
    Finset.card_image_le.trans (b.local_count A i)
  have each (x : b.Request A) : ∃ z : b.Edge → ℕ,
      (∑ e, z e : ℕ) ≤ b.cap A d M x ∧
      b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → x ∈ U e.1 := by
    rcases x with i | ⟨⟨z, ⟨i, u⟩, rfl⟩, j⟩
    · obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i none (h i)
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ none)
    · let a := some (u, j)
      obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i a (hM (b.code i) (.inl a))
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  choose z hz ht he using each
  refine ⟨z, fun x => ⟨hz x, ht x⟩, fun e => ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (U e.1))
    (fun x _ hx => Classical.byContradiction (fun hn => hx (he x e hn)))]
  calc
    _ ≤ ∑ _ ∈ U e.1, M := Finset.sum_le_sum fun x _ => by
      have hcap : b.cap A d M x ≤ M := by cases x <;> simp [cap, hd]
      exact (Finset.single_le_sum (fun i _ => Nat.zero_le (z x i)) (Finset.mem_univ e)).trans
        (Nat.cast_le.mp ((hz x).trans hcap))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right M (hu e.1)

end Unification.OmegaNetworks.Routing.Market
end

/-!
# A transport inequality with bounded width and selector count

This is a restriction by local linear maps. It accounts for width on
each supplied wire and the number of summands. A gate count for the
maps requires a separate implementation.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Stock
open scoped Classical

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.core_protocol (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ)
    (hc : UniformCap N A M) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
      (b : Market I N) (d : ℕ), d ≤ M → b.ready A d → b.Frequent A ρ d →
      ∃ (J : Type) (_ : Fintype J) (z : J → b.Edge → ℕ),
        Fintype.card J ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire K i (b.name i (b.shape i).dst) 2) ^ w ≤
          ∑ j, bundle (b.tensor A ∘ Sum.inr) (z j) := by
  obtain ⟨k, t, ht⟩ := a.plan hM hρ
  obtain ⟨C, hC⟩ := a.card_choice
  obtain ⟨L, hL⟩ := a.bound (fun _ q => q.move.bits)
  let U := max (L + a.capacity) (N * a.capacity)
  let D := (1 + N ^ Fintype.card S * A.card) * M
  refine ⟨C * k, k * U + (1 + k * U) * D, t, fun w hw I _ _ _ b d hd hr hf => ?_⟩
  obtain ⟨h, hh, hp⟩ := ht w hw
  obtain ⟨z₀, hz, he⟩ := b.supply A hr hd hc
  have hq (q) (hq : b.Allowed a (2 ^ h) q) :
      q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
        Fintype.card q.choice ≤ (w + 1) ^ (C * Fintype.card I) :=
    ⟨hq.1, (hC I b _ _ hq).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)⟩
  have hwide (q) (hq : b.Allowed a (2 ^ h) q) (j : q.choice) :
      (∀ e, q.core j e ≤ U * w) ∧ ∀ i, q.put j i ≤ U * w := by
    constructor
    · intro e
      exact (b.width a L hL _ _ hq j e).trans (Nat.mul_le_mul (le_max_left _ _) hh)
    · intro i
      have ht := hq.2.1 j i
      rw [← mul_assoc] at ht
      exact ht.trans (Nat.mul_le_mul (le_max_right _ _) hh)
  have hstart (i) : Stock.copies (b.payload A) w i ≤ w := by unfold Stock.copies; split <;> simp
  obtain ⟨J, _, z, hs, hv, hl, ht⟩ := (hp I b d hd hf).cover
    (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ((w + 1) ^ (C * Fintype.card I)) (by positivity)
    z₀ hz hq he hstart hwide
  refine ⟨J, inferInstance, z, ?_, fun j => ?_, fun j e => ?_, ?_⟩
  · rw [← pow_mul, mul_right_comm C] at hs
    exact hs
  · have h := hv j
    rw [zero_add] at h
    exact_mod_cast h
  · exact (hl j e).trans_eq (by unfold D; ring)
  · rw [bundle_copies, Market.payload, Finset.prod_map] at ht
    exact ht

end Unification.OmegaNetworks.Routing
end

/-!
# Finite parameters uniform over permutation actions

The finite detection radius may exceed the designated payload path
length. Keeping these separate permits an independent cap for all
auxiliary requests created inside a ball.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical Pointwise

variable {k G J E A B E' A' B' : Type} [Field k] [Group G]

structure Parameters (k : Type) [Field k] (K : J → Subgroup G) (g : G) where
  sites : Finset G
  start : 1 ∈ sites
  core : Finset G
  unit : 1 ∈ core
  hop : (↑core : Set G) ⊆ hops K
  path : ℕ
  radius : ℕ
  path_pos : 0 < path
  path_le : path ≤ radius
  route : g ∈ core ^ path
  reach : g ∈ core ^ radius
  table : Finset (Tensor k sites)
  nz : 0 ∉ table
  tolerance : ℝ
  pos : 0 < tolerance
  limit : ℕ
  pay : path ≤ limit
  local_supply : UniformCap (core ^ radius).card table limit
  offers : Atlas (core ^ radius).card table limit tolerance
  frequent : ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
    (market (I := I) core unit radius g reach).Frequent table tolerance path

variable {K : J → Subgroup G} {g : G}

namespace Parameters

abbrev balls (a : Parameters k K g) (I : Type) [MulAction G I] :=
  market (I := I) a.core a.unit a.radius g a.reach

theorem ready (a : Parameters k K g) (I : Type) [MulAction G I] :
    (a.balls I).ready a.table a.path :=
  fun i => market_path _ _ _ _ _ _ a.path_le a.route i

theorem core_protocol (a : Parameters k K g) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
      let b := a.balls I
      ∃ (L : Type) (_ : Fintype L) (z : L → b.Edge → ℕ),
        Fintype.card L ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire k i (g⁻¹ • i) 2) ^ w ≤
          ∑ j, Stock.bundle (b.tensor a.table ∘ Sum.inr) (z j) := by
  let _ : Nonempty a.sites := ⟨⟨1, a.start⟩⟩
  obtain ⟨C, R, t, h⟩ := a.offers.core_protocol (a.path_pos.trans_le a.pay) a.pos a.local_supply
  refine ⟨C, R, t, fun w hw I _ _ _ => ?_⟩
  have he := h w hw I (a.balls I) _ a.pay (a.ready I) (a.frequent I)
  simpa only [balls, market_dst] using he

end Parameters

variable [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A'] [Nonempty J]
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.parameters (hgen : iSup K = ⊤) (h : Rigid (hops K) p l p' l')
    (hm : HasModels k p l p' l') (g : G) : Nonempty (Parameters k K g) := by
  obtain ⟨S, H, d, r, T, ρ, hS, hH, _, hhop, hd, hdr, hgd, hT, hρ, hh⟩ :=
    Rigid.finite_detection K hgen h hm g
  have hgr := Finset.pow_subset_pow_right hH hdr hgd
  let _ : Nonempty S := ⟨⟨1, hS⟩⟩
  obtain ⟨M, hdM, hM⟩ := uniform_cap (H ^ r).card T d
  obtain ⟨a⟩ := atlas (H ^ r).card T hT M hρ
  exact ⟨⟨S, hS, H, hH, hhop, d, r, hd, hdr, hgd, hgr, T, hT, ρ, hρ, M, hdM, hM, a,
    fun I _ _ _ => market_frequent H hH r g hgr T ρ d (hh I)⟩⟩

end Unification.OmegaNetworks.Routing
end
