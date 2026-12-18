-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardProducts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic

section
/-!
# Packing a mask into batches

A marked slot's zero-based rank determines both its batch and its
position within the batch. Hence each batch has at most `2^q` slots
and the total capacity of the used batches wastes at most one batch.
-/

namespace Unification.OmegaNetworks.Install

variable {b : ℕ}

def bucket (q z : ℕ) (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) : Bool :=
  x i && decide (Control.histogram x true (some i) / 2 ^ q = z)

private abbrev rank (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) := Control.histogram x true (some i)

private theorem rank_lt {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)} (hi : x i = true) :
    rank x i < (Finset.univ.filter fun j => x j).card := by
  simpa only [Control.rank, hi, Control.histogram_none] using Control.rank_lt x i

theorem bucket_card (q z : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun i => bucket q z x i).card ≤ 2 ^ q := by
  rw [← Finset.card_range (2 ^ q)]
  apply Finset.card_le_card_of_injOn (fun i => rank x i % 2 ^ q)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos q))
  intro i hi j hj eq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, bucket,
    Bool.and_eq_true, decide_eq_true_eq] at hi hj
  have he : rank x i = rank x j := by
    rw [← Nat.mod_add_div (rank x i) (2 ^ q), ← Nat.mod_add_div (rank x j) (2 ^ q)]
    exact congrArg₂ (fun r d => r + 2 ^ q * d) eq (hi.2.trans hj.2.symm)
  apply Control.rank_injective x
  exact Prod.ext (hi.1.trans hj.1.symm) (by simpa only [Control.rank, hi.1, hj.1] using he)

theorem buckets_card (c q : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card * 2 ^ q ≤
      (Finset.univ.filter fun i => x i).card + 2 ^ q := by
  let n := (Finset.univ.filter fun i => x i).card
  have hc : (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card ≤
      n / 2 ^ q + 1 := by
    rw [← Finset.card_range (n / 2 ^ q + 1)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro z hz
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
    simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hi
    apply Finset.mem_range.mpr
    rw [← hi.2]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt hi.1).le)
  calc
    _ ≤ (n / 2 ^ q + 1) * 2 ^ q := Nat.mul_le_mul_right _ hc
    _ ≤ n + 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem mem_bucket {c q : ℕ} (h : b ≤ c + q) {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)}
    (hi : x i = true) : ∃! z : Fin (2 ^ c), bucket q z.val x i = true := by
  have hr : rank x i / 2 ^ q < 2 ^ c := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr
    rw [← Nat.pow_add]
    calc
      rank x i < (Finset.univ.filter fun j => x j).card := rank_lt hi
      _ ≤ 2 ^ b := by simpa using Finset.card_le_univ (Finset.univ.filter fun j => x j)
      _ ≤ 2 ^ (c + q) := Nat.pow_le_pow_right (by decide) h
  refine ⟨⟨_, hr⟩, by simp [bucket, hi], fun z hz => ?_⟩
  simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hz
  exact Fin.ext hz.2.symm

end Unification.OmegaNetworks.Install
end

section
/-!
# A six-choice graph for sparse routing

Count all functions assigning six neighbors per source, allowing repetitions.
For r sources and 4r candidate destinations the fraction trapped in those
destinations is (4r/n)^(6r). Summing over both sets and then over r leaves
a graph with the required expansion.
-/

namespace Unification.OmegaNetworks.Install
open Finset

private theorem choose_bound (n r : ℕ) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (3 * n / r : ℝ) ^ r := by
  have h : (r : ℝ) ^ r / r.factorial ≤ (3 : ℝ) ^ r := calc
    _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ r := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  calc
    _ ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / r.factorial) := by
      rw [div_pow, div_mul_div_cancel₀ (by positivity)]
    _ ≤ ((n : ℝ) / r) ^ r * 3 ^ r := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; ring

private theorem failure_bound {n r : ℕ} (hr : 0 < r) (hn : 0 < n) (hs : r * 65536 ≤ n) :
    ((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ r := by
  have h₁ := choose_bound (2 * (2 * n)) r hr
  have h₂ := choose_bound n (4 * r) (by omega)
  push_cast at h₁ h₂
  calc
    _ ≤ (3 * (2 * (2 * n)) / r : ℝ) ^ r * (3 * n / (4 * r) : ℝ) ^ (4 * r) * (4 * r / n : ℝ) ^ (6 * r) := by gcongr
    _ = (15552 * r / n : ℝ) ^ r := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (r : ℝ) * 65536 ≤ n := by exact_mod_cast hs
      linarith

private abbrev Raw (n : ℕ) := Candidate (2 * n) → Fin 6 → Fin n

private def trapped {n : ℕ} (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) : Finset (Raw n) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ => if i ∈ S then T else univ

private theorem trapped_count {n : ℕ} (hn : 0 < n) (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) :
    ((trapped S T).card : ℝ) =
      Fintype.card (Raw n) * (T.card / n : ℝ) ^ (6 * S.card) := by
  rw [trapped, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ = ∏ i : Candidate (2 * n), ((n : ℝ) ^ 6 * (if i ∈ S then (T.card / n : ℝ) ^ 6 else 1)) := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.card_piFinset_const]
      by_cases h : i ∈ S
      · rw [ite_eq_left h, ite_eq_left h, Nat.cast_pow, ← mul_pow, mul_div_cancel₀ _ (by positivity)]
      · simp [h]
    _ = _ := by
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, pow_mul]
      simp [Raw]

private def failures (n r : ℕ) : Finset (Raw n) :=
  ((univ.powersetCard r) ×ˢ (univ.powersetCard (4 * r))).biUnion fun st => trapped st.1 st.2

private theorem failures_count {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : r * 65536 ≤ n) :
    ((failures n r).card : ℝ) ≤ Fintype.card (Raw n) * (1 / 2 : ℝ) ^ r := by
  let st := (univ : Finset (Candidate (2 * n))).powersetCard r ×ˢ
    (univ : Finset (Fin n)).powersetCard (4 * r)
  calc
    _ ≤ ∑ p ∈ st, ((trapped p.1 p.2).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ = st.card * (Fintype.card (Raw n) * (4 * r / n : ℝ) ^ (6 * r)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hp
      rw [trapped_count hn, (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2]
      push_cast
      rfl
    _ = Fintype.card (Raw n) * (((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r)) := by
      simp only [st, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (failure_bound hr hn hs) (by positivity)

private theorem half_sum (k : ℕ) :
    (∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem raw_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Raw n, ∀ S : Finset (Candidate (2 * n)), S.card * 65536 ≤ n →
      4 * S.card ≤ (S.biUnion (fun i => univ.image (g i))).card := by
  let k := n / 65536
  let bad := (range k).biUnion fun i => failures n (i + 1)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : (bad.card : ℝ) < Fintype.card (Raw n) := calc
    _ ≤ ∑ i ∈ range k, ((failures n (i + 1)).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ ≤ ∑ i ∈ range k, Fintype.card (Raw n) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact failures_count hn (by omega) (by omega)
    _ = Fintype.card (Raw n) * (1 - (1 / 2 : ℝ) ^ k) := by rw [← mul_sum, half_sum]
    _ < _ := mul_lt_of_lt_one_right (by exact_mod_cast Fintype.card_pos (α := Raw n))
      (sub_lt_self _ (by positivity))
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset (Raw n)).card from Nat.cast_lt.mp hb)
  refine ⟨g, fun S hS => ?_⟩
  by_contra! hlt
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hlt.le
    (by simpa using (show 4 * S.card ≤ n by omega))
  apply hg
  refine mem_biUnion.mpr ⟨S.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [show S.card - 1 + 1 = S.card by omega, failures]
  refine mem_biUnion.mpr ⟨(S, T), by simp [hc], ?_⟩
  refine Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (fun j => ?_))
  by_cases hi : i ∈ S
  · simpa only [ite_eq_left hi] using hT (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ j)⟩)
  · simp [hi]

/-- Split each target into groups of at most 24 links. At most one
partially filled group per old target is charged in addition to the
total number of links divided by 24. -/
private theorem split_links (n : ℕ) (hn : 0 < n) (f : Link (2 * n) → Fin n) :
    ∃ (e : Link (2 * n) → Fin (2 * n) × Fin 24) (old : Fin (2 * n) → Fin n),
      Function.Injective e ∧ ∀ x, old (e x).1 = f x := by
  classical
  let fiber := fun j => {x // f x = j}
  let block := fun j => Fin (Fintype.card (fiber j) / 24 + 1)
  have hl : (∑ j, Fintype.card (fiber j)) = 24 * n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    simp [Link, Candidate]
    omega
  have hb : Fintype.card (Sigma block) ≤ Fintype.card (Fin (2 * n)) := by
    have he : (∑ j, Fintype.card (fiber j) / 24) * 24 ≤ 24 * n := by
      rw [sum_mul, ← hl]
      exact sum_le_sum (fun j _ => Nat.div_mul_le_self _ _)
    simp only [Fintype.card_sigma, block, Fintype.card_fin, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  let enc := Classical.choice (Function.Embedding.nonempty_of_card_le hb)
  have : Nonempty (Sigma block) := ⟨⟨⟨0, hn⟩, ⟨0, by omega⟩⟩⟩
  obtain ⟨dec, hdec⟩ := enc.injective.hasLeftInverse
  have hsize (j) : Fintype.card (fiber j) ≤ Fintype.card (block j × Fin 24) := by
    simp only [block, Fintype.card_prod, Fintype.card_fin]
    omega
  let spot (j) := Classical.choice (Function.Embedding.nonempty_of_card_le (hsize j))
  let route (x : Sigma fiber) : Fin (2 * n) × Fin 24 :=
    (enc ⟨x.1, (spot x.1 x.2).1⟩, (spot x.1 x.2).2)
  have hi : Function.Injective route := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have he := enc.injective (congrArg Prod.fst h)
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hs := congrArg Prod.snd h
    have hxy : spot i x = spot i y :=
      Prod.ext (eq_of_heq (Sigma.mk.inj he).2) hs
    rw [(spot i).injective hxy]
  refine ⟨route ∘ (Equiv.sigmaFiberEquiv f).symm, fun j => (dec j).1,
    hi.comp (Equiv.sigmaFiberEquiv f).symm.injective, ?_⟩
  intro x
  exact congrArg Sigma.fst (hdec _)

theorem graph_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Graph (2 * n), Expands g ∧ ∀ j, degree g univ j ≤ 24 := by
  obtain ⟨f, hf⟩ := raw_exists n hn
  obtain ⟨e, old, he, hold⟩ := split_links n hn (Function.uncurry f)
  let g : Graph (2 * n) := fun i j => (e (i, j)).1
  refine ⟨g, ?_, fun j => ?_⟩
  · intro S hS
    have hS' : S.card * 65536 ≤ n := by linarith only [hS]
    refine (hf S hS').trans (card_le_card_of_surjOn old ?_)
    intro y hy
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact ⟨g i k, mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hk⟩, hold (i, k)⟩
  · unfold degree
    rw [← card_fin 24]
    apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
    intro x hx y hy hxy
    exact he (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)

end Unification.OmegaNetworks.Install
end

section
/-! # Implementing the peeling rounds by bounded local updates -/

namespace Unification.OmegaNetworks.Install

variable {n : ℕ} {g : Graph n}

theorem depends_init (n : ℕ) : Depends (init (n := n)) 1 := by
  rintro ⟨i, k⟩
  refine ⟨{i}, by simp, fun x y h => ?_⟩
  cases k
  · exact h _ (by simp)
  · rfl

/-- Six lists of at most 24 incident links suffice to compute the current
degrees. The previous value of the output and its activity bit are also read. -/
theorem depends_step (h : ∀ j, degree g Finset.univ j ≤ 24) : Depends (step g) 200 := by
  rintro ⟨i, r⟩
  let links (j : Fin n) : Finset (Link n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = j)
  let neighbors (k : Fin 6) : Finset (Status n) :=
    (links (g i k)).image (fun e => (e.1, none))
  let U := Finset.univ.biUnion neighbors
  refine ⟨insert (i, r) (insert (i, none) U), ?_, fun x y he => ?_⟩
  · have hu : U.card ≤ 144 := calc
      U.card ≤ ∑ k, (neighbors k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 6, 24 := Finset.sum_le_sum (fun k _ => Finset.card_image_le.trans (h (g i k)))
      _ = _ := by simp
    have := Finset.card_insert_le (i, r) (insert (i, none) U)
    have := Finset.card_insert_le (i, none) U
    omega
  have hd (k : Fin 6) : degree g (active x) (g i k) = degree g (active y) (g i k) := by
    unfold degree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, mem_active, Finset.mem_univ, and_true]
    by_cases hj : g e.1 e.2 = g i k
    · have hm : (e.1, none) ∈ U := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, by simp [links, hj], rfl⟩⟩
      rw [he _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))]
    · simp only [hj, and_false]
  have hf : first g (active x) i = first g (active y) i := by simp only [first, hd]
  have ha := he (i, none) (by simp)
  have hb := he (i, r) (by simp)
  cases r <;> simp only [step, hf, ha, hb]

private def readLinks (x : Status n → Bool) (e : Link n) := x (e.1, some e.2)

private theorem depends_read (n : ℕ) : Depends (readLinks (n := n)) 1 :=
  fun e => ⟨{(e.1, some e.2)}, by simp, fun _ _ h => h _ (by simp)⟩

def assignCost := 100 * (1 + localCost 1 + localCost 200)

theorem assign_net (F : Type) [Field F] (h : ∀ j, degree g Finset.univ j ≤ 24) :
    BNet F (fun mask (e : Link n) => assign g mask e.1 e.2) (assignCost * n * (1 + rounds n)) := by
  let M := 14 * (1 + localCost 1 + localCost 200) * n
  have seed : BNet F (init (n := n)) M := by
    apply ((depends_init n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have next : BNet F (step g) M := by
    apply ((depends_step h).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have last : BNet F (readLinks (n := n)) M := by
    apply ((depends_read n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have run (r : ℕ) : BNet F (fun mask => (step g)^[r] (init mask)) (M + r * M) := by
    induction r with
    | zero => simpa using seed
    | succ r ih =>
      simpa only [Function.comp_def, Function.iterate_succ_apply', Nat.succ_mul, Nat.add_assoc] using
        ih.comp next
  apply ((run (rounds n)).comp last).mono
  unfold M assignCost
  ring_nf
  omega

end Unification.OmegaNetworks.Install
end

section
/-!
# Sparse compaction into a fixed dyadic capacity

The costs of successive halvings sum to a geometric series. In
particular there is no logarithmic factor multiplying the payload.
-/

namespace Unification.OmegaNetworks.Install

def switchCost := 20 * (assignCost + localCost 48 + 1)

variable (F J : Type) [Field F] [Fintype J]

private theorem half_net (l : ℕ) (hl : 1 ≤ l) :
    ∃ f : Records (Fin (2 * 2 ^ l)) J → Records (Fin (2 ^ l)) J,
      BNet F f (switchCost * 2 ^ l * (1 + l + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ l → Carries x (f x) := by
  have hex : ∃ g : Graph (2 ^ l), Expands g ∧ ∀ j, degree g Finset.univ j ≤ 24 := by
    cases l with
    | zero => omega
    | succ l =>
      rw [pow_succ']
      exact graph_exists (2 ^ l) (by positivity)
  obtain ⟨g, he, hd⟩ := hex
  have sig := (assign_net F hd).parallel (BNet.id F (Candidate (2 ^ l) × J))
  have sw := (depends_switch (J := J) g hd).bnet F
  refine ⟨switch g ∘ signal g, (sig.comp sw).mono ?_, switch_carries g (by positivity) he⟩
  simp only [rounds, Nat.clog_pow _ _ (by decide : 1 < 2), switchCost,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

/-- Compact the marked records from `2^(h+k)` candidate slots to `2^h` slots. -/
theorem compact (h k : ℕ) (hh : 1 ≤ h) :
    ∃ f : Records (Fin (2 ^ (h + k))) J → Records (Fin (2 ^ h)) J,
      BNet F f ((switchCost + 1) * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → Carries x (f x) := by
  induction k with
  | zero =>
    refine ⟨id, (BNet.id F _).mono ?_, fun _ _ => ⟨.refl _, fun _ _ => rfl⟩⟩
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_zero]
    ring_nf
    omega
  | succ k ih =>
    rw [← Nat.add_assoc h k, pow_succ']
    obtain ⟨f, hf, ef⟩ := half_net F J (h + k) (by omega)
    obtain ⟨g, hg, eg⟩ := ih
    refine ⟨_, (hf.comp hg).mono ?_, fun x hx => ?_⟩
    · ring_nf
      omega
    · have ht := ef x (hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right h k)))
      exact ht.trans (eg _ (by rwa [ht.card]))

end Unification.OmegaNetworks.Install
end

section
/-!
# Pooling queries to the same scalar table

Only marked arguments contribute. Compact them into the smaller bank of
table calls and fill unused positions with an argument of weight one.
-/

namespace Unification.OmegaNetworks.Install

variable {F I J K : Type} [Field F]

theorem Carries.prod [Fintype I] [Fintype K] {x : Records I J} {y : Records K J}
    (h : Carries x y) (f : (J → Bool) → F) :
    (∏ i ∈ marked y, f (payload y i)) = ∏ i ∈ marked x, f (payload x i) := by
  rw [← Finset.prod_coe_sort (marked y), ← Finset.prod_coe_sort (marked x)]
  symm
  exact Fintype.prod_equiv h.choose _ _ (fun i => congrArg f (funext (h.choose_spec i)).symm)

private def fill (dummy : J → Bool) (x : Records I J) (ij : I × J) : Bool :=
  if x (.inl ij.1) then x (.inr ij) else dummy ij.2

private theorem fill_depends (dummy : J → Bool) : Depends (fill (I := I) dummy) 2 := by
  classical
  intro ij
  refine ⟨{.inl ij.1, .inr ij}, by simp, fun x y h => ?_⟩
  simp only [fill, h (.inl ij.1) (by simp), h (.inr ij) (by simp)]

private theorem filled_prod [Fintype I] {f : (J → Bool) → F} {dummy : J → Bool}
    (he : f dummy = 1) (x : Records I J) :
    (∏ i, f (fun j => fill dummy x (i, j))) = ∏ i ∈ marked x, f (payload x i) := by
  rw [marked, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x (.inl i) = true
  · simp [h, fill]; rfl
  · simp [h, fill, he]

def poolCost := switchCost + 2 + localCost 2

theorem pool [Fintype J] {h k m : ℕ} {f : (J → Bool) → F}
    (hh : 1 ≤ h) (hf : Weight F f m) (dummy : J → Bool) (he : f dummy = 1) :
    ∃ g : Records (Fin (2 ^ (h + k))) J → F,
      Weight F g (2 ^ h * m + poolCost * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → g x = ∏ i ∈ marked x, f (payload x i) := by
  obtain ⟨c, hc, heq⟩ := compact F J h k hh
  have ht := (fill_depends (I := Fin (2 ^ h)) dummy).bnet F
  have hw := (hc.comp ht).weight (hf.prod h)
  refine ⟨_, hw.mono ?_, fun x hx => (filled_prod he (c x)).trans ((heq x hx).prod f)⟩
  have hk : 2 ^ h ≤ 2 ^ (h + k) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hu : 2 ^ h + 2 ^ h * Fintype.card J + localCost 2 * (2 ^ h * Fintype.card J) ≤
      (1 + localCost 2) * 2 ^ (h + k) * (1 + h + k + Fintype.card J) := by
    calc
      _ ≤ (1 + localCost 2) * 2 ^ h * (1 + Fintype.card J) := by ring_nf; omega
      _ ≤ _ := by gcongr; omega
  unfold poolCost
  grw [hu]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Install
end

section
/-!
# Dividing one group of transports into batches

Each marked endpoint identifies the physical slot of its source. Both
endpoints consult the same source slot to determine their batch.
-/

namespace Unification.OmegaNetworks.Install

abbrev Idx (s : ℕ) := Fin (2 ^ s)

variable {s r : ℕ}

def Aligned (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (x : Records (Idx s) (Fin r)) : Prop :=
  (∀ i ∈ marked x, idOf (payload x i) ∈ marked x) ∧
    Set.InjOn (fun i => (idOf (payload x i), payload x i o)) (marked x)

def select (idOf : (Fin r → Bool) → Idx s) (q j : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx s) (Fin r) :=
  Sum.elim (fun i => x (.inl i) && bucket q j (x ∘ Sum.inl) (idOf (payload x i))) (x ∘ Sum.inr)

def batches (idOf : (Fin r → Bool) → Idx s) (q c : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx c) (Bus (Idx s) (Fin r)) :=
  Sum.elim (fun j => decide (∃ i, bucket q j.val (x ∘ Sum.inl) i = true))
    (fun z => select idOf q z.1.val x z.2)

end Unification.OmegaNetworks.Install
end

section
/-!
# Dividing a group preserves oriented pairing

Both orientations consult the same identifier. Injectivity of
(identifier, orientation) bounds the selected endpoints by twice the
number of identifiers in the batch.
-/

namespace Unification.OmegaNetworks.Install

variable {s r q c : ℕ} {idOf : (Fin r → Bool) → Idx s}
variable {x : Records (Idx s) (Fin r)} {o : Fin r}

private theorem mem_select {z : ℕ} {i : Idx s} : i ∈ marked (select idOf q z x) ↔
    i ∈ marked x ∧ bucket q z (x ∘ Sum.inl) (idOf (payload x i)) = true := by
  simp [select]

private theorem selected (hx : Aligned o idOf x) (q z : ℕ) :
    (marked (select idOf q z x)).card ≤ 2 * 2 ^ q ∧ Unambiguous (select idOf q z x) := by
  let f (i) := (idOf (payload x i), payload x i o)
  let S := Finset.univ.filter (fun i => bucket q z (x ∘ Sum.inl) i)
  have inj : Set.InjOn f (marked (select idOf q z x)) :=
    fun _ hi _ hj => hx.2 (mem_select.mp hi).1 (mem_select.mp hj).1
  constructor
  · calc
      _ ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_le_card_of_injOn f ?_ inj
        intro i hi
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_select.mp hi).2⟩, Finset.mem_univ _⟩
      _ = 2 * S.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (bucket_card q z _)
  · intro i hi j hj h
    apply inj hi hj
    exact congrArg (fun p => (idOf p, p o)) h

theorem divide {s r q c : ℕ} (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (hf : ∀ p, idOf (flip o p) = idOf p) (hc : s ≤ c + q)
    (x : Records (Idx s) (Fin r)) (hx : Aligned o idOf x) :
    let y := batches idOf q c x
    (marked y).card * 2 ^ q ≤ (marked x).card + 2 ^ q ∧
    (∀ j ∈ marked y, (marked (payload y j)).card ≤ 2 * 2 ^ q ∧ Unambiguous (payload y j)) ∧
    ((∀ j ∈ marked y, Closed o (payload y j)) ↔ Closed o x) := by
  let y := batches idOf q c x
  have hy : marked y = Finset.univ.filter (fun z : Idx c => ∃ i, bucket q z.val (x ∘ Sum.inl) i = true) :=
    by ext; simp [y, batches]
  refine ⟨?_, fun j _ => selected hx q j.val, ?_, ?_⟩
  · rw [hy]
    exact buckets_card c q (x ∘ Sum.inl)
  · intro h i hi
    obtain ⟨z, hz, _⟩ := mem_bucket hc (x := x ∘ Sum.inl) (mem_marked.mp (hx.1 i hi))
    have hzy : z ∈ marked y := by
      rw [hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hz⟩
    have hh : Closed o (select idOf q z.val x) := h z hzy
    obtain ⟨j, hj, he⟩ := hh i (mem_select.mpr ⟨hi, hz⟩)
    exact ⟨j, (mem_select.mp hj).1, he⟩
  · intro h z _
    change Closed o (select idOf q z.val x)
    intro i hi
    obtain ⟨hi, hb⟩ := mem_select.mp hi
    obtain ⟨j, hj, he⟩ := h i hi
    exact ⟨j, mem_select.mpr ⟨hj, by rw [he, hf]; exact hb⟩, he⟩

end Unification.OmegaNetworks.Install
end

section
/-!
# A layer of shorter permutation calls

A candidate module lists oriented ends of chunk transports. Its closure
tests that opposite ends have matching identifiers and payloads. Both
the set of modules in use and the set of endpoints within each module
may depend on the selector and the input.
-/

namespace Unification.OmegaNetworks.Install

structure Layer where
  /-- Height of a shorter call. -/
  l : ℕ
  /-- Width of a shorter call. -/
  u : ℕ
  /-- The installation reserves `2^o` physical modules. -/
  o : ℕ
  /-- Excess log count of candidate modules. -/
  c : ℕ
  /-- Excess log count of candidate endpoints per module. -/
  d : ℕ
  /-- Endpoint width including the orientation bit. -/
  r : ℕ
  orientation : Fin r
  l_pos : 1 ≤ l
  o_pos : 1 ≤ o
  fits : 1 + l + r ≤ u

namespace Layer

variable (p : Layer)

abbrev Footprint := Bus (Fin (2 ^ (p.l + p.d))) (Fin p.r)
abbrev Ports := Bus (Fin (2 ^ (p.o + p.c))) p.Footprint

def Valid (x : p.Ports → Bool) : Prop :=
  (marked x).card * 131072 ≤ 2 ^ p.o ∧ ∀ i ∈ marked x,
    (marked (payload x i)).card * 131072 ≤ 2 ^ p.l ∧ Unambiguous (payload x i)

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  ∏ i ∈ marked x, if Closed p.orientation (payload x i) then 1 else 0

/-- The cost of handling candidate endpoints and the module masks. -/
def work : ℕ :=
  2 ^ (p.o + p.c) * (1 + p.o + p.c + 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.u))

/-- The network up to the point where the chunk transports must be wired.
Invalid configurations have coefficient zero before any transports are checked. -/
def Open (F : Type) [Field F] (h v m : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Layer

/-- Protocol construction before installing the recursive calls. -/
def OpenProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Layer) (m : ℕ), (p.l : ℝ) ≤ τ * h ∧ Y * (h : ℝ) ^ A ≤ p.u ∧
        (2 : ℝ) ^ p.o * (2 : ℝ) ^ p.l * p.u ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m + p.work : ℕ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m

end Unification.OmegaNetworks.Install
end

section
/-!
# Installing the transport modules

First compact endpoints inside a candidate module, then compact the
selected modules as whole records. Only physical module slots invoke
the smaller tagged permutation verifier.
-/

namespace Unification.OmegaNetworks.Install

open Classical
variable {F : Type} [Field F] {m : ℕ}

private def cost := poolCost + switchCost + 1002

private theorem Layer.bill (p : Layer) (m : ℕ) :
    2 ^ p.o * ((switchCost + 1) * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) + (m + 1000 * 2 ^ p.l * p.u)) +
        poolCost * 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤
      2 ^ p.o * m + cost * p.work := by
  have hr := p.fits
  have ho : 2 ^ p.o ≤ 2 ^ (p.o + p.c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 2 ^ p.l ≤ 2 ^ (p.l + p.d) := Nat.pow_le_pow_right (by decide) (by omega)
  have a : 2 ^ p.o * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul_left _ (show 1 + p.l + p.d + p.r ≤ 1 + p.l + p.d + p.u by omega)).trans
      (Nat.le_add_left ..)
  have b : 2 ^ p.o * 2 ^ p.l * p.u ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul hl (Nat.le_add_left ..)).trans (Nat.le_add_left ..)
  have c : 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤ p.work := by
    unfold work
    gcongr
    simp only [Footprint, Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [← mul_one_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₁ := Nat.mul_le_mul_left (switchCost + 1) a
  have h₂ := Nat.mul_le_mul_left 1000 b
  have h₃ := Nat.mul_le_mul_left poolCost c
  unfold cost
  ring_nf at h₁ h₂ h₃ ⊢
  omega

private theorem Layer.install (p : Layer) (ht : Radix.Tag F p.l p.u m) :
    ∃ f : (p.Ports → Bool) → F, Weight F f (2 ^ p.o * m + cost * p.work) ∧
      ∀ x, p.Valid x → f x = p.close F x := by
  obtain ⟨s, hs, es⟩ := compact F (Fin p.r) p.l p.d p.l_pos
  obtain ⟨g, hg, eg⟩ := check_turns p.orientation (by simpa using p.fits) ht
  have verify (x : p.Footprint → Bool) (hx : (marked x).card * 131072 ≤ 2 ^ p.l)
      (hy : Unambiguous x) : (g ∘ s) x = if Closed p.orientation x then 1 else 0 := by
    have he := es x hx
    simp only [Function.comp_apply, eg _ (he.unambiguous hy), he.closed_iff]
  let dummy : p.Footprint → Bool := fun _ => false
  have hd : marked dummy = ∅ := by simp [marked, dummy]
  have he : (g ∘ s) dummy = 1 := by
    rw [verify dummy (by simp [hd]) (by simp [Unambiguous, hd])]
    simp [Closed, hd]
  obtain ⟨f, hf, ef⟩ := pool (k := p.c) p.o_pos (hs.weight hg) dummy he
  refine ⟨f, hf.mono ?_, fun x hx => ?_⟩
  · simpa only [Fintype.card_fin] using p.bill m
  · rw [ef x hx.1]
    exact Finset.prod_congr rfl fun i hi => verify _ (hx.2 i hi).1 (hx.2 i hi).2

private theorem Layer.contract (p : Layer) {h v s : ℕ} (ho : p.Open F h v m)
    (ht : Radix.Tag F p.l p.u s) :
    ∃ n ≤ (m + cost * p.work) + 2 ^ p.o * s, Radix.Tag F h v n := by
  obtain ⟨g, hg, he⟩ := p.install ht
  obtain ⟨b, e, f, hf, hv, hsum⟩ := ho
  obtain ⟨u, hu, hk⟩ := hg b e
  refine ⟨m + u, by omega, ?_⟩
  unfold Radix.Tag
  convert hf.comp hk using 1
  funext x _
  rw [hsum x]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : f x y = 0
  · simp only [hy, zero_mul]
  · rw [he _ (hv x y hy)]

/-- Uniformly bounded installed width suffices for the inductive
protocol. Control, switching and padding cost subpolynomial overhead. -/
theorem protocol_of_open (ho : OpenProtocol F) : Radix.Protocol F := by
  obtain ⟨C, hC, hh⟩ := ho
  refine ⟨C, hC, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, J, hJ⟩ := hh τ hτ
  refine ⟨Y, hY, J, fun A hA ζ hζ => ?_⟩
  have grow := ((tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hJ A hA _ (half_pos hζ), grow.eventually_ge_atTop (cost + 1 : ℕ),
    Filter.eventually_gt_atTop 0] with h H hb hp
  obtain ⟨p, m, hl, hu, hL, hm, hg⟩ := H
  refine ⟨p.l, p.u, m + cost * p.work, 2 ^ p.o, p.l_pos, hl, hu, by simpa using hL, ?_,
    fun s ht => p.contract hg ht⟩
  calc
    (↑(m + cost * p.work) : ℝ) ≤ (↑(m + p.work) : ℝ) * (cost + 1 : ℕ) := by
      exact_mod_cast (show m + cost * p.work ≤ (m + p.work) * (cost + 1) by ring_nf; omega)
    _ ≤ ((2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2)) * (h : ℝ) ^ (ζ / 2) :=
      mul_le_mul hm hb (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity), add_halves]

end Unification.OmegaNetworks.Install
end

section
/-!
# A fixed partition of the available transport slots

The local circuits supply endpoints in groups. Which slots are used,
their matching, and their payload may depend on the input and selector.
A group needs only a bound on total capacity. The circuit itself finds
the active batches within each group.
-/

namespace Unification.OmegaNetworks.Install

structure Plan where
  layer : Layer
  /-- Number of groups, in log scale. -/
  g : ℕ
  /-- Number of batches per group, in log scale. -/
  t : ℕ
  /-- Number of identifiers in a batch, in log scale. -/
  q : ℕ
  partition : Idx g × Idx t ≃ Idx (layer.o + layer.c)
  enough : layer.l + layer.d ≤ t + q
  fits : q + 18 ≤ layer.l
  ids : slots (word (layer.l + layer.d)) → Fin layer.r
  disjoint : ∀ i, ids i ≠ layer.orientation

namespace Plan

variable (p : Plan)

abbrev width := p.layer.l + p.layer.d
abbrev Ports := Idx p.g × p.layer.Footprint

def block (x : p.Ports → Bool) (i : Idx p.g) (j : p.layer.Footprint) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.layer.r → Bool) : Idx p.width :=
  Control.decode p.width (v ∘ p.ids)

def Valid (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.layer.orientation p.idOf (p.block x i)) ∧
  ((∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.layer.orientation (p.block x i) then 1 else 0

def layout : Idx p.g × Bus (Idx p.t) p.layer.Footprint ≃ p.layer.Ports :=
  (Equiv.prodSumDistrib _ _ _).trans
    (p.partition.sumCongr ((Equiv.prodAssoc _ _ _).symm.trans
      (p.partition.prodCongr (.refl _))))

noncomputable def distribute (x : p.Ports → Bool) (j : p.layer.Ports) : Bool :=
  let z := p.layout.symm j
  batches p.idOf p.q p.t (p.block x z.1) z.2

end Plan
end Unification.OmegaNetworks.Install
end

section
/-! # Distributing groups of endpoint pairs among the candidate modules -/

namespace Unification.OmegaNetworks.Install.Plan

variable (p : Plan) (x : p.Ports → Bool)

private noncomputable abbrev split (i : Idx p.g) := batches p.idOf p.q p.t (p.block x i)

private theorem flags (i : Idx p.g) (j : Idx p.t) :
    p.distribute x (.inl (p.partition (i, j))) = p.split x i (.inl j) := by
  change p.distribute x (p.layout (i, .inl j)) = _
  simp only [distribute, Equiv.symm_apply_apply]

private theorem values (i : Idx p.g) (j : Idx p.t) :
    payload (p.distribute x) (p.partition (i, j)) = payload (p.split x i) j := by
  funext k
  change p.distribute x (p.layout (i, .inr (j, k))) = _
  simp only [distribute, Equiv.symm_apply_apply]
  rfl

private theorem in_partition (i : Idx p.g) (j : Idx p.t) :
    p.partition (i, j) ∈ marked (p.distribute x) ↔ j ∈ marked (p.split x i) := by
  rw [mem_marked, flags, mem_marked]

private theorem count_distributed :
    (marked (p.distribute x)).card = ∑ i, (marked (p.split x i)).card := by
  simp only [marked, Finset.card_filter]
  rw [← p.partition.sum_comp, Fintype.sum_prod_type]
  simp only [flags]

private theorem idOf_flip (y : Fin p.layer.r → Bool) :
    p.idOf (flip p.layer.orientation y) = p.idOf y := by
  unfold idOf
  apply congrArg
  funext j
  simp [flip, p.disjoint j]

theorem distributed (p : Plan) (F : Type) [Field F] (x : p.Ports → Bool) (h : p.Valid x) :
    p.layer.Valid (p.distribute x) ∧ p.layer.close F (p.distribute x) = p.close F x := by
  have hd (i : Idx p.g) := divide _ _ p.idOf_flip p.enough (p.block x i) (h.1 i)
  have hc : (marked (p.distribute x)).card * 2 ^ p.q ≤
      (∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q := by
    rw [count_distributed, Finset.sum_mul]
    calc
      _ ≤ ∑ i, ((marked (p.block x i)).card + 2 ^ p.q) :=
        Finset.sum_le_sum fun i _ => (hd i).1
      _ = _ := by simp [Finset.sum_add_distrib]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos p.q)
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right 131072 hc).trans h.2
  · intro k hk
    obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
    rw [values]
    obtain ⟨hb, hu⟩ := (hd i).2.1 j ((p.in_partition x i j).mp hk)
    refine ⟨(Nat.mul_le_mul_right _ hb).trans ?_, hu⟩
    calc
      2 * 2 ^ p.q * 131072 = 2 ^ (p.q + 18) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) p.fits
  · have iffClosed : (∀ k ∈ marked (p.distribute x),
        Closed p.layer.orientation (payload (p.distribute x) k)) ↔
        ∀ i, Closed p.layer.orientation (p.block x i) := by
      constructor
      · intro H i
        apply (hd i).2.2.mp
        intro j hj
        have hm := H _ ((p.in_partition x i j).mpr hj)
        rw [values] at hm
        exact hm
      · intro H k hk
        obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
        rw [values]
        exact (hd i).2.2.mpr (H i) j ((p.in_partition x i j).mp hk)
    classical
    rw [Layer.close, Finset.prod_boole, close]
    congr 1
    exact propext iffClosed

end Unification.OmegaNetworks.Install.Plan
end

section
/-! # Packing whole fibres into bins of twice the average capacity -/

namespace Unification.OmegaNetworks.Install
open Finset

theorem exists_bins {α β : Type} [Fintype α] [DecidableEq β] (group : α → β) (u v : ℕ)
    (hs : ∀ y, (Finset.univ.filter (fun x => group x = y)).card ≤ u)
    (hu : 0 < u) (hc : Fintype.card α ≤ v * u) :
    ∃ e : α ↪ Fin v × Fin (2 * u), ∀ x y, group x = group y → (e x).1 = (e y).1 := by
  classical
  by_cases hv : v = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa [hv] using hc)
    exact ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  let _ : NeZero v := ⟨hv⟩
  let bin (p : β → Fin v) (s : Finset β) (j : Fin v) :=
    univ.filter (fun x => group x ∈ s ∧ p (group x) = j)
  have assign (s : Finset β) : ∃ p, ∀ j, (bin p s j).card ≤ 2 * u := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp [bin]⟩
    | insert y s hy ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi⟩ := Fintype.exists_card_fiber_le_of_card_le_mul (f := p ∘ group)
        (n := u) (by simpa using hc)
      let q := Function.update p y i
      refine ⟨q, fun j => ?_⟩
      by_cases he : i = j
      · subst j
        have sub : bin q (insert y s) i ⊆
            univ.filter (fun x => (p ∘ group) x = i) ∪ univ.filter (fun x => group x = y) := by
          intro x hx
          by_cases h : group x = y
          · simp [h]
          · have := (mem_filter.mp hx).2.2
            simp [q, h] at this
            simp [this]
        exact (card_le_card sub).trans ((card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add hi (hs y)))
      · apply (card_le_card ?_).trans (hp j)
        intro x hx
        by_cases h : group x = y
        · simp [bin, q, h, he] at hx
        · simpa [bin, q, h] using hx
  let s := univ.image group
  obtain ⟨p, hp⟩ := assign s
  have index (j : Fin v) : ∃ f : α → Fin (2 * u), Set.InjOn f (bin p s j) := by
    obtain ⟨e⟩ : Nonempty (bin p s j ↪ Fin (2 * u)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hp j)
    refine ⟨fun x => if h : x ∈ bin p s j then e ⟨x, h⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy he
    simp only [mem_coe] at hx hy
    simp only [dite_eq_left hx, dite_eq_left hy] at he
    exact congrArg Subtype.val (e.injective he)
  choose f hf using index
  have mem (x : α) : x ∈ bin p s (p (group x)) := by simp [bin, s]
  let pack (x : α) := (p (group x), f (p (group x)) x)
  have inj : Function.Injective pack := by
    intro x y e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    rw [h₁] at h₂
    exact hf _ (h₁ ▸ mem x) (mem y) h₂
  exact ⟨⟨pack, inj⟩, fun _ _ h => congrArg p h⟩

end Unification.OmegaNetworks.Install
end

section
/-! # Pushing a weighted network through deterministic postprocessing -/

namespace Unification.OmegaNetworks.Install

theorem push {F I J : Type} [Field F] [Fintype J] {a b : Wire}
    {f : Val a → Val b → F} {m n : ℕ} (hf : Net F a b f m) (i : I ≃ slots b)
    {g : (I → Bool) → (J → Bool)} (hg : BNet F g n)
    (valid : (J → Bool) → Prop) (orig : (I → Bool) → F) (result : (J → Bool) → F)
    (h : ∀ x y, f x y ≠ 0 → let z := bits b y ∘ i
      valid (g z) ∧ result (g z) = orig z) :
    ∃ v ≤ m + n, ∃ (c : Wire) (j : J ≃ slots c) (k : Val a → Val c → F),
      Net F a c k v ∧ (∀ x y, k x y ≠ 0 → valid (bits c y ∘ j)) ∧
      ∀ x, (∑ y, f x y * orig (bits b y ∘ i)) = ∑ y, k x y * result (bits c y ∘ j) := by
  let c := word (Fintype.card J)
  let _ : DecidableEq (Val c) := valDecidableEq c
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  let emit (y : Val b) := (bits c).symm (g (bits b y ∘ i) ∘ j.symm)
  have eqn (y) : bits c (emit y) ∘ j = g (bits b y ∘ i) := by
    simp [emit, Function.comp_def]
  obtain ⟨u, hu, emit_net⟩ := hg b c i j
  refine ⟨m + u, Nat.add_le_add_left hu m, c, j, _, hf.comp emit_net, ?_, ?_⟩
  · intro x z hz
    by_contra hn
    apply hz
    apply Finset.sum_eq_zero
    intro y _
    change f x y * (@ite F (emit y = z) (valDecidableEq c _ _) 1 0) = 0
    by_cases hy : f x y = 0
    · simp [hy]
    · have ne : emit y ≠ z := by
        rintro rfl
        exact hn (by rw [eqn]; exact (h x y hy).1)
      simp [ne]
  · intro x
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change _ = f x y * result (bits c (emit y) ∘ j)
    by_cases hy : f x y = 0
    · simp [hy]
    · rw [eqn, (h x y hy).2]

end Unification.OmegaNetworks.Install
end

/-! # Summing a weight over hidden indices -/

noncomputable section
namespace Unification.OmegaNetworks.Install.Weight
open Classical

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | unit => exact Net.empty
  | bit => exact Net.table _ _ _ (by decide)
  | pair a b ha hb =>
    simpa only [one_mul, wd] using (ha.par hb).pre (.unit' _)

private theorem sum_aux (b : Wire) (j : J ≃ slots b) {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) := by
  intro a i
  obtain ⟨n, hn, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨u, hu, id⟩ := DNet.id F a
  have G := ((id.par (free b)).pre (.unit' _)).comp k
  refine ⟨u + wd b + n, ?_, ?_⟩
  · simpa [Fintype.card_congr i, Fintype.card_congr j] using Nat.add_le_add (Nat.add_le_add_right hu (wd b)) hn
  have he (x : Val a) (y : Val b) : bits (.pair a b) (x, y) ∘ (i.sumCongr j) =
      Sum.elim (bits a x ∘ i) (bits b y ∘ j) := by funext z; cases z <;> rfl
  convert G using 1
  funext x _
  change (∑ y : J → Bool, f (Sum.elim (bits a x ∘ i) y)) = ∑ p : Val a × Val b,
    ((if x = p.1 then 1 else 0) * 1) * f (bits (.pair a b) p ∘ (i.sumCongr j))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
  let e := (bits b).trans (j.symm.arrowCongr (Equiv.refl Bool))
  exact (e.sum_comp (fun y => f (Sum.elim (bits a x ∘ i) y))).symm

theorem sum_out {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) :=
  sum_aux (word (Fintype.card J)) (Fintype.equivOfCardEq (by simp)) h

end Unification.OmegaNetworks.Install.Weight
end

section
/-! # Running a finite family of circuits on shared input bits -/

namespace Unification.OmegaNetworks.Install.BNet

theorem finite_share {F I J C : Type} [Field F] [Fintype I] [Fintype J] [Fintype C]
    {m : ℕ} (f : C → (I → Bool) → J → Bool) (h : ∀ c, BNet F (f c) m) :
    BNet F (fun x (p : C × J) => f p.1 x p.2)
      (Fintype.card I + Fintype.card C * (5 * Fintype.card I + m)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ f : T → (I → Bool) → J → Bool, (∀ c, BNet F (f c) m) →
      BNet F (fun x (p : T × J) => f p.1 x p.2)
        (Fintype.card I + Fintype.card T * (5 * Fintype.card I + m)))
    ?_ ?_ ?_ C f h
  · intro A B _ e ih g hg
    let := Fintype.ofEquiv B e.symm
    have h' := (ih (g ∘ e) (fun c => hg (e c))).rename (.refl I) (e.prodCongr (.refl J))
    rw [Fintype.card_congr e] at h'
    convert h' using 1
    funext x ⟨b, j⟩
    simp
  · intro g _
    have h' : Depends (fun x (p : PEmpty × J) => g p.1 x p.2) 0 := fun p => p.1.elim
    simpa using h'.bnet F
  · intro A _ ih g hg
    have h' := (hg none).pair (ih (fun a => g (some a)) (fun a => hg (some a)))
    convert h'.rename (.refl I) optionProdEquiv.symm using 1
    · funext x ⟨a, j⟩
      cases a <;> rfl
    · rw [Fintype.card_option]
      ring

end Unification.OmegaNetworks.Install.BNet
end

section
/-!
# Assigning endpoint records to batches

Compute a bucket mask for each batch and look up the mask bit at
each endpoint's source. The batch is active if the mask is nonempty.
The lookup works for repeated source identifiers.
-/

namespace Unification.OmegaNetworks.Install

variable {I J : Type}

private def masked (x : Bus I J ⊕ I → Bool) : Records I J :=
  Sum.elim (fun i => x (.inl (.inl i)) && x (.inr i)) (fun z => x (.inl (.inr z)))

private theorem masked_local : Depends (masked (I := I) (J := J)) 2 := by
  classical
  rintro (i | z)
  · refine ⟨{.inl (.inl i), .inr i}, by simp, fun x y he => ?_⟩
    exact congrArg₂ Bool.and (he _ (by simp)) (he _ (by simp))
  · exact ⟨{.inl (.inr z)}, by simp, fun _ _ he => he _ (by simp)⟩

variable (F : Type) [Field F] {w r : ℕ} (ids : slots (word w) → Fin r)

private abbrev Port (w r : ℕ) := Bus (Idx w) (Fin r)

private def oneBatch (q j : ℕ) (x : Port w r → Bool) : Unit ⊕ Port w r → Bool :=
  Sum.elim (fun _ => decide (∃ i, bucket q j (x ∘ Sum.inl) i = true))
    (select (fun v => Control.decode w (v ∘ ids)) q j x)

private theorem oneBatch_net (q j : ℕ) :
    BNet F (oneBatch ids q j) (100000 * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have hb := Control.bucket_bnet F w q j
  have test := (hb.pull (Sum.inl : Idx w → Port w r)).comp (BNet.any F (Idx w))
  have both := hb.parallel (BNet.id F (Idx w × Fin r))
  have get := (Control.read_net F w).pull (Sum.map id (Prod.map id ids))
  have mask := (BNet.id F (Port w r)).pair (both.comp get)
  have mark := (masked_local (I := Idx w) (J := Fin r)).bnet F
  have all := test.pair (mask.comp mark)
  convert all.mono (n := 100000 * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, localCost]
    have hp := Nat.one_le_pow w 2 (by decide)
    ring_nf
    omega) using 1
  funext x z
  cases z with
  | inl b =>
    rw [Bool.eq_iff_iff]
    simp only [oneBatch, Sum.elim_inl, Function.comp_apply, decide_eq_true_eq]
    rfl
  | inr z => cases z <;> rfl

private theorem batches_net (q t : ℕ) :
    BNet F (batches (fun v => Control.decode w (v ∘ ids)) q t)
      (10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have k := BNet.share t (fun j => oneBatch ids q j.val) (fun j => oneBatch_net F ids q j.val)
  let layout : Idx t × (Unit ⊕ Port w r) ≃ Bus (Idx t) (Port w r) :=
    (Equiv.prodSumDistrib _ _ _).trans ((Equiv.prodUnique _ Unit).sumCongr (.refl _))
  have h := k.rename (.refl _) layout
  convert h.mono (n := 10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    omega) using 1
  funext x z
  cases z <;> rfl

theorem Plan.distribute_net (p : Plan) (F : Type) [Field F] :
    BNet F p.distribute (10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r)) := by
  have k := BNet.family p.g (fun _ => batches p.idOf p.q p.t)
    (fun _ => batches_net F p.ids p.q p.t)
  apply (k.rename (.refl _) p.layout).mono
  rw [pow_add]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Install
end

section
/-!
# Grouped transports before batching

The count and width of candidate groups may depend on the fixed
height ratio. The total width actually used must have a uniform bound.
-/

namespace Unification.OmegaNetworks.Install

structure Grid where
  g : ℕ
  b : ℕ
  r : ℕ
  orientation : Fin r
  ids : slots (word b) → Fin r
  disjoint : ∀ i, ids i ≠ orientation

namespace Grid

variable (p : Grid)

abbrev Ports := Idx p.g × Bus (Idx p.b) (Fin p.r)

def block (x : p.Ports → Bool) (i : Idx p.g) (j : Bus (Idx p.b) (Fin p.r)) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.r → Bool) : Idx p.b :=
  Control.decode p.b (v ∘ p.ids)

def Valid (n : ℕ) (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.orientation p.idOf (p.block x i)) ∧
    (∑ i, (marked (p.block x i)).card) ≤ n

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.orientation (p.block x i) then 1 else 0

def Open (F : Type) [Field F] (h v m n : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid n (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Grid

def Plan.grid (p : Plan) : Grid :=
  ⟨p.g, p.width, p.layer.r, p.layer.orientation, p.ids, p.disjoint⟩

/-- Configurable core transports in fixed groups, with endpoint
payloads padded to a common chunk length. -/
def GroupProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ B J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Grid) (m n : ℕ), (p.b : ℝ) ≤ τ * h ∧ B + 18 ≤ p.b ∧ p.g + p.b ≤ h + B ∧
        Y * (h : ℝ) ^ A ≤ p.r ∧ 1 + p.b ≤ p.r ∧ p.r ≤ h ^ A ∧
        (n : ℝ) * p.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m n

end Unification.OmegaNetworks.Install
end

section
/-!
# Sizing the installation

The slack in each group is one batch. Choosing its exponent below the
group height absorbs the excess candidate capacity. Rounding the total
installed width to a power of two costs a factor at most two.
-/

namespace Unification.OmegaNetworks.Install

private theorem round_up (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have hk : 2 ^ k < n := Nat.pow_lt_of_lt_clog (by omega)
    rw [pow_succ]
    omega

private theorem reserve (g q B h n : ℕ) (hh : g + q ≤ h) (hn : n ≤ 2 ^ (g + (q + 18 + B))) :
    ∃ o, 1 ≤ o ∧ o ≤ g + (B + 36) ∧
      (n + 2 ^ g * 2 ^ q) * 131072 ≤ 2 ^ o * 2 ^ q ∧
      2 ^ o * 2 ^ (q + 18) * 2 ≤ 2 ^ 37 * (n + 2 ^ h) := by
  let N := n + 2 ^ g * 2 ^ q
  let a := Nat.clog 2 N
  have hq : q ≤ a := by
    have h : 2 ^ q ≤ N := by
      apply le_trans _ (Nat.le_add_left ..)
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    simpa [a, Nat.clog_pow] using Nat.clog_mono_right 2 h
  have ha : a ≤ g + (q + 18 + B) + 1 := by
    apply Nat.clog_le_of_le_pow
    have hl : 2 ^ (g + q) ≤ 2 ^ (g + (q + 18 + B)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hl
    rw [pow_succ]
    omega
  let o := 17 + a - q
  have he : 2 ^ o * 2 ^ q = 2 ^ 17 * 2 ^ a := by rw [← pow_add, show o + q = 17 + a by omega, pow_add]
  refine ⟨o, by omega, by omega, ?_, ?_⟩
  · rw [he, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) N)
  · have hp : N ≤ n + 2 ^ h := by
      unfold N
      rw [← pow_add]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hh) _
    have hs := (round_up N (by unfold N; positivity)).trans (Nat.mul_le_mul_left 2 hp)
    calc
      2 ^ o * 2 ^ (q + 18) * 2 = (2 ^ o * 2 ^ q) * 2 ^ 18 * 2 := by rw [pow_add]; ring
      _ = 2 ^ 36 * 2 ^ a := by rw [he]; ring
      _ ≤ 2 ^ 36 * (2 * (n + 2 ^ h)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem Grid.plan_exists (G : Grid) (h B n : ℕ)
    (hb : B + 18 ≤ G.b) (hc : G.g + G.b ≤ h + B) (hr : 1 + G.b ≤ G.r)
    (hn : n ≤ 2 ^ (G.g + G.b)) :
    ∃ p : Plan, p.grid = G ∧ p.layer.l ≤ G.b ∧ G.r ≤ p.layer.u ∧
      p.layer.u ≤ 2 * G.r ∧ p.g + p.t ≤ G.g + B + 36 ∧
      (n + 2 ^ G.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q ∧
      2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * G.r := by
  obtain ⟨g, b, r, orientation, ids, disjoint⟩ := G
  change B + 18 ≤ b at hb
  change g + b ≤ h + B at hc
  change 1 + b ≤ r at hr
  obtain ⟨q, hq⟩ : ∃ q, b = q + 18 + B := ⟨b - B - 18, by omega⟩
  subst b
  obtain ⟨o, ho, ht, hcap, hcost⟩ := reserve g q B h n (by omega) hn
  let l : Layer := ⟨q + 18, 2 * r, o, g + (B + 36) - o, B, r, orientation, by omega, ho, by omega⟩
  have he : o + (g + (B + 36) - o) = g + (B + 36) := by omega
  let f : Idx g × Idx (B + 36) ≃ Idx (o + (g + (B + 36) - o)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, he, pow_add])
  let p : Plan := ⟨l, g, B + 36, q, f, by change q + 18 + B ≤ B + 36 + q; omega,
    le_rfl, ids, disjoint⟩
  refine ⟨p, rfl, Nat.le_add_right .., ?_, le_rfl, ?_, hcap, ?_⟩
  · change r ≤ 2 * r
    omega
  · exact (Nat.add_assoc g B 36).ge
  · change 2 ^ o * 2 ^ (q + 18) * (2 * r) ≤ 2 ^ 37 * (n + 2 ^ h) * r
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right r hcost

end Unification.OmegaNetworks.Install
end

section
/-! # Converting bounded groups into candidate batches -/

namespace Unification.OmegaNetworks.Install

variable {F : Type} [Field F] {h v m n : ℕ}

theorem Grid.Open.trim {G : Grid} (ho : G.Open F h v m n) :
    G.Open F h v m (min n (2 ^ (G.g + G.b))) := by
  obtain ⟨b, e, f, hf, hx, he⟩ := ho
  refine ⟨b, e, f, hf, fun x y hy => ?_, he⟩
  obtain ⟨ha, hb⟩ := hx x y hy
  refine ⟨ha, le_min hb ?_⟩
  trans ∑ _ : Idx G.g, 2 ^ G.b
  · exact Finset.sum_le_sum (fun _ _ => (Finset.card_le_card (Finset.subset_univ _)).trans_eq
      (Finset.card_fin _))
  · simp [pow_add]

theorem Plan.compile (p : Plan) (ho : p.grid.Open F h v m n)
    (hc : (n + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q) :
    ∃ m' ≤ m + 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r),
      p.layer.Open F h v m' := by
  obtain ⟨b, e, f, hf, hv, hs⟩ := ho
  have hw (x y) (hne : f x y ≠ 0) : p.Valid (bits b y ∘ e) := by
    obtain ⟨ha, hb⟩ := hv x y hne
    exact ⟨ha, (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb _)).trans hc⟩
  obtain ⟨t, ht, c, i, g, hg, hw, he⟩ := push hf e (p.distribute_net F)
    p.layer.Valid (p.close F) (p.layer.close F) (fun x y hy => p.distributed F _ (hw x y hy))
  exact ⟨t, ht, c, i, g, hg, hw, fun x => (hs x).trans (he x)⟩

end Unification.OmegaNetworks.Install
end

section
/-!
# Cost of distributing the transports

The distribution cost can depend on the excess capacity `B`, which
is fixed before the height tends to infinity. The coefficient in the
bound on installed payload is independent of `B`.
-/

namespace Unification.OmegaNetworks.Install

private theorem Plan.capacity (p : Plan) : p.layer.o + p.layer.c = p.g + p.t := by
  have he := Fintype.card_congr p.partition
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he.symm

private theorem Plan.expense (p : Plan) {h B A : ℕ} (hh : B + 36 ≤ h) (ha : 4 ≤ A)
    (hg : p.g + p.width ≤ h + B) (ht : p.g + p.t ≤ p.g + B + 36)
    (hu : p.layer.u ≤ 2 * p.layer.r) (hr : p.layer.r ≤ h ^ A) :
    10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r) + p.layer.work ≤
      1000000000 * 2 ^ (2 * B + 36) * 2 ^ h * h ^ A := by
  have scale : 2 ^ (p.g + p.t) * 2 ^ p.width ≤ 2 ^ (2 * B + 36) * 2 ^ h := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : h ≤ h ^ A := Nat.le_pow (by omega)
  have fourth : (1 + p.width) ^ 4 ≤ 81 * h ^ A := calc
    (1 + p.width) ^ 4 ≤ (3 * h) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = 81 * h ^ 4 := by ring
    _ ≤ 81 * h ^ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)
  have overhead : (1 + p.width) ^ 4 + p.layer.r ≤ 82 * h ^ A := by omega
  have inner : 1 + p.layer.o + p.layer.c + 2 ^ p.width * (1 + p.width + p.layer.u) ≤
      2 ^ p.width * (10 * h ^ A) := by
    have cap := p.capacity
    calc
      _ ≤ 2 ^ p.width * (1 + p.layer.o + p.layer.c) + 2 ^ p.width * (1 + p.width + p.layer.u) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
      _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : p.layer.work ≤ 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) := by
    unfold Layer.work
    rw [p.capacity, Nat.add_assoc 1 p.layer.l, mul_assoc]
    exact Nat.mul_le_mul_left _ inner
  calc
    _ ≤ 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * (82 * h ^ A) + 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ overhead) hw
    _ = 820000010 * (2 ^ (p.g + p.t) * 2 ^ p.width) * h ^ A := by ring
    _ ≤ 1000000000 * (2 ^ (2 * B + 36) * 2 ^ h) * h ^ A :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) scale)
    _ = _ := by ring

private theorem Plan.installed (p : Plan) {n h A : ℕ} {C : ℝ}
    (hr : p.layer.r ≤ h ^ A)
    (hn : (n : ℝ) * p.layer.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A)
    (hc : 2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * p.layer.r) :
    (2 : ℝ) ^ p.layer.o * (2 : ℝ) ^ p.layer.l * p.layer.u ≤ (2 ^ 37 * (C + 1)) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by
  have hv : (p.layer.r : ℝ) ≤ (h : ℝ) ^ A := by exact_mod_cast hr
  calc
    _ ≤ (2 : ℝ) ^ 37 * (n + (2 : ℝ) ^ h) * p.layer.r := by exact_mod_cast hc
    _ = (2 : ℝ) ^ 37 * (n * p.layer.r + (2 : ℝ) ^ h * p.layer.r) := by ring
    _ ≤ (2 : ℝ) ^ 37 * (C * (2 : ℝ) ^ h * (h : ℝ) ^ A + (2 : ℝ) ^ h * (h : ℝ) ^ A) := by gcongr
    _ = _ := by ring

private theorem absorb {s h A m D : ℕ} {ζ : ℝ} (hh : 0 < h)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2))
    (hD : (↑(D + 2) : ℝ) ≤ (h : ℝ) ^ (ζ / 2)) (hcost : s ≤ m + D * 2 ^ h * h ^ A) :
    (s : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
  have hd : (D : ℝ) + 2 ≤ (h : ℝ) ^ (ζ / 2) := by simpa using hD
  have hsquared : (h : ℝ) ^ (ζ / 2) + D ≤ (h : ℝ) ^ ζ := by
    have he : (h : ℝ) ^ ζ = (h : ℝ) ^ (ζ / 2) * (h : ℝ) ^ (ζ / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hh), add_halves]
    rw [he]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  calc
    (s : ℝ) ≤ m + (D : ℝ) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by exact_mod_cast hcost
    _ ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * ((h : ℝ) ^ (ζ / 2) + D) := by linarith only [hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquared (by positivity)

theorem open_of_groups {F : Type} [Field F] (hg : GroupProtocol F) : OpenProtocol F := by
  obtain ⟨C, hC, H⟩ := hg
  refine ⟨2 ^ 37 * (C + 1), by linarith, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, B, J, hJ⟩ := H τ hτ
  refine ⟨Y, hY, J + 4, fun A hA ζ hζ => ?_⟩
  let D := 1000000000 * 2 ^ (2 * B + 36)
  have grow := (tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hJ A (by omega) _ (half_pos hζ), grow.eventually_ge_atTop (D + 2 : ℕ),
    Filter.eventually_ge_atTop (B + 36)] with h Hh hD hh
  obtain ⟨G, m, n, hl, hb, hcap, hwidth, hr, hr', hn, hm, ho⟩ := Hh
  obtain ⟨p, rfl, hle, hu, hu', hpt, hp, hv⟩ :=
    G.plan_exists h B (min n (2 ^ (G.g + G.b))) hb hcap hr (min_le_right ..)
  obtain ⟨s, hs, hs'⟩ := p.compile ho.trim hp
  refine ⟨p.layer, s, le_trans (by exact_mod_cast hle) hl,
    hwidth.trans (by exact_mod_cast hu), ?_, ?_, hs'⟩
  · apply p.installed hr' hn
    exact hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)))
  · have hcost : s + p.layer.work ≤ m + D * 2 ^ h * h ^ A := by
      have he := p.expense hh (by omega : 4 ≤ A) hcap hpt hu' hr'
      exact (Nat.add_le_add_right hs _).trans ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left he m))
    exact absorb (by omega) hm hD hcost

end Unification.OmegaNetworks.Install
end
