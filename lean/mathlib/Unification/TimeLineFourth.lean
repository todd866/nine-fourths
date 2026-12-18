import Unification.TimeLineHull
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The fourth moment of the prime reading

For fixed `P` and `n = π(P)`, the time average of `S_P(t)^4` tends to `3(n/2)² − 3n/8`,
where `S_P(t)` is the sum of `cos(t log p)` over primes `p ≤ P`. When `n ≥ 1`, the ratio of
the fourth time average to the square of the second time average tends to `3 − 3/(2n)`.
For `c > 0` and `δ > 0`, the fraction of time with `|S_P(t)| > c√n` is eventually at most
`3/(4c⁴) + δ`. For `n ≥ 1`, retaining the finite fourth moment improves this bound by `3/(8c⁴n)`.
-/

namespace Unification.TimeLineFourth

open Unification.TimeLineHull
open scoped BigOperators
open MeasureTheory intervalIntegral Filter Finset Fintype
open Complex

noncomputable section

open Classical

/-- **DEFINITION**. The signed frequency of four clocks: `∑ σᵢ log vᵢ`. -/
def fourFreq (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) : ℝ :=
  ∑ i : Fin 4, (signZ (σ i) : ℝ) * Real.log (v i)

/-- **DEFINITION**. The reference balanced pattern `++--`. -/
def refSign (i : Fin 4) : Bool := decide (i.val < 2)

/-- **DEFINITION**. The number of plus signs in a pattern. -/
def plusCard (σ : Fin 4 → Bool) : ℕ :=
  (univ.filter (fun i => σ i = true)).card

/-- **DEFINITION**. The six balanced patterns, one for each pair of plus signs:
`++--`, `+-+-`, `+--+`, `-++-`, `-+-+`, `--++`. -/
def sixBalanced (k : Fin 6) : Fin 4 → Bool :=
  match k.val with
  | 0 => fun i => decide (i.val = 0 ∨ i.val = 1)
  | 1 => fun i => decide (i.val = 0 ∨ i.val = 2)
  | 2 => fun i => decide (i.val = 0 ∨ i.val = 3)
  | 3 => fun i => decide (i.val = 1 ∨ i.val = 2)
  | 4 => fun i => decide (i.val = 1 ∨ i.val = 3)
  | _ => fun i => decide (i.val = 2 ∨ i.val = 3)

/-- **DEFINITION**. Patterns with exactly two plus signs. -/
def balancedSigns : Finset (Fin 4 → Bool) :=
  univ.filter (fun σ => plusCard σ = 2)

lemma plusCard_refSign : plusCard refSign = 2 := by decide

lemma six_are_balanced : ∀ k : Fin 6, plusCard (sixBalanced k) = 2 := by decide

lemma sixBalanced_injective : Function.Injective sixBalanced := by decide

lemma balancedSigns_card : balancedSigns.card = 6 := by decide

lemma plusCard_eq_two_iff_six (σ : Fin 4 → Bool) :
    plusCard σ = 2 ↔ ∃ k : Fin 6, sixBalanced k = σ := by
  revert σ
  decide

/-- The quadruple with coordinates `(a, b, c, d)`. -/
def ofQuad (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

lemma ofQuad_zero (a b c d : ℕ) : ofQuad a b c d 0 = a := by simp [ofQuad]
lemma ofQuad_one (a b c d : ℕ) : ofQuad a b c d 1 = b := by simp [ofQuad]
lemma ofQuad_two (a b c d : ℕ) : ofQuad a b c d 2 = c := by simp [ofQuad]
lemma ofQuad_three (a b c d : ℕ) : ofQuad a b c d 3 = d := by simp [ofQuad]

lemma refSign_vals :
    refSign 0 = true ∧ refSign 1 = true ∧ refSign 2 = false ∧ refSign 3 = false := by
  decide

lemma fourFreq_refSign_eq (v : Fin 4 → ℕ) :
    fourFreq v refSign =
      Real.log (v 0) + Real.log (v 1) - Real.log (v 2) - Real.log (v 3) := by
  have h0 : signZ (refSign 0) = 1 := by decide
  have h1 : signZ (refSign 1) = 1 := by decide
  have h2 : signZ (refSign 2) = -1 := by decide
  have h3 : signZ (refSign 3) = -1 := by decide
  simp only [fourFreq, Fin.sum_univ_four, h0, h1, h2, h3, Int.cast_one, Int.cast_neg]
  ring

lemma fourFreq_refSign_eq_zero_iff (v : Fin 4 → ℕ) (hv : ∀ i, (v i).Prime) :
    fourFreq v refSign = 0 ↔
      (v 0 = v 2 ∧ v 1 = v 3) ∨ (v 0 = v 3 ∧ v 1 = v 2) := by
  rw [fourFreq_refSign_eq]
  exact pairedLog_eq_zero_iff (hv 0) (hv 1) (hv 2) (hv 3)

/-- Permute the four indices so that a balanced pattern becomes `++--`. -/
lemma exists_refSign_equiv (σ : Fin 4 → Bool) (hσ : plusCard σ = 2) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, σ (e i) = refSign i := by
  let pos : Finset (Fin 4) := univ.filter fun i => σ i = true
  let neg : Finset (Fin 4) := univ.filter fun i => σ i = false
  have hpos : pos.card = 2 := by simpa [plusCard, pos] using hσ
  have hdisj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [pos, neg, mem_filter, mem_univ, true_and] at hi hj
    cases hσi : σ i <;> simp [hσi] at hi hj
  have hcover : pos ∪ neg = univ := by
    ext i
    simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and]
    cases σ i <;> simp
  have hneg : neg.card = 2 := by
    have hcard := card_union_of_disjoint hdisj
    rw [hcover, card_univ, Fintype.card_fin, hpos] at hcard
    omega
  obtain ⟨a, b, hab, hposEq⟩ := card_eq_two.mp hpos
  obtain ⟨c, d, hcd, hnegEq⟩ := card_eq_two.mp hneg
  have ha : σ a = true := by
    have : a ∈ pos := by simp [hposEq]
    simpa [pos, mem_filter] using this
  have hb : σ b = true := by
    have : b ∈ pos := by simp [hposEq]
    simpa [pos, mem_filter] using this
  have hc : σ c = false := by
    have : c ∈ neg := by simp [hnegEq]
    simpa [neg, mem_filter] using this
  have hd : σ d = false := by
    have : d ∈ neg := by simp [hnegEq]
    simpa [neg, mem_filter] using this
  have hac : a ≠ c := by
    intro h
    have ha_pos : a ∈ pos := by simp [hposEq]
    have ha_neg : a ∈ neg := by simpa [h] using (show c ∈ neg by simp [hnegEq])
    exact disjoint_left.mp hdisj ha_pos ha_neg
  have had : a ≠ d := by
    intro h
    have ha_pos : a ∈ pos := by simp [hposEq]
    have ha_neg : a ∈ neg := by simpa [h] using (show d ∈ neg by simp [hnegEq])
    exact disjoint_left.mp hdisj ha_pos ha_neg
  have hbc : b ≠ c := by
    intro h
    have hb_pos : b ∈ pos := by simp [hposEq]
    have hb_neg : b ∈ neg := by simpa [h] using (show c ∈ neg by simp [hnegEq])
    exact disjoint_left.mp hdisj hb_pos hb_neg
  have hbd : b ≠ d := by
    intro h
    have hb_pos : b ∈ pos := by simp [hposEq]
    have hb_neg : b ∈ neg := by simpa [h] using (show d ∈ neg by simp [hnegEq])
    exact disjoint_left.mp hdisj hb_pos hb_neg
  let f : Fin 4 → Fin 4 := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij hab.symm
    · rfl
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij hac.symm
    · exact absurd hij hbc.symm
    · rfl
    · exact absurd hij hcd
    · exact absurd hij had.symm
    · exact absurd hij hbd.symm
    · exact absurd hij hcd.symm
    · rfl
  let e := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨e, ?_⟩
  intro i
  fin_cases i <;> simp [e, f, Equiv.ofBijective_apply, refSign_vals, ha, hb, hc, hd]

lemma fourFreq_permute (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) (e : Fin 4 ≃ Fin 4)
    (he : ∀ i, σ (e i) = refSign i) :
    fourFreq v σ = fourFreq (fun i => v (e i)) refSign := by
  simp only [fourFreq]
  rw [← Equiv.sum_comp e (fun i => (signZ (σ i) : ℝ) * Real.log (v i))]
  refine Fintype.sum_congr _ _ ?_
  intro i
  simp [he i]

/-- Reindex a quadruple of clocks by permuting coordinates. -/
def coordPerm (e : Fin 4 ≃ Fin 4) : (Fin 4 → ℕ) ≃ (Fin 4 → ℕ) :=
  Equiv.arrowCongr e.symm (Equiv.refl ℕ)

lemma coordPerm_apply (e : Fin 4 ≃ Fin 4) (v : Fin 4 → ℕ) (i : Fin 4) :
    coordPerm e v i = v (e i) := by
  simp [coordPerm, Equiv.arrowCongr_apply]

lemma sum_unique_quad (s : Finset ℕ) (a b c d : ℕ) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d then (1 : ℝ) else 0) =
      if a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s then 1 else 0 := by
  let v0 := ofQuad a b c d
  by_cases hmem : a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s
  · have hv : v0 ∈ piFinset (fun _ : Fin 4 => s) := by
      rw [mem_piFinset]
      intro i
      fin_cases i <;> simp [v0, ofQuad_zero, ofQuad_one, ofQuad_two, ofQuad_three, hmem]
    rw [sum_eq_single_of_mem v0 hv]
    · rw [ite_eq_left hmem]
      simp [v0, ofQuad_zero, ofQuad_one, ofQuad_two, ofQuad_three]
    · intro v _hv hvne
      have hne : ¬ (v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d) := by
        intro h
        apply hvne
        funext i
        fin_cases i <;> simp [v0, ofQuad_zero, ofQuad_one, ofQuad_two, ofQuad_three, h]
      simp [hne]
  · rw [ite_eq_right hmem]
    apply Finset.sum_eq_zero
    intro v hv
    have hnot : ¬ (v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d) := by
      intro h
      apply hmem
      have hv' := mem_piFinset.mp hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [h.1] using hv' 0
      · simpa [h.2.1] using hv' 1
      · simpa [h.2.2.1] using hv' 2
      · simpa [h.2.2.2] using hv' 3
    simp [hnot]

lemma expand_direct (s : Finset ℕ) {v : Fin 4 → ℕ} (hv0 : v 0 ∈ s) (hv1 : v 1 ∈ s) :
    (if v 0 = v 2 ∧ v 1 = v 3 then (1 : ℝ) else 0) =
      ∑ a ∈ s, ∑ b ∈ s,
        if v 0 = a ∧ v 1 = b ∧ v 2 = a ∧ v 3 = b then 1 else 0 := by
  have hrewrite (a b : ℕ) :
      (if v 0 = a ∧ v 1 = b ∧ v 2 = a ∧ v 3 = b then (1 : ℝ) else 0) =
        if a = v 0 then if b = v 1 then if v 2 = v 0 ∧ v 3 = v 1 then 1 else 0 else 0 else 0 := by
    by_cases ha : a = v 0
    · subst ha
      by_cases hb : b = v 1
      · subst hb
        simp
      · simp [hb, show v 1 ≠ b from fun h => hb h.symm]
    · simp [ha, show ¬ v 0 = a from fun h => ha h.symm]
  have hinner (a : ℕ) :
      (∑ b ∈ s, if a = v 0 then if b = v 1 then if v 2 = v 0 ∧ v 3 = v 1 then (1 : ℝ) else 0
          else 0 else 0) =
        if a = v 0 then ∑ b ∈ s, if b = v 1 then if v 2 = v 0 ∧ v 3 = v 1 then 1 else 0 else 0
          else 0 := by
    by_cases ha : a = v 0 <;> simp [ha]
  simp_rw [hrewrite, hinner]
  rw [Finset.sum_ite_eq', ite_eq_left hv0, Finset.sum_ite_eq', ite_eq_left hv1]
  simp [eq_comm, and_comm, and_left_comm, and_assoc]

lemma expand_cross (s : Finset ℕ) {v : Fin 4 → ℕ} (hv0 : v 0 ∈ s) (hv1 : v 1 ∈ s) :
    (if v 0 = v 3 ∧ v 1 = v 2 then (1 : ℝ) else 0) =
      ∑ a ∈ s, ∑ b ∈ s,
        if v 0 = a ∧ v 1 = b ∧ v 2 = b ∧ v 3 = a then 1 else 0 := by
  have hrewrite (a b : ℕ) :
      (if v 0 = a ∧ v 1 = b ∧ v 2 = b ∧ v 3 = a then (1 : ℝ) else 0) =
        if a = v 0 then if b = v 1 then if v 2 = v 1 ∧ v 3 = v 0 then 1 else 0 else 0 else 0 := by
    by_cases ha : a = v 0
    · subst ha
      by_cases hb : b = v 1
      · subst hb
        simp
      · simp [hb, show v 1 ≠ b from fun h => hb h.symm]
    · simp [ha, show ¬ v 0 = a from fun h => ha h.symm]
  have hinner (a : ℕ) :
      (∑ b ∈ s, if a = v 0 then if b = v 1 then if v 2 = v 1 ∧ v 3 = v 0 then (1 : ℝ) else 0
          else 0 else 0) =
        if a = v 0 then ∑ b ∈ s, if b = v 1 then if v 2 = v 1 ∧ v 3 = v 0 then 1 else 0 else 0
          else 0 := by
    by_cases ha : a = v 0 <;> simp [ha]
  simp_rw [hrewrite, hinner]
  rw [Finset.sum_ite_eq', ite_eq_left hv0, Finset.sum_ite_eq', ite_eq_left hv1]
  simp [eq_comm, and_comm, and_left_comm, and_assoc]

lemma expand_equal (s : Finset ℕ) {v : Fin 4 → ℕ} (hv0 : v 0 ∈ s) :
    (if v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 then (1 : ℝ) else 0) =
      ∑ a ∈ s, if v 0 = a ∧ v 1 = a ∧ v 2 = a ∧ v 3 = a then 1 else 0 := by
  have hrewrite (a : ℕ) :
      (if v 0 = a ∧ v 1 = a ∧ v 2 = a ∧ v 3 = a then (1 : ℝ) else 0) =
        if a = v 0 then if v 1 = v 0 ∧ v 2 = v 0 ∧ v 3 = v 0 then 1 else 0 else 0 := by
    by_cases ha : a = v 0
    · subst ha
      simp
    · simp [ha, show ¬ v 0 = a from fun h => ha h.symm]
  simp_rw [hrewrite]
  rw [Finset.sum_ite_eq', ite_eq_left hv0]
  simp [eq_comm, and_comm, and_left_comm, and_assoc]

lemma count_direct (s : Finset ℕ) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if v 0 = v 2 ∧ v 1 = v 3 then (1 : ℝ) else 0) = (s.card : ℝ) * s.card := by
  have hpt : ∀ v ∈ piFinset (fun _ : Fin 4 => s),
      (if v 0 = v 2 ∧ v 1 = v 3 then (1 : ℝ) else 0) =
        ∑ a ∈ s, ∑ b ∈ s, if v 0 = a ∧ v 1 = b ∧ v 2 = a ∧ v 3 = b then 1 else 0 := by
    intro v hv
    exact expand_direct s (mem_piFinset.mp hv 0) (mem_piFinset.mp hv 1)
  rw [sum_congr rfl hpt, sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  trans ∑ a ∈ s, ∑ b ∈ s, (1 : ℝ)
  · refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [sum_unique_quad, ite_eq_left ⟨ha, hb, ha, hb⟩]
  · simp [sum_const, nsmul_eq_mul]

lemma count_cross (s : Finset ℕ) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if v 0 = v 3 ∧ v 1 = v 2 then (1 : ℝ) else 0) = (s.card : ℝ) * s.card := by
  have hpt : ∀ v ∈ piFinset (fun _ : Fin 4 => s),
      (if v 0 = v 3 ∧ v 1 = v 2 then (1 : ℝ) else 0) =
        ∑ a ∈ s, ∑ b ∈ s, if v 0 = a ∧ v 1 = b ∧ v 2 = b ∧ v 3 = a then 1 else 0 := by
    intro v hv
    exact expand_cross s (mem_piFinset.mp hv 0) (mem_piFinset.mp hv 1)
  rw [sum_congr rfl hpt, sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  trans ∑ a ∈ s, ∑ b ∈ s, (1 : ℝ)
  · refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [sum_unique_quad, ite_eq_left ⟨ha, hb, hb, ha⟩]
  · simp [sum_const, nsmul_eq_mul]

lemma both_match_iff (v : Fin 4 → ℕ) :
    ((v 0 = v 2 ∧ v 1 = v 3) ∧ (v 0 = v 3 ∧ v 1 = v 2)) ↔
      (v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3) := by
  constructor
  · rintro ⟨⟨h02, h13⟩, h03, _h12⟩
    exact ⟨h03.trans h13.symm, h02, h03⟩
  · rintro ⟨h01, h02, h03⟩
    exact ⟨⟨h02, h01.symm.trans h03⟩, h03, h01.symm.trans h02⟩

lemma count_equal (s : Finset ℕ) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 then (1 : ℝ) else 0) = (s.card : ℝ) := by
  have hpt : ∀ v ∈ piFinset (fun _ : Fin 4 => s),
      (if v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 then (1 : ℝ) else 0) =
        ∑ a ∈ s, if v 0 = a ∧ v 1 = a ∧ v 2 = a ∧ v 3 = a then 1 else 0 := by
    intro v hv
    exact expand_equal s (mem_piFinset.mp hv 0)
  rw [sum_congr rfl hpt, sum_comm]
  trans ∑ a ∈ s, (1 : ℝ)
  · refine sum_congr rfl fun a ha => ?_
    rw [sum_unique_quad, ite_eq_left ⟨ha, ha, ha, ha⟩]
  · simp [sum_const, nsmul_eq_mul]

/-- For a finite set `s`, exactly `2 * s.card ^ 2 - s.card` ordered quadruples in `s`
satisfy at least one of the two pairing conditions. -/
lemma paired_count (s : Finset ℕ) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if (v 0 = v 2 ∧ v 1 = v 3) ∨ (v 0 = v 3 ∧ v 1 = v 2) then (1 : ℝ) else 0) =
      2 * (s.card : ℝ) ^ 2 - s.card := by
  have hor (v : Fin 4 → ℕ) :
      (if (v 0 = v 2 ∧ v 1 = v 3) ∨ (v 0 = v 3 ∧ v 1 = v 2) then (1 : ℝ) else 0) =
        (if v 0 = v 2 ∧ v 1 = v 3 then 1 else 0) +
        (if v 0 = v 3 ∧ v 1 = v 2 then 1 else 0) -
        (if (v 0 = v 2 ∧ v 1 = v 3) ∧ (v 0 = v 3 ∧ v 1 = v 2) then 1 else 0) := by
    by_cases h1 : v 0 = v 2 ∧ v 1 = v 3 <;> by_cases h2 : v 0 = v 3 ∧ v 1 = v 2 <;> simp [h1, h2]
  have hboth (v : Fin 4 → ℕ) :
      (if (v 0 = v 2 ∧ v 1 = v 3) ∧ (v 0 = v 3 ∧ v 1 = v 2) then (1 : ℝ) else 0) =
        if v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3 then 1 else 0 := by
    have hiff := both_match_iff v
    by_cases h : (v 0 = v 2 ∧ v 1 = v 3) ∧ (v 0 = v 3 ∧ v 1 = v 2)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · have h' : ¬ (v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3) := fun hh => h (hiff.mpr hh)
      simp [h, h']
  simp_rw [hor, hboth, sum_sub_distrib, sum_add_distrib, count_direct, count_cross, count_equal]
  ring

lemma zeroFreq_ref_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if fourFreq v refSign = 0 then (1 : ℝ) else 0) =
      2 * (s.card : ℝ) ^ 2 - s.card := by
  have hcong : ∀ v ∈ piFinset (fun _ : Fin 4 => s),
      (if fourFreq v refSign = 0 then (1 : ℝ) else 0) =
        if (v 0 = v 2 ∧ v 1 = v 3) ∨ (v 0 = v 3 ∧ v 1 = v 2) then 1 else 0 := by
    intro v hv
    have hv' : ∀ i, (v i).Prime := fun i => hs _ (mem_piFinset.mp hv i)
    simp [fourFreq_refSign_eq_zero_iff v hv']
  rw [sum_congr rfl hcong]
  exact paired_count s

lemma zeroFreq_balanced (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (σ : Fin 4 → Bool)
    (hσ : plusCard σ = 2) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if fourFreq v σ = 0 then (1 : ℝ) else 0) =
      2 * (s.card : ℝ) ^ 2 - s.card := by
  obtain ⟨e, he⟩ := exists_refSign_equiv σ hσ
  have hst : ∀ v, v ∈ piFinset (fun _ : Fin 4 => s) ↔
      coordPerm e v ∈ piFinset (fun _ : Fin 4 => s) := by
    intro v
    simp only [mem_piFinset, coordPerm_apply]
    constructor
    · intro h i
      exact h (e i)
    · intro h i
      simpa [Equiv.symm_apply_apply] using h (e.symm i)
  have hfg : ∀ v ∈ piFinset (fun _ : Fin 4 => s),
      (if fourFreq v σ = 0 then (1 : ℝ) else 0) =
        if fourFreq (coordPerm e v) refSign = 0 then 1 else 0 := by
    intro v _hv
    have hfreq : fourFreq v σ = fourFreq (fun i => v (e i)) refSign :=
      fourFreq_permute v σ e he
    have hcoord : coordPerm e v = fun i => v (e i) := by
      funext i
      simp [coordPerm_apply]
    simp [hfreq, hcoord]
  rw [Finset.sum_equiv (coordPerm e) hst
    (g := fun w => if fourFreq w refSign = 0 then (1 : ℝ) else 0) hfg]
  exact zeroFreq_ref_count s hs

lemma zeroFreq_unbalanced (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (σ : Fin 4 → Bool)
    (hσ : plusCard σ ≠ 2) :
    (∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if fourFreq v σ = 0 then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  have hv' : ∀ i, (v i).Prime := fun i => hs _ (mem_piFinset.mp hv i)
  have hne : fourFreq v σ ≠ 0 :=
    fourLog_ne_zero_of_card_ne_two v hv' σ (by simpa [plusCard] using hσ)
  simp [hne]

/-- For a finite set of primes `s`, the total count of resonant quadruples across all sign patterns
is `6 * (2 * s.card ^ 2 - s.card)`. By `zeroFreq_balanced`, each of the six balanced patterns
contributes `2 * s.card ^ 2 - s.card`. -/
lemma zeroFreq_total (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ σ : Fin 4 → Bool, ∑ v ∈ piFinset (fun _ : Fin 4 => s),
      if fourFreq v σ = 0 then (1 : ℝ) else 0) =
      6 * (2 * (s.card : ℝ) ^ 2 - s.card) := by
  let f (σ : Fin 4 → Bool) : ℝ :=
    ∑ v ∈ piFinset (fun _ : Fin 4 => s), if fourFreq v σ = 0 then 1 else 0
  have hsplit := sum_filter_add_sum_filter_not univ (fun σ : Fin 4 → Bool => plusCard σ = 2) f
  have hunbal : ∑ σ ∈ univ.filter (fun σ => ¬ plusCard σ = 2), f σ = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    have hne : plusCard σ ≠ 2 := by simpa using hσ
    simpa [f] using zeroFreq_unbalanced s hs σ hne
  have hbal : ∑ σ ∈ univ.filter (fun σ => plusCard σ = 2), f σ =
      6 * (2 * (s.card : ℝ) ^ 2 - s.card) := by
    have hterm : ∀ σ ∈ univ.filter (fun σ => plusCard σ = 2),
        f σ = 2 * (s.card : ℝ) ^ 2 - s.card := by
      intro σ hσ
      have hplus : plusCard σ = 2 := by simpa using hσ
      simpa [f] using zeroFreq_balanced s hs σ hplus
    rw [sum_congr rfl hterm, sum_const]
    have hcard : (univ.filter (fun σ : Fin 4 → Bool => plusCard σ = 2)).card = 6 := by
      simpa [balancedSigns] using balancedSigns_card
    rw [hcard]
    simp [nsmul_eq_mul]
  have hall : ∑ σ, f σ = 6 * (2 * (s.card : ℝ) ^ 2 - s.card) := by
    rw [← hsplit, hunbal, add_zero]
    exact hbal
  simpa [f] using hall

lemma moment_algebra (n : ℝ) :
    (6 * (2 * n ^ 2 - n)) / 16 = 3 * (n / 2) ^ 2 - (3 / 8) * n := by
  ring

lemma cos_as_exp (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (exp (I * θ) + exp (-(I * θ))) / 2 := by
  rw [ofReal_cos, cos]
  refine congrArg (fun z => z / 2) ?_
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · congr 1
    ring
  · congr 1
    ring

lemma prod_cos_exp (θ : Fin 4 → ℝ) :
    (∏ i : Fin 4, (Real.cos (θ i) : ℂ)) =
      ∑ σ : Fin 4 → Bool,
        (16 : ℂ)⁻¹ * exp (I * ∑ i : Fin 4, (signZ (σ i) : ℝ) * θ i) := by
  let term (i : Fin 4) (b : Bool) : ℂ :=
    if b then exp (I * θ i) else exp (-(I * θ i))
  have hdiv (i : Fin 4) :
      (exp (I * θ i) + exp (-(I * θ i))) / 2 =
        (exp (I * θ i) + exp (-(I * θ i))) * (2 : ℂ)⁻¹ := by
    ring
  have hbool (z w : ℂ) : z + w = ∑ b : Bool, if b then z else w := by
    have hpair : (univ : Finset Bool) = ({false, true} : Finset Bool) := by
      ext b
      cases b <;> simp
    rw [hpair, sum_pair (by decide : (false : Bool) ≠ true)]
    simp
    ring
  simp_rw [cos_as_exp, hdiv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h16 : ((2 : ℂ)⁻¹) ^ 4 = (16 : ℂ)⁻¹ := by norm_num
  rw [h16]
  have hsplit (i : Fin 4) :
      exp (I * θ i) + exp (-(I * θ i)) = ∑ b : Bool, term i b := by
    simpa [term] using hbool (exp (I * θ i)) (exp (-(I * θ i)))
  simp_rw [hsplit, prod_univ_sum, piFinset_univ]
  rw [mul_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  refine congrArg (fun z => (16 : ℂ)⁻¹ * z) ?_
  have hterm (i : Fin 4) :
      term i (σ i) = exp ((signZ (σ i) : ℂ) * (I * θ i)) := by
    cases hσ : σ i <;> simp [term, signZ, hσ, neg_mul]
  simp_rw [hterm, ← exp_sum]
  congr 1
  have hfactor (i : Fin 4) :
      (signZ (σ i) : ℂ) * (I * (θ i : ℂ)) =
        I * (((signZ (σ i) : ℝ) * θ i : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [hfactor, ← Finset.mul_sum, ← ofReal_sum]

lemma phase_mul (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) (t : ℝ) :
    (∑ i : Fin 4, (signZ (σ i) : ℝ) * (t * Real.log (v i))) = fourFreq v σ * t := by
  rw [fourFreq, mul_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma reading_four_exp (P : ℕ) (t : ℝ) :
    (primeReading P t : ℂ) ^ 4 =
      ∑ v ∈ piFinset (fun _ : Fin 4 => primeClocks P),
        ∑ σ : Fin 4 → Bool,
          (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t)) := by
  rw [primeReading]
  have hbase : ((∑ p ∈ primeClocks P, Real.cos (t * Real.log p) : ℝ) : ℂ) =
      ∑ p ∈ primeClocks P, (Real.cos (t * Real.log p) : ℂ) :=
    ofReal_sum _ _
  rw [hbase, sum_pow']
  simp_rw [prod_cos_exp, phase_mul, ofReal_mul]

lemma timeAvg_const_mul (c : ℂ) (f : ℝ → ℂ) (T : ℝ) :
    timeAvg (fun t => c * f t) T = c * timeAvg f T := by
  simp only [timeAvg]
  rw [intervalIntegral.integral_const_mul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
  ring

lemma timeAvg_ofReal (f : ℝ → ℝ) (T : ℝ) :
    timeAvg (fun t => ofReal (f t)) T = ofReal (timeAvg f T) := by
  simp only [timeAvg, intervalIntegral.integral_ofReal, RCLike.real_smul_eq_coe_mul]
  exact (ofReal_mul (T⁻¹) _).symm

/-- **THEOREM**. The time average of `S_P(t)^4` tends to `3 · (π(P)/2)^2 − (3/8) · π(P)`. -/
theorem tendsto_timeAvg_reading_four (P : ℕ) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ 4) T) atTop
      (nhds (3 * ((Nat.primeCounting P : ℝ) / 2) ^ 2 - (3 / 8) * (Nat.primeCounting P : ℝ))) := by
  set n : ℝ := (Nat.primeCounting P : ℝ) with hn
  set L : ℝ := 3 * (n / 2) ^ 2 - (3 / 8) * n with hLdef
  let s := primeClocks P
  let pi := piFinset (fun _ : Fin 4 => s)
  have hs : ∀ p ∈ s, p.Prime := primeClocks_prime P
  have hcount : (∑ σ : Fin 4 → Bool, ∑ v ∈ pi, if fourFreq v σ = 0 then (1 : ℝ) else 0) =
      6 * (2 * n ^ 2 - n) := by
    simpa [pi, s, hn, primeClocks_card] using zeroFreq_total s hs
  have hL : ((6 * (2 * n ^ 2 - n)) / 16 : ℝ) = L := by
    rw [hLdef]
    exact moment_algebra n
  have hterm (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) :
      Tendsto (fun T => timeAvg (fun t => (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t))) T) atTop
        (nhds (if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0)) := by
    have hcont : Continuous (fun t : ℝ => exp (I * (fourFreq v σ * t))) := by continuity
    have hmul : (fun T => timeAvg (fun t => (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t))) T) =
        fun T => (16 : ℂ)⁻¹ * timeAvg (fun t => exp (I * (fourFreq v σ * t))) T := by
      funext T
      exact timeAvg_const_mul _ _ _
    rw [hmul]
    have hlim := (tendsto_const_nhds (x := (16 : ℂ)⁻¹)).mul
      (tendsto_timeAvg_exp (fourFreq v σ))
    have hrewrite : (16 : ℂ)⁻¹ * (if fourFreq v σ = 0 then (1 : ℂ) else 0) =
        if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0 := by
      by_cases hw : fourFreq v σ = 0 <;> simp [hw]
    simpa [hrewrite] using hlim
  have hinner (v : Fin 4 → ℕ) :
      Tendsto (fun T => timeAvg (fun t => ∑ σ : Fin 4 → Bool,
          (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t))) T) atTop
        (nhds (∑ σ : Fin 4 → Bool, if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0)) := by
    apply tendsto_timeAvg_sum univ
    · intro σ _
      continuity
    · intro σ _
      exact hterm v σ
  have houter : Tendsto (fun T => timeAvg (fun t => ∑ v ∈ pi, ∑ σ : Fin 4 → Bool,
      (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t))) T) atTop
      (nhds (∑ v ∈ pi, ∑ σ : Fin 4 → Bool, if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0)) := by
    apply tendsto_timeAvg_sum pi
    · intro v _
      fun_prop
    · intro v _
      exact hinner v
  have hfun : (fun t : ℝ => (primeReading P t : ℂ) ^ 4) =
      fun t : ℝ => ∑ v ∈ pi, ∑ σ : Fin 4 → Bool,
        (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t)) := by
    funext t
    simpa [pi, s] using reading_four_exp P t
  have hsum : (∑ v ∈ pi, ∑ σ : Fin 4 → Bool, if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0) =
      (L : ℂ) := by
    have hpull : (∑ v ∈ pi, ∑ σ : Fin 4 → Bool, if fourFreq v σ = 0 then (16 : ℂ)⁻¹ else 0) =
        (16 : ℂ)⁻¹ * ∑ v ∈ pi, ∑ σ : Fin 4 → Bool,
          if fourFreq v σ = 0 then (1 : ℂ) else 0 := by
      simp_rw [show ∀ (p : Prop) [Decidable p], (if p then (16 : ℂ)⁻¹ else 0) =
          (16 : ℂ)⁻¹ * if p then (1 : ℂ) else 0 by
        intro p _; by_cases hp : p <;> simp [hp], mul_sum]
    rw [hpull]
    have hreal : (∑ v ∈ pi, ∑ σ : Fin 4 → Bool, if fourFreq v σ = 0 then (1 : ℝ) else 0) =
        6 * (2 * n ^ 2 - n) := by
      rw [sum_comm]
      exact hcount
    have hite (p : Prop) [Decidable p] :
        (if p then (1 : ℂ) else 0) = ofReal (if p then (1 : ℝ) else 0) := by
      by_cases hp : p <;> simp [hp, ofReal_one, ofReal_zero]
    simp_rw [hite, ← ofReal_sum]
    rw [hreal, ← hL, ofReal_div, ofReal_ofNat]
    ring
  have hC : Tendsto (fun T => timeAvg (fun t => (primeReading P t : ℂ) ^ 4) T) atTop
      (nhds ((L : ℝ) : ℂ)) := by
    have hswap : (fun T => timeAvg (fun t => (primeReading P t : ℂ) ^ 4) T) =
        fun T => timeAvg (fun t => ∑ v ∈ pi, ∑ σ : Fin 4 → Bool,
          (16 : ℂ)⁻¹ * exp (I * (fourFreq v σ * t))) T := by
      funext T
      exact congrArg (fun f => timeAvg f T) hfun
    rw [hswap]
    rwa [hsum] at houter
  have hre := (continuous_re.tendsto ((L : ℝ) : ℂ)).comp hC
  simp only [Function.comp_def] at hre
  have hpoint : (fun T => (timeAvg (fun t => (primeReading P t : ℂ) ^ 4) T).re) =
      fun T => timeAvg (fun t => primeReading P t ^ 4) T := by
    funext T
    have hpow : timeAvg (fun t => (primeReading P t : ℂ) ^ 4) T =
        timeAvg (fun t => ((primeReading P t ^ 4 : ℝ) : ℂ)) T := by
      apply congrArg (fun f => timeAvg f T)
      funext t
      exact (ofReal_pow (primeReading P t) 4).symm
    rw [hpow, timeAvg_ofReal, Complex.ofReal_re]
  simpa [hpoint, Complex.ofReal_re] using hre

/-- For `π(P) ≥ 1`, the time average of `S_P(t)^4` divided by the square of the time average
of `S_P(t)^2` tends to `3 − 3/(2π(P))` as `T → ∞`. -/
theorem tendsto_timeAvg_four_div_sq_timeAvg_sq (P : ℕ) (hP : 1 ≤ Nat.primeCounting P) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ 4) T /
        (timeAvg (fun t => primeReading P t ^ 2) T) ^ 2) atTop
      (nhds (3 - 3 / (2 * (Nat.primeCounting P : ℝ)))) := by
  set n : ℝ := (Nat.primeCounting P : ℝ) with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hP)
  have h4 := tendsto_timeAvg_reading_four P
  rw [← hn] at h4
  have h2 := tendsto_timeAvg_reading_sq P
  rw [← hn] at h2
  have hden : Tendsto (fun T => (timeAvg (fun t => primeReading P t ^ 2) T) ^ 2) atTop
      (nhds ((n / 2) ^ 2)) := by
    simpa [pow_two] using (h2.mul h2)
  have hne : (n / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hn0 two_ne_zero)
  have hquot := h4.div hden hne
  convert hquot using 2
  field_simp [hn0]
  ring

@[deprecated tendsto_timeAvg_four_div_sq_timeAvg_sq (since := "2026-12-11")]
alias timeAvg_kurtosis := tendsto_timeAvg_four_div_sq_timeAvg_sq

/-- The fourth-moment tail bound retaining the correction for a finite number of primes. -/
theorem concentration_four_finite (P : ℕ) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, volume {t | t ∈ Set.Ioc 0 T ∧
      c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} ≤
      volume (Set.Ioc 0 T) * ENNReal.ofReal
        (3 / (4 * c ^ 4) - 3 / (8 * c ^ 4 * (Nat.primeCounting P : ℝ)) + δ) := by
  by_cases hn0 : Nat.primeCounting P = 0
  · filter_upwards [eventually_atTop.2 ⟨(1 : ℝ), fun T hT => hT⟩] with T _hT
    have he : primeClocks P = ∅ := by
      have hne : ∀ p, p ∉ primeClocks P := by
        intro p hp
        have h1 : (primeClocks P).card ≠ 0 := card_ne_zero_of_mem hp
        rw [primeClocks_card] at h1
        exact absurd hn0 h1
      exact ext fun p => by simp [hne p]
    have hz : ∀ t, primeReading P t = 0 := by simp [primeReading, he]
    simp [hz, hn0]
  · have hnpos : 0 < Nat.primeCounting P := Nat.pos_of_ne_zero hn0
    set n : ℝ := (Nat.primeCounting P : ℝ) with hn
    set L : ℝ := 3 * (n / 2) ^ 2 - (3 / 8) * n with hLdef
    have hnR : (0 : ℝ) < n := by
      rw [hn]
      exact_mod_cast hnpos
    have hslack : L < L + δ * c ^ 4 * n ^ 2 := by
      have : 0 < δ * c ^ 4 * n ^ 2 := by positivity
      linarith
    have hlim := tendsto_timeAvg_reading_four P
    rw [← hn, ← hLdef] at hlim
    filter_upwards [eventually_atTop.2 ⟨(1 : ℝ), fun T hT => hT⟩,
      hlim.eventually (Iio_mem_nhds hslack)] with T hT havg
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
    set A : Set ℝ := {t | t ∈ Set.Ioc (0 : ℝ) T ∧
      c * Real.sqrt n < |primeReading P t|} with hA
    have hcontR : Continuous (primeReading P) := by
      unfold primeReading
      fun_prop
    have hcont : Continuous (fun t => primeReading P t ^ 4) := hcontR.pow 4
    have hmeas : MeasurableSet A := by
      rw [hA]
      have hpre : MeasurableSet {t : ℝ | c * Real.sqrt n < |primeReading P t|} :=
        measurableSet_lt measurable_const hcontR.abs.measurable
      have hinter : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) T ∧ c * Real.sqrt n < |primeReading P t|} =
          Set.Ioc (0 : ℝ) T ∩ {t | c * Real.sqrt n < |primeReading P t|} := by
        ext t
        simp
      rw [hinter]
      exact measurableSet_Ioc.inter hpre
    have hsub : A ⊆ Set.Ioc (0 : ℝ) T := fun x hx => hx.1
    have hfinite : volume A ≠ ⊤ := by
      have hle : volume A ≤ volume (Set.Ioc (0 : ℝ) T) := MeasureTheory.measure_mono hsub
      rw [Real.volume_Ioc] at hle
      exact (lt_of_le_of_lt hle (by simp)).ne
    have hint : MeasureTheory.IntegrableOn (fun x => primeReading P x ^ 4) A volume :=
      (hcont.intervalIntegrable 0 T).1.mono_set hsub
    have hpow4 : (c * Real.sqrt n) ^ 4 = c ^ 4 * n ^ 2 := by
      have hsqrt : (Real.sqrt n) ^ 4 = n ^ 2 := by
        calc (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 := by ring
          _ = n ^ 2 := by rw [Real.sq_sqrt (le_of_lt hnR)]
      rw [mul_pow, hsqrt]
    have h1 : volume.real A • (c * Real.sqrt n) ^ 4 ≤ ∫ x in A, primeReading P x ^ 4 :=
      MeasureTheory.setIntegral_ge_of_const_le hmeas hfinite
        (fun x hx => by
          have hle : c * Real.sqrt n ≤ |primeReading P x| := le_of_lt hx.2
          calc (c * Real.sqrt n) ^ 4
              ≤ |primeReading P x| ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
            _ = primeReading P x ^ 4 := by
                rw [show |primeReading P x| ^ 4 = (|primeReading P x| ^ 2) ^ 2 by ring, sq_abs]
                ring)
        hint
    have h2 : (∫ x in A, primeReading P x ^ 4) ≤ ∫ x in Set.Ioc (0 : ℝ) T, primeReading P x ^ 4 :=
      MeasureTheory.setIntegral_mono_set (hcont.intervalIntegrable 0 T).1
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)
    have h3 : (∫ x in Set.Ioc (0 : ℝ) T, primeReading P x ^ 4) =
        T • timeAvg (fun t => primeReading P t ^ 4) T := by
      rw [timeAvg, intervalIntegral.integral_of_le hT0.le, smul_smul, mul_inv_cancel₀ hT0.ne',
        one_smul]
    have h4 : (volume A).toReal * (c * Real.sqrt n) ^ 4 ≤
        T * timeAvg (fun t => primeReading P t ^ 4) T := by
      calc (volume A).toReal * (c * Real.sqrt n) ^ 4
          = volume.real A • (c * Real.sqrt n) ^ 4 := by rw [measureReal_def, smul_eq_mul]
        _ ≤ ∫ x in A, primeReading P x ^ 4 := h1
        _ ≤ ∫ x in Set.Ioc (0 : ℝ) T, primeReading P x ^ 4 := h2
        _ = T • timeAvg (fun t => primeReading P t ^ 4) T := h3
        _ = T * timeAvg (fun t => primeReading P t ^ 4) T := smul_eq_mul _ _
    let bound := 3 / (4 * c ^ 4) - 3 / (8 * c ^ 4 * n) + δ
    have hden : 0 < c ^ 4 * n ^ 2 := by positivity
    have hid : bound * (c ^ 4 * n ^ 2) = L + δ * c ^ 4 * n ^ 2 := by
      dsimp [bound, L]
      field_simp [hc.ne', hnR.ne'] <;> ring
    have hle : (volume A).toReal ≤ T * bound := by
      apply (mul_le_mul_iff_of_pos_right hden).mp
      rw [mul_assoc, hid]
      rw [hpow4] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left havg.le hT0.le)
    rw [Real.volume_Ioc, sub_zero]
    calc volume A = ENNReal.ofReal (volume A).toReal := (ENNReal.ofReal_toReal hfinite).symm
      _ ≤ ENNReal.ofReal (T * bound) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal T * ENNReal.ofReal bound := ENNReal.ofReal_mul hT0.le

/-- **THEOREM**. Fourth-moment concentration. For every `c > 0` and every `δ > 0`, all large
enough `T` have at most a fraction `3 / (4c⁴) + δ` of the interval `0 < t ≤ T` on which
`|S_P(t)| > c √π(P)`. -/
theorem concentration_four (P : ℕ) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, volume {t | t ∈ Set.Ioc 0 T ∧
      c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} ≤
      volume (Set.Ioc 0 T) * ENNReal.ofReal (3 / (4 * c ^ 4) + δ) := by
  filter_upwards [concentration_four_finite P hc hδ] with T hT
  have h : 0 ≤ 3 / (8 * c ^ 4 * (Nat.primeCounting P : ℝ)) := by positivity
  exact hT.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith)) bot_le)

#print axioms concentration_four_finite
#print axioms tendsto_timeAvg_reading_four
#print axioms tendsto_timeAvg_four_div_sq_timeAvg_sq
#print axioms concentration_four

end

end Unification.TimeLineFourth
