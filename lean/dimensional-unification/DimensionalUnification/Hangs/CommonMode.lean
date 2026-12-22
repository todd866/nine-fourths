import DimensionalUnification.Hangs.Levels
import DimensionalUnification.Hangs.WholeMaking

/-!
# The infinite whole is lonely, and a mode in common is what links things

An infinite whole is a lonely place. There is always room for another thing that overlaps with nothing so far. This file says what it takes
for many things to meet: a mode that they have in common.

A **thing** here is a state of length one of the whole. How far two things **meet** is their overlap, squared: the Born weight of finding
one where the other is. A **mode** here is any one state that others can overlap with, such as a level. It is not the phase of one prime. The
**share** of a thing in a mode is how far it meets that mode.

* `lonely`: take any thing, and modes that are independent of each other, without end. It meets them less and less, and in the limit not
  at all. `whole_is_lonely`: the whole has such modes, its own levels.
* `shares_le`: let `n` things overlap pairwise by at most `δ`. Then their shares in any one mode come to at most `1 + (n - 1) δ`.
* `independent_meet_little`: so independent things have at most `1` to share out, however many there are.
* `must_be_common`: turn that round. If one thing meets each of `n` things by `s` or more, then some two of them overlap by at least
  `(n s - 1) / (n - 1)`. **What meets many things makes some of them meet each other.** It is a mode in common.
* `common_is_weak`: **endlessly many things that stay distinct can each have only a small share in one mode.** If no two of them overlap by
  more than `δ`, they cannot all have a share above `δ`.
* `meet_eq_product`: **let things have only one mode in common. Then two of them meet by the product of their shares.**
* `any_shares`: the whole has room for endlessly many such things, with any shares. So `common_is_weak` cannot be improved
  (`weak_is_sharp`), and the shares are not settled by the whole. They are how one universe happens to be linked up.
* `history_links_nothing`: **the whole's history never changes how far two things meet.** So it does not bring things into a common mode,
  and it does not take them out. The same is true of any change that keeps lengths and adds up (`reversible_links_nothing`).

All but the last of these hold in any space of states. What the whole brings is that it has endlessly many independent levels.

**How this is meant.** The common mode stands for spacetime, and the share for mass: how far a thing's energy takes part in it. Then
`meet_eq_product` has the form of the product of the masses in Newton's law. This is a reading, and nothing here depends on it. There is no
energy in this file. A share is at most `1`, and it is not shown that shares add, as masses do. Electric charges multiply too, so the
product does not tell gravity from electricity.

**Not shown.** That two parts of one state link in this way. A thing here is a state of the entire whole, so two of them are two ways that
the whole could be. By `history_links_nothing` a link that forms, and holds, has to be looked for between parts of one state, as in `Mutual`.
What would hold it there is not shown. Nor is any distance: one common mode links everything alike. Nor any force: an overlap is not yet a
pull. Nor that such a mode is weaker than any other link: `common_is_weak` compares it only with how far the things overlap each other.
-/

namespace DimensionalUnification.CommonMode

open MeasureTheory Filter Topology Finset
open DimensionalUnification.Whole DimensionalUnification.WholeMaking
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- How far two things meet. -/
def meet (x y : E) : ℝ := ‖⟪x, y⟫_ℂ‖ ^ 2

theorem meet_symm (x y : E) : meet x y = meet y x := by rw [meet, meet, norm_inner_symm]

/-! ## Alone -/

/-- **THEOREM** (lonely). A thing meets independent modes less and less. -/
theorem lonely {e : ℕ → E} (he : Orthonormal ℂ e) (x : E) : Tendsto (fun n => meet x (e n)) atTop (𝓝 0) := by
  simp only [meet_symm x]
  exact (he.inner_products_summable x).tendsto_atTop_zero

/-! ## What meets many -/

/-- **THEOREM** (what there is to share). Let `n + 1` things overlap pairwise by at most `δ`. Their shares in one mode come to at most
`1 + n δ`. -/
theorem shares_le {n : ℕ} {y : Fin (n + 1) → E} (hy : ∀ i, ‖y i‖ = 1) {u : E} (hu : ‖u‖ = 1) {δ : ℝ}
    (hd : ∀ i j, i ≠ j → ‖⟪y i, y j⟫_ℂ‖ ≤ δ) : ∑ i, meet u (y i) ≤ 1 + n * δ := by
  classical
  set a : Fin (n + 1) → ℂ := fun i => ⟪y i, u⟫_ℂ with ha
  set P := ∑ i, ‖a i‖ ^ 2 with hP
  have e : ∑ i, meet u (y i) = P := Finset.sum_congr rfl fun i _ => meet_symm _ _
  rw [e]
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  set v : E := ∑ i, a i • y i with hv
  -- the shares are what `v` has along `u`
  have h1 : P ≤ ‖v‖ := by
    have : ⟪v, u⟫_ℂ = (P : ℂ) := by
      rw [hv, sum_inner, hP, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have h := norm_inner_le_norm (𝕜 := ℂ) v u
    rwa [this, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hP0] at h
  -- and `v` is not long
  let w : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => if i = j then 1 else δ
  have hw : ∀ i, ∑ j, w i j = 1 + n * δ := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, w i j = ∑ _j ∈ Finset.univ.erase i, δ :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm
    rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.add_sub_cancel]
    simp only [w, ite_eq_left]
  have hsym : ∀ i j, w i j = w j i := fun i j => by simp only [w, eq_comm]
  have entry : ∀ i j, ‖conj (a i) * (a j * ⟪y i, y j⟫_ℂ)‖ ≤ (‖a i‖ ^ 2 * w i j + ‖a j‖ ^ 2 * w j i) / 2 := fun i j => by
    have hb : ‖⟪y i, y j⟫_ℂ‖ ≤ w i j := by
      by_cases h : i = j
      · subst h
        simp only [w, ite_eq_left]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [hy, mul_one])
      · simp only [w, ite_eq_right h]
        exact hd i j h
    rw [norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc, hsym j i, ← add_mul]
    have h2 : ‖a i‖ * ‖a j‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
    calc ‖a i‖ * ‖a j‖ * ‖⟪y i, y j⟫_ℂ‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2 * w i j := mul_le_mul h2 hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ‖v‖ ^ 2 ≤ P * (1 + n * δ) := by
    have ev : ⟪v, v⟫_ℂ = ∑ i, ∑ j, conj (a i) * (a j * ⟪y i, y j⟫_ℂ) := by
      rw [hv, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]
    have : ‖v‖ ^ 2 = ‖⟪v, v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    rw [this, ev]
    calc _ ≤ ∑ i, ∑ j, (‖a i‖ ^ 2 * w i j + ‖a j‖ ^ 2 * w j i) / 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => entry i j))
      _ = (∑ i, ∑ j, ‖a i‖ ^ 2 * w i j + ∑ i, ∑ j, ‖a j‖ ^ 2 * w j i) / 2 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, ‖a i‖ ^ 2 * w i j := by
          rw [Finset.sum_comm (f := fun i j => ‖a j‖ ^ 2 * w j i)]
          ring
      _ = P * (1 + n * δ) := by
          simp only [← Finset.mul_sum, hw, ← Finset.sum_mul, hP]
  rcases hP0.eq_or_lt with h0 | hpos
  · -- then `P = 0`, and the right side is not negative
    rw [← h0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h01 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => hn.ne (congrArg Fin.val h)
      have := (norm_nonneg _).trans (hd _ _ h01)
      positivity
  · have h3 : P * P ≤ P * (1 + n * δ) := by nlinarith [norm_nonneg v]
    exact le_of_mul_le_mul_left h3 hpos

/-- Independent things have at most `1` to share out, however many there are. -/
theorem independent_meet_little {n : ℕ} {y : Fin (n + 1) → E} (hy : Orthonormal ℂ y) {u : E} (hu : ‖u‖ = 1) :
    ∑ i, meet u (y i) ≤ 1 := by
  simpa using shares_le hy.1 hu (δ := 0) fun i j h => by rw [hy.2 h, norm_zero]

/-- **THEOREM** (it is a mode in common). If one thing meets each of `n + 2` things by `s` or more, then some two of those overlap by at
least `((n + 2) s - 1) / (n + 1)`. For many things, that is nearly `s`. -/
theorem must_be_common {n : ℕ} {y : Fin (n + 2) → E} (hy : ∀ i, ‖y i‖ = 1) {u : E} (hu : ‖u‖ = 1) {s : ℝ}
    (hs : ∀ i, s ≤ meet u (y i)) : ∃ i j, i ≠ j ∧ ((n + 2) * s - 1) / (n + 1) ≤ ‖⟪y i, y j⟫_ℂ‖ := by
  by_contra! h
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := (Finset.univ.filter fun q : Fin (n + 2) × Fin (n + 2) => q.1 ≠ q.2).exists_max_image
    (fun q => ‖⟪y q.1, y q.2⟫_ℂ‖) ⟨(0, 1), by simp⟩
  have h1 := shares_le hy hu fun k l hkl => hmax (k, l) (by simpa using hkl)
  have h2 : (n + 2 : ℝ) * s ≤ ∑ i, meet u (y i) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hs i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  have h3 := h i j (by simpa using hij)
  rw [lt_div_iff₀ (by positivity)] at h3
  push_cast at h1
  linarith

/-- **THEOREM** (a common mode is weak). Take endlessly many things, no two of which overlap by more than `δ`. They cannot all have a share
above `δ` in one mode. -/
theorem common_is_weak {y : ℕ → E} (hy : ∀ i, ‖y i‖ = 1) {u : E} (hu : ‖u‖ = 1) {δ s : ℝ}
    (hd : ∀ i j, i ≠ j → ‖⟪y i, y j⟫_ℂ‖ ≤ δ) (hs : ∀ i, s ≤ meet u (y i)) : s ≤ δ := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - s) / (s - δ))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  have h1 := shares_le (n := n) (y := fun i => y i) (fun i => hy i) hu fun i j hij => hd i j fun e => hij (Fin.ext e)
  have h2 := Finset.sum_le_sum fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => hs i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-! ## One mode in common -/

/-- A thing with the share `m` in the mode `u`. The rest of it is in a mode `e` of its own. -/
def thing (u e : E) (m : ℝ) : E := ((√m : ℝ) : ℂ) • u + ((√(1 - m) : ℝ) : ℂ) • e

variable {ι : Type*} {u : E} {e : ι → E} {m : ι → ℝ}

theorem inner_thing (hu : ‖u‖ = 1) (he : Orthonormal ℂ e) (h : ∀ i, ⟪u, e i⟫_ℂ = 0) {i j : ι} (hij : i ≠ j) :
    ⟪thing u (e i) (m i), thing u (e j) (m j)⟫_ℂ = ((√(m i) * √(m j) : ℝ) : ℂ) := by
  have h' : ⟪e i, u⟫_ℂ = 0 := inner_eq_zero_symm.mp (h i)
  simp only [thing, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h, h', he.2 hij, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, hu]
  push_cast
  simp [mul_comm]

theorem norm_thing (hu : ‖u‖ = 1) (he : Orthonormal ℂ e) (h : ∀ i, ⟪u, e i⟫_ℂ = 0) (h0 : ∀ i, 0 ≤ m i) (h1 : ∀ i, m i ≤ 1) (i : ι) :
    ‖thing u (e i) (m i)‖ = 1 := by
  have o : ⟪((√(m i) : ℝ) : ℂ) • u, ((√(1 - m i) : ℝ) : ℂ) • e i⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  have := norm_add_sq (𝕜 := ℂ) (((√(m i) : ℝ) : ℂ) • u) (((√(1 - m i) : ℝ) : ℂ) • e i)
  rw [o, norm_smul, norm_smul, hu, he.1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_one, Real.sq_sqrt (h0 i), Real.sq_sqrt (sub_nonneg.mpr (h1 i))] at this
  have h2 : ‖thing u (e i) (m i)‖ ^ 2 = 1 := by
    rw [thing, this]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem share_thing (hu : ‖u‖ = 1) (h : ∀ i, ⟪u, e i⟫_ℂ = 0) (h0 : ∀ i, 0 ≤ m i) (i : ι) : meet u (thing u (e i) (m i)) = m i := by
  rw [meet, thing, inner_add_right, inner_smul_right, inner_smul_right, h, mul_zero, add_zero, inner_self_eq_norm_sq_to_K, hu]
  simp [Real.sq_sqrt (h0 i), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **THEOREM** (the product). Let things have one mode in common and nothing else. Two of them meet by the product of their shares. -/
theorem meet_eq_product (hu : ‖u‖ = 1) (he : Orthonormal ℂ e) (h : ∀ i, ⟪u, e i⟫_ℂ = 0) (h0 : ∀ i, 0 ≤ m i) {i j : ι} (hij : i ≠ j) :
    meet (thing u (e i) (m i)) (thing u (e j) (m j)) = m i * m j := by
  rw [meet, inner_thing hu he h hij, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (h0 i),
    Real.sq_sqrt (h0 j)]

/-! ## In the whole -/

/-- The whole's own levels, as states of it. -/
def wave (n : ℕ) : Amp := ContinuousMap.toLp 2 haar ℂ (Levels.level (n + 1))

theorem orthonormal_wave : Orthonormal ℂ wave := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [wave, wave, ContinuousMap.inner_toLp, Levels.level_orthonormal j.succ_ne_zero i.succ_ne_zero]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- **THEOREM** (the whole is lonely). A state of the whole meets its levels less and less. -/
theorem whole_is_lonely (ψ : Amp) : Tendsto (fun n => meet ψ (wave n)) atTop (𝓝 0) := lonely orthonormal_wave ψ

/-- **THEOREM.** A change that keeps lengths and adds up leaves how far two things meet as it was. -/
theorem reversible_links_nothing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E →ₗᵢ[ℂ] F) (x y : E) :
    meet (U x) (U y) = meet x y := by rw [meet, meet, U.inner_map_map]

/-- The whole's history, as it moves the states of the whole. -/
def along (t : ℝ) : Amp →ₗᵢ[ℂ] Amp := Lp.compMeasurePreservingₗᵢ ℂ (flow t + ·) (measurePreserving_add_left haar (flow t))

/-- **THEOREM** (the history links nothing). Along the whole's history two things meet as far as they did. -/
theorem history_links_nothing (t : ℝ) (ψ φ : Amp) : meet (along t ψ) (along t φ) = meet ψ φ := reversible_links_nothing _ _ _

/-- **THEOREM** (any shares). For any shares at all, the whole has room for endlessly many things with those shares in one mode, any two of
which meet by the product. -/
theorem any_shares (m : ℕ → ℝ) (h0 : ∀ i, 0 ≤ m i) (h1 : ∀ i, m i ≤ 1) :
    ∃ (u : Amp) (y : ℕ → Amp), ‖u‖ = 1 ∧ (∀ i, ‖y i‖ = 1) ∧ (∀ i, meet u (y i) = m i) ∧ ∀ i j, i ≠ j → meet (y i) (y j) = m i * m j := by
  have hu := orthonormal_wave.1 0
  have he := orthonormal_wave.comp _ (add_left_injective 1)
  have h : ∀ i, ⟪wave 0, (wave ∘ fun n => n + 1) i⟫_ℂ = 0 := fun i => orthonormal_wave.2 i.succ_ne_zero.symm
  exact ⟨wave 0, fun i => thing (wave 0) (wave (i + 1)) (m i), hu, norm_thing hu he h h0 h1, share_thing hu h h0,
    fun i j hij => meet_eq_product hu he h h0 hij⟩

/-- **THEOREM.** `common_is_weak` cannot be improved: for any `δ` from `0` to `1` the whole has endlessly many things that overlap pairwise
by `δ`, each with the share `δ` in one mode. -/
theorem weak_is_sharp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ (u : Amp) (y : ℕ → Amp), ‖u‖ = 1 ∧ (∀ i, ‖y i‖ = 1) ∧ (∀ i, meet u (y i) = δ) ∧ ∀ i j, i ≠ j → ‖⟪y i, y j⟫_ℂ‖ = δ := by
  obtain ⟨u, y, hu, hy, hs, hm⟩ := any_shares (fun _ => δ) (fun _ => h0) fun _ => h1
  refine ⟨u, y, hu, hy, hs, fun i j hij => ?_⟩
  have := hm i j hij
  rw [meet, ← sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).mp this

end

end DimensionalUnification.CommonMode

#print axioms DimensionalUnification.CommonMode.whole_is_lonely
#print axioms DimensionalUnification.CommonMode.must_be_common
#print axioms DimensionalUnification.CommonMode.common_is_weak
#print axioms DimensionalUnification.CommonMode.any_shares
#print axioms DimensionalUnification.CommonMode.weak_is_sharp
#print axioms DimensionalUnification.CommonMode.history_links_nothing
