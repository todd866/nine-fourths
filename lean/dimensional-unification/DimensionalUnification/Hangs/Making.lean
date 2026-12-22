import Mathlib

/-!
# How the one state changes when a record is made

There is one wave, and no recorder beside it. A record is made when one reading of the wave comes to show another reading of the
**same** wave. Each alternative turns the whole in its own way (`Making.turn`), so what the wave is decides how it changes.

* `norm_make`, `make_injective`: nothing is lost. The whole wave is still there, and the change could be undone.
* `shown_make`: afterwards the one reading shows the other, with the same weight for each alternative.
* `make_ne`: **no record is free.** If the reading shows anything, the whole is no longer what it was.
* `next_reading`, `next_unchanged_iff`: **the record colours what comes next.** Any later reading that does not look at the record has
  lost the interference between the alternatives, and nothing else. It is unchanged exactly when they did not interfere.

**A history of records** (`History`): each change is made by the state that the last one left. Nothing outside drives it.
* `History.independent`: if each record is new, every state is independent of all those before it. So the whole never comes back
  (`History.never_returns`). That is an order, before and after, with no clock, though each change could be undone.
* `History.infinite`: such a history needs a whole with infinitely many dimensions.
* `forever`, `forever_coloured`: there is one, and its records do change what is read next. It shows one mode again and again, each
  time somewhere new. `Mutual.unending` is one for the prime modes, in which each record is of another mode.

This is a bridge to von Neumann's account of measurement, with the apparatus taken inside the one state.

**Not shown.** Which way each alternative turns the whole is given. So is when a record is made: that should be alignment
(`Alignment`). The wave keeps every alternative, and nothing here says why one of them is met. The label `n` of a history only orders
it.
-/

namespace DimensionalUnification.Made

open Finset

noncomputable section

variable {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- **A reading of the one state.** It splits the state into alternatives that do not overlap. -/
structure Reading (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  /-- The part of the state in which alternative `i` is read. -/
  at_ : ι → 𝓗 →ₗ[ℂ] 𝓗
  symm : ∀ i x y, ⟪at_ i x, y⟫ = ⟪x, at_ i y⟫
  same : ∀ i x, at_ i (at_ i x) = at_ i x
  other : ∀ i j x, i ≠ j → at_ i (at_ j x) = 0
  all : ∀ x, ∑ i, at_ i x = x

omit [DecidableEq ι] in
/-- Parts with different readings are orthogonal. -/
theorem Reading.orth (R : Reading 𝓗 ι) {i j : ι} (h : i ≠ j) {x y : 𝓗} (hx : R.at_ i x = x) (hy : R.at_ j y = y) : ⟪x, y⟫ = 0 := by
  rw [← hx, ← hy, R.symm, R.other i j y h, inner_zero_right]

/-- **The making of a record.** `what` and `shown` are two readings of the same state. Each alternative of the first turns the whole
in its own way, so that the second comes to show it. -/
structure Making (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  what : Reading 𝓗 ι
  shown : Reading 𝓗 ι
  /-- What is shown before anything is. -/
  blank : ι
  turn : ι → 𝓗 →ₗᵢ[ℂ] 𝓗
  keeps : ∀ i j x, what.at_ i (turn j x) = turn j (what.at_ i x)
  apart : ∀ i j x, what.at_ i (shown.at_ j x) = shown.at_ j (what.at_ i x)
  shows : ∀ i x, shown.at_ blank x = x → shown.at_ i (turn i x) = turn i x

namespace Making

variable (M : Making 𝓗 ι)

/-- The state after the record is made. -/
def make : 𝓗 →ₗ[ℂ] 𝓗 := ∑ i, (M.turn i).toLinearMap ∘ₗ M.what.at_ i

omit [DecidableEq ι] in
theorem make_apply (x : 𝓗) : M.make x = ∑ i, M.turn i (M.what.at_ i x) := by simp [make]

/-- Nothing is shown yet. -/
def Blank (x : 𝓗) : Prop := M.shown.at_ M.blank x = x

variable {M}

omit [DecidableEq ι] in
theorem blank_part {x : 𝓗} (h : M.Blank x) (i : ι) : M.Blank (M.what.at_ i x) := by
  rw [Blank, ← M.apart, h]

omit [DecidableEq ι] in
theorem part_turn (i : ι) (x : 𝓗) : M.what.at_ i (M.turn i (M.what.at_ i x)) = M.turn i (M.what.at_ i x) := by
  rw [M.keeps, M.what.same]

omit [DecidableEq ι] in
/-- **Nothing is lost.** -/
theorem inner_make (x y : 𝓗) : ⟪M.make x, M.make y⟫ = ⟪x, y⟫ := by
  have split : ⟪x, y⟫ = ∑ i, ⟪M.what.at_ i x, M.what.at_ i y⟫ := by
    conv_lhs => rw [← M.what.all y, inner_sum]
    exact sum_congr rfl fun i _ => by rw [M.what.symm, M.what.same]
  rw [make_apply, make_apply, sum_inner, split]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hj => M.what.orth hj.symm (part_turn i x) (part_turn j y)) (by simp),
    (M.turn i).inner_map_map]

omit [DecidableEq ι] in
theorem norm_make (x : 𝓗) : ‖M.make x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, inner_make]

omit [DecidableEq ι] in
/-- The change could be undone: different states stay different. -/
theorem make_injective : Function.Injective M.make := fun x y h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_make (M := M), map_sub, h, sub_self, norm_zero]

omit [DecidableEq ι] in
/-- What was read is still so. Reading it again shows the same. -/
theorem what_make (i : ι) (x : 𝓗) : M.what.at_ i (M.make x) = M.turn i (M.what.at_ i x) := by
  rw [make_apply, map_sum, sum_eq_single i]
  · exact part_turn i x
  · intro j _ hj
    rw [M.keeps, M.what.other i j _ hj.symm, map_zero]
  · simp

omit [DecidableEq ι] in
/-- **One reading now shows the other.** -/
theorem shown_make {x : 𝓗} (h : M.Blank x) (i : ι) : M.shown.at_ i (M.make x) = M.turn i (M.what.at_ i x) := by
  rw [make_apply, map_sum, sum_eq_single i]
  · exact M.shows i _ (blank_part h i)
  · intro j _ hj
    rw [← M.shows j _ (blank_part h j), M.shown.other i j _ hj.symm]
  · simp

omit [DecidableEq ι] in
/-- Each alternative is shown with the weight that it had. -/
theorem norm_shown_make {x : 𝓗} (h : M.Blank x) (i : ι) : ‖M.shown.at_ i (M.make x)‖ = ‖M.what.at_ i x‖ := by
  rw [shown_make h, (M.turn i).norm_map]

omit [DecidableEq ι] in
/-- **No record is free.** If anything is shown, the whole is no longer what it was. -/
theorem make_ne {x : 𝓗} (h : M.Blank x) {i : ι} (hi : i ≠ M.blank) (hx : M.what.at_ i x ≠ 0) : M.make x ≠ x := fun e => by
  have h1 := shown_make h i
  rw [e, ← h, M.shown.other i _ x hi, eq_comm, h] at h1
  exact hx ((M.turn i).injective (h1.trans (map_zero _).symm))

/-- **What comes next is coloured by the record.** `Q` is a later reading that does not look at the record. The interference between
the alternatives has gone from it, and nothing else has. -/
theorem next_reading {x : 𝓗} (h : M.Blank x) {Q : 𝓗 →ₗ[ℂ] 𝓗} (hs : ∀ i y, Q (M.shown.at_ i y) = M.shown.at_ i (Q y))
    (ht : ∀ i y, Q (M.turn i y) = M.turn i (Q y)) :
    ⟪M.make x, Q (M.make x)⟫ = ⟪x, Q x⟫ - ∑ i, ∑ j ∈ univ.erase i, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ := by
  have before : ⟪x, Q x⟫ = ∑ i, ∑ j, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ := by
    conv_lhs => rw [← M.what.all x, map_sum, sum_inner]
    exact sum_congr rfl fun i _ => inner_sum _ _ _
  have after : ⟪M.make x, Q (M.make x)⟫ = ∑ i, ⟪M.what.at_ i x, Q (M.what.at_ i x)⟫ := by
    rw [make_apply, map_sum, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i]
    · rw [ht, (M.turn i).inner_map_map]
    · intro j _ hj
      refine M.shown.orth hj.symm (M.shows i _ (blank_part h i)) ?_
      rw [← hs, M.shows j _ (blank_part h j)]
    · simp
  rw [before, after, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_sum_erase _ _ (mem_univ i), add_sub_cancel_right]

/-- It is unchanged exactly when the alternatives did not interfere in it. -/
theorem next_unchanged_iff {x : 𝓗} (h : M.Blank x) {Q : 𝓗 →ₗ[ℂ] 𝓗} (hs : ∀ i y, Q (M.shown.at_ i y) = M.shown.at_ i (Q y))
    (ht : ∀ i y, Q (M.turn i y) = M.turn i (Q y)) :
    ⟪M.make x, Q (M.make x)⟫ = ⟪x, Q x⟫ ↔ ∑ i, ∑ j ∈ univ.erase i, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ = 0 := by
  rw [next_reading h hs ht, sub_eq_self]

end Making

/-! ## A history of records -/

/-- **A whole that goes on making records.** Each change is made by the state that the last one left. Each record is new: until then
nothing was shown there. And each says something. -/
structure History (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  making : ℕ → Making 𝓗 ι
  state : ℕ → 𝓗
  step : ∀ n, state (n + 1) = (making n).make (state n)
  new : ∀ n k, k ≤ n → (making n).Blank (state k)
  tells : ∀ n, ∃ i ≠ (making n).blank, (making n).what.at_ i (state n) ≠ 0

namespace History

variable (T : History 𝓗 ι)

omit [DecidableEq ι] in
/-- **Every state is independent of all those before it.** -/
theorem independent : LinearIndependent ℂ T.state := by
  classical
  rw [linearIndependent_iff']
  intro s g h0
  by_contra hg
  push Not at hg
  obtain ⟨i, hi, hgi⟩ := hg
  set u := s.filter fun k => g k ≠ 0 with hu
  have hne : u.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hgi⟩⟩
  set m := u.max' hne
  have hm : g m ≠ 0 := (mem_filter.mp (u.max'_mem hne)).2
  have hsum : ∑ k ∈ u, g k • T.state k = 0 := by
    rw [← h0, hu, sum_filter]
    exact sum_congr rfl fun k _ => by by_cases h : g k = 0 <;> simp [h]
  have top : ∀ R : 𝓗 →ₗ[ℂ] 𝓗, (∀ k < m, R (T.state k) = 0) → R (T.state m) = 0 := fun R hR => by
    have := congrArg R hsum
    rw [map_sum, map_zero, sum_eq_single m] at this
    · rw [map_smul] at this
      exact (smul_eq_zero.mp this).resolve_left hm
    · intro k hk hkm
      rw [map_smul, hR k (lt_of_le_of_ne (u.le_max' k hk) hkm), smul_zero]
    · exact fun h => absurd (u.max'_mem hne) h
  rcases Nat.eq_zero_or_pos m with h | h
  · obtain ⟨j, -, hj⟩ := T.tells 0
    have := top LinearMap.id (by simp [h])
    rw [h] at this
    exact hj (by rw [show T.state 0 = 0 from this, map_zero])
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    obtain ⟨j, hj, hx⟩ := T.tells n
    have := top ((T.making n).shown.at_ j) fun k hk => by
      rw [← T.new n k (by omega), (T.making n).shown.other j _ _ hj]
    rw [hn, Nat.succ_eq_add_one, T.step, Making.shown_make (T.new n n le_rfl)] at this
    exact hx (((T.making n).turn j).injective (this.trans (map_zero _).symm))

omit [DecidableEq ι] in
/-- **The whole never comes back.** -/
theorem never_returns : Function.Injective T.state := T.independent.injective

omit [DecidableEq ι] in
include T in
/-- **Such a history needs infinitely many dimensions.** -/
theorem infinite : ¬ FiniteDimensional ℂ 𝓗 := fun _ => not_finite_iff_infinite.mpr inferInstance T.independent.finite

end History

/-! ## One that goes on for ever -/

section example_

/-- A wave with infinitely many dimensions. Its directions are named by the finite sets of whole numbers. -/
abbrev Wave := lp (fun _ : Finset ℕ => ℂ) 2

def dir : HilbertBasis (Finset ℕ) ℂ Wave := .ofRepr (.refl ℂ _)

/-- Move the directions about, and turn each by a phase. -/
def move (σ : Finset ℕ → Finset ℕ) (hσ : Function.Injective σ) (ε : Finset ℕ → ℂ) (hε : ∀ s, ‖ε s‖ = 1) : Wave →ₗᵢ[ℂ] Wave :=
  (show Orthonormal ℂ fun s => ε s • dir (σ s) from by
    have h := orthonormal_iff_ite.mp (dir.orthonormal.comp σ hσ)
    refine orthonormal_iff_ite.mpr fun s t => ?_
    rw [inner_smul_left, inner_smul_right, show inner ℂ (dir (σ s)) (dir (σ t)) = _ from h s t]
    split_ifs with e
    · subst e
      rw [mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hε]
      simp
    · simp).orthogonalFamily.linearIsometry

theorem move_dir (σ hσ ε hε) (s : Finset ℕ) : move σ hσ ε hε (dir s) = ε s • dir (σ s) := by
  have : dir s = lp.single 2 s (1 : ℂ) := by
    rw [← dir.repr_symm_single]
    rfl
  conv_lhs => rw [this]
  rw [move, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- Two changes that agree on the directions are one. -/
theorem same_of_dir {f g : Wave →L[ℂ] Wave} (h : ∀ s, f (dir s) = g (dir s)) (x : Wave) : f x = g x := by
  have : f = g := ContinuousLinearMap.ext_on (s := Set.range dir)
    (by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, dir.dense_span]; rfl) (by rintro _ ⟨s, rfl⟩; exact h s)
  rw [this]

/-- Turn over mode `n`. -/
def flip (n : ℕ) : Wave →ₗᵢ[ℂ] Wave := move (fun s => symmDiff s {n}) (symmDiff_left_injective {n}) (fun _ => 1) (by simp)

/-- Change the sign where mode `n` is up. -/
def sign (n : ℕ) : Wave →ₗᵢ[ℂ] Wave := move id Function.injective_id (fun s => if n ∈ s then -1 else 1) fun s => by split_ifs <;> simp

theorem flip_dir (n : ℕ) (s : Finset ℕ) : flip n (dir s) = dir (symmDiff s {n}) := by rw [flip, move_dir, one_smul]

theorem sign_dir (n : ℕ) (s : Finset ℕ) : sign n (dir s) = (if n ∈ s then -1 else 1 : ℂ) • dir s := by rw [sign, move_dir]; rfl

theorem sign_sign (n : ℕ) (x : Wave) : sign n (sign n x) = x :=
  same_of_dir (f := (sign n).toContinuousLinearMap ∘L (sign n).toContinuousLinearMap) (g := .id ℂ _) (fun s => by
    change sign n (sign n (dir s)) = dir s
    rw [sign_dir, map_smul, sign_dir, smul_smul]
    split_ifs <;> simp) x

theorem sign_comm (m n : ℕ) (x : Wave) : sign m (sign n x) = sign n (sign m x) :=
  same_of_dir (f := (sign m).toContinuousLinearMap ∘L (sign n).toContinuousLinearMap)
    (g := (sign n).toContinuousLinearMap ∘L (sign m).toContinuousLinearMap) (fun s => by
    change sign m (sign n (dir s)) = sign n (sign m (dir s))
    rw [sign_dir, sign_dir, map_smul, map_smul, sign_dir, sign_dir, smul_comm]) x

theorem sign_flip {m n : ℕ} (h : m ≠ n) (x : Wave) : sign m (flip n x) = flip n (sign m x) :=
  same_of_dir (f := (sign m).toContinuousLinearMap ∘L (flip n).toContinuousLinearMap)
    (g := (flip n).toContinuousLinearMap ∘L (sign m).toContinuousLinearMap) (fun s => by
    change sign m (flip n (dir s)) = flip n (sign m (dir s))
    rw [flip_dir, sign_dir, sign_dir, map_smul, flip_dir]
    simp [Finset.mem_symmDiff, h]) x

theorem sign_flip_self (n : ℕ) (x : Wave) : sign n (flip n x) = -flip n (sign n x) :=
  same_of_dir (f := (sign n).toContinuousLinearMap ∘L (flip n).toContinuousLinearMap)
    (g := -((flip n).toContinuousLinearMap ∘L (sign n).toContinuousLinearMap)) (fun s => by
    change sign n (flip n (dir s)) = -flip n (sign n (dir s))
    rw [flip_dir, sign_dir, sign_dir, map_smul, flip_dir, ← neg_smul]
    by_cases h : n ∈ s <;> simp [Finset.mem_symmDiff, h]) x

theorem flip_comm (m n : ℕ) (x : Wave) : flip m (flip n x) = flip n (flip m x) :=
  same_of_dir (f := (flip m).toContinuousLinearMap ∘L (flip n).toContinuousLinearMap)
    (g := (flip n).toContinuousLinearMap ∘L (flip m).toContinuousLinearMap) (fun s => by
    change flip m (flip n (dir s)) = flip n (flip m (dir s))
    rw [flip_dir, flip_dir, flip_dir, flip_dir, symmDiff_right_comm]) x

/-- The sign that goes with an answer. -/
def pm : Bool → ℂ
  | false => 1
  | true => -1

/-- Is mode `n` up? -/
def up (n : ℕ) : Reading Wave Bool where
  at_ i := (1 / 2 : ℂ) • (LinearMap.id + pm i • (sign n).toLinearMap)
  symm i x y := by
    have h : inner ℂ (sign n x) y = inner ℂ x (sign n y) := by
      conv_lhs => rw [← sign_sign n y, (sign n).inner_map_map]
    have hc : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hc]
    congr 1
    cases i <;> simp [pm, inner_add_left, inner_add_right, h]
  same i x := by
    cases i <;> simp only [pm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap,
      map_smul, map_add, sign_sign] <;> module
  other i j x h := by
    cases i <;> cases j
    · exact absurd rfl h
    · simp only [pm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap, map_smul,
        map_add, sign_sign]
      module
    · simp only [pm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap, map_smul,
        map_add, sign_sign]
      module
    · exact absurd rfl h
  all x := by
    simp only [Fintype.sum_bool, pm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap]
    module

theorem up_apply (n : ℕ) (i : Bool) (x : Wave) :
    (up n).at_ i x = (1 / 2 : ℂ) • (x + pm i • sign n x) := rfl

theorem up_false_iff {n : ℕ} {x : Wave} : (up n).at_ false x = x ↔ sign n x = x := by
  rw [up_apply]
  constructor <;> intro h
  · have : sign n x = (2 : ℂ) • ((1 / 2 : ℂ) • (x + pm false • sign n x)) - x := by
      simp only [pm]
      module
    rw [this, h]
    module
  · rw [h]
    simp only [pm]
    module

/-- Mode `n + 1` comes to show mode `0`. -/
def copy (n : ℕ) : Making Wave Bool where
  what := up 0
  shown := up (n + 1)
  blank := false
  turn i := if i then flip (n + 1) else .id
  keeps i j x := by
    cases j
    · rfl
    · simp only [ite_true, up_apply, map_smul, map_add, sign_flip (Nat.succ_ne_zero n).symm]
  apart i j x := by
    simp only [up_apply, map_smul, map_add, sign_comm 0 (n + 1)]
    module
  shows i x h := by
    cases i
    · exact h
    · rw [up_false_iff] at h
      simp only [ite_true, up_apply, sign_flip_self, h, pm]
      module

/-- Both alternatives at once. -/
def start : Wave := dir ∅ + dir {0}

def run : ℕ → Wave
  | 0 => start
  | n + 1 => (copy n).make (run n)

theorem run_blank (n m : ℕ) (h : n ≤ m) : sign (m + 1) (run n) = run n := by
  induction n with
  | zero => simp [run, start, sign_dir]
  | succ n ih =>
    have ih := ih (by omega)
    have e : ∀ i, sign (m + 1) ((up 0).at_ i (run n)) = (up 0).at_ i (run n) := fun i => by
      rw [up_apply, map_smul, map_add, map_smul, sign_comm, ih]
    rw [run, Making.make_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    cases i
    · exact e false
    · change sign (m + 1) (flip (n + 1) ((up 0).at_ true (run n))) = flip (n + 1) ((up 0).at_ true (run n))
      rw [sign_flip (by omega), e]

theorem run_says (n : ℕ) : (up 0).at_ true (run n) ≠ 0 := by
  induction n with
  | zero =>
    have : (up 0).at_ true (run 0) = dir {0} := by
      simp only [run, start, up_apply, map_add, sign_dir, pm]
      simp
      module
    rw [this]
    exact dir.orthonormal.ne_zero _
  | succ n ih =>
    change (copy n).what.at_ true ((copy n).make (run n)) ≠ 0
    rw [Making.what_make]
    exact fun h => ih (((copy n).turn true).injective (h.trans (map_zero _).symm))

/-- **There is a wave that goes on making records for ever**, each one new, and each made by the state that the last one left. -/
def forever : History Wave Bool where
  making := copy
  state := run
  step _ := rfl
  new n k h := up_false_iff.mpr (run_blank k n h)
  tells n := ⟨true, by simp [copy], run_says n⟩

/-- **And its records do colour what comes next.** Turning over mode `0` does not look at the record, and what it reads is changed. -/
theorem forever_coloured : inner ℂ (run 1) (flip 0 (run 1)) ≠ inner ℂ (run 0) (flip 0 (run 0)) := by
  have hb : (copy 0).Blank (run 0) := forever.new 0 0 le_rfl
  have h := Making.next_unchanged_iff (Q := (flip 0).toLinearMap) hb
    (fun i y => by
      change flip 0 ((up 1).at_ i y) = (up 1).at_ i (flip 0 y)
      simp only [up_apply, map_smul, map_add, sign_flip (show 1 ≠ 0 by decide)])
    (fun i y => by
      cases i
      · rfl
      · exact flip_comm 0 1 y)
  refine fun e => absurd (h.mp e) ?_
  have t1 : (copy 0).what.at_ true (run 0) = dir {0} := by
    change (up 0).at_ true (run 0) = _
    simp only [run, start, up_apply, map_add, sign_dir, pm]
    simp
    module
  have t0 : (copy 0).what.at_ false (run 0) = dir ∅ := by
    change (up 0).at_ false (run 0) = _
    simp only [run, start, up_apply, map_add, sign_dir, pm]
    simp
    module
  have one : ∀ s, inner ℂ (dir s) (dir s) = (1 : ℂ) := fun s => by
    rw [inner_self_eq_norm_sq_to_K, dir.orthonormal.1 s]; simp
  have e1 : (univ : Finset Bool).erase true = {false} := by decide
  have e0 : (univ : Finset Bool).erase false = {true} := by decide
  rw [Fintype.sum_bool, e1, e0, sum_singleton, sum_singleton, t1, t0]
  change inner ℂ (dir {0}) (flip 0 (dir ∅)) + inner ℂ (dir ∅) (flip 0 (dir {0})) ≠ 0
  rw [flip_dir, flip_dir, show symmDiff (∅ : Finset ℕ) {0} = {0} by decide, show symmDiff ({0} : Finset ℕ) {0} = ∅ by decide, one, one]
  norm_num

end example_

end

end DimensionalUnification.Made

#print axioms DimensionalUnification.Made.Making.norm_make
#print axioms DimensionalUnification.Made.Making.make_ne
#print axioms DimensionalUnification.Made.Making.next_reading
#print axioms DimensionalUnification.Made.History.independent
#print axioms DimensionalUnification.Made.History.infinite
#print axioms DimensionalUnification.Made.forever
#print axioms DimensionalUnification.Made.forever_coloured
