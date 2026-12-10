import Unification.ClockCost
import Mathlib.NumberTheory.PrimeCounting

/-!
# The flat limit: the flat case is rank one, and a flat reading is not a flat system

Many classical models are flat. All their scale ratios, or all their frequencies, lie on one
line: one clock, one shell ratio, one kind of tie. In the language of `Unification.ClockCost`
that is frequency rank `1`. A flat model is the special case in which everything is locked to a
single direction. By ClockCost it is also the most locked and the most expensive arrangement.

Measurement is a cut. It reads fewer directions than the system has, so a reading can look flat
when the system is not. Measured flatness is a property of the measure, not of the system.

* Flat means rank one. If some frequency is nonzero, the frequency rank is `1` exactly when
  every pair of frequencies is commensurate: integers `a`, `b`, not both zero, with
  `a * ω i = b * ω j`.
* A cut cannot raise rank. Reading `m` of `n` clocks through an injection `e : Fin m ↪ Fin n`
  gives rank at most the rank of the whole, and at most `m`. A one-clock reading is always flat.
* A flat reading of a non-flat system. For every `n ≥ 2` two systems agree on clock `0`, one of
  rank `1` and one of rank at least `2` (frequencies `1` and `√2`), and their one-clock
  readings coincide. Generally, for any fixed clock, any `r` with `1 ≤ r ≤ n`, and any nonzero
  value, there is a system of rank exactly `r` carrying that value on the fixed clock.
* The flat case is the costliest. A flat arrangement of `n ≥ 1` oscillators with a nonzero
  frequency has lock rank `n - 1`, the maximum, and the largest lock cost. Every non-flat
  arrangement with a nonzero frequency has a strictly higher frequency rank, a strictly smaller
  lock rank and a strictly smaller cost.

**BRIDGE** (K41 and multifractals). K41 with a fixed shell ratio is a rank-1 cascade.
Multifractal intermittency needs more than one scaling direction (Frisch 1995, ch. 8).

**BRIDGE** (time budgets). Pairwise time-budget group-size caps are the flat case. The
companion statements, that hierarchy and codes exceed the cap, are proved in the public
repository `42`, module `Anthro/SocialBrain/FlatSpecialCase.lean`.

**THESIS**. An apparently egalitarian or single-scale system may carry its other directions in
dimensions the measure does not read.

## REPORT

**THEOREM**. `Flat ω` says every pair of frequencies is commensurate. For `ω : ι → ℝ` with
`ω i₀ ≠ 0`, the frequency rank is `1` exactly when `ω` is flat, and exactly when the rational
span of the frequencies is the line through `ω i₀`. Then every frequency is a rational multiple
of `ω i₀`. The nonzero hypothesis is needed: the zero vector is flat and has rank `0`. Scaling
every frequency by one nonzero constant leaves the rank unchanged.

**THEOREM**. For any reading map `f : κ → ι` the rank of `ω ∘ f` is at most the rank of `ω` and
at most `card κ`. For an injection `e : Fin m ↪ Fin n` a reading of `m` clocks therefore has
rank at most that of the whole and at most `m`. Injectivity is not used: both bounds hold for
any reading map. A one-clock reading of a nonzero frequency has rank `1`, so every one-clock
reading is flat whatever the system does. Repeating values does not change the rank: if `v`
takes only values of `u` and agrees with `u` on enough clocks, `v` and `u` have the same rank.

**THEOREM**. For every `n ≥ 2`, written `m + 1` with `m ≥ 1`, the flat system with every
frequency `1` and the system with frequency `1` on clock `0` and `√2` elsewhere agree on clock
`0`; the first has rank `1`, the second has rank at least `2` and is not flat, and their
one-clock readings of clock `0` coincide and have rank `1`. The second system is not flat
because `√2` is irrational. That bound is stated as `≥ 2` and not as an equality. Generally,
for a fixed clock `k`, `1 ≤ r ≤ n` and `c ≠ 0`, there is a system of rank exactly `r` with
frequency `c` on `k`: it takes `r - 1` distinct prime logarithms on clocks other than `k`,
repeats one value on `k` and every remaining clock, and is then scaled. So for `2 ≤ r ≤ n` a
flat system and a non-flat rank-`r` system share the one-clock reading of `k`.

**THEOREM** (corollary). For `n ≥ 1` and `0 < c < 1`, a flat arrangement with a nonzero
frequency has lock rank `n - 1`, and against any arrangement with a nonzero frequency it keeps
the least frequency rank, holds the most locks and pays the most `lockCost`. That lock rank
`n - 1` is the largest of any arrangement with a nonzero frequency. A non-flat arrangement with
a nonzero frequency has rank at least `2`, so it keeps strictly more rank, holds strictly fewer
locks and pays strictly less.

K41 as a rank-1 cascade and the multifractal reading are **BRIDGE**. The time-budget
comparison is **BRIDGE**, proved elsewhere by the path cited above and not here. The reading of a
measured-flat system as one that keeps its other directions outside the measure is **THESIS**.

The proofs use `Submodule.span_le`, `Submodule.finrank_mono`, `Submodule.eq_of_le_of_finrank_eq`,
`Submodule.mem_span_singleton`, `SetLike.mem_coe_iff`, `Submodule.map_span`,
`LinearMap.range_domRestrict`, `LinearMap.finrank_range_of_inj`, `finrank_span_singleton`,
`finrank_span_eq_card`, `Rat.num_div_den`, `Set.range_comp_subset_range`,
`Set.range_subset_iff`, `Real.irrational_sqrt_two`, `Nat.add_two_le_nth_prime`,
`Nat.nth_strictMono`, `Fin.succAbove_ne`, `Unification.NestedTorus.primeLog_independent` and
`Unification.ClockCost.frequencyRank_const`, `frequencyRank_pos_of_ne_zero`,
`lockSpan_finrank_le_of_ne_zero`, `frequencyRank_eq_card_sub_lockRank`,
`lockRank_maximal_iff_rank_one`, `fewer_locks_iff` and `global_clock_pays_most_keeps_least`.
The prime-logarithm independence is that of `NestedTorus`; unique factorisation is not redone
here.

**STATUS.** `lake build Unification.FlatLimit` succeeds. Every item in the bullet list is
proved. Nothing in it is left as a **BRIDGE**; the two **BRIDGE** paragraphs are readings.
-/

namespace Unification.FlatLimit

open Submodule
open NestedTorus (frequencyRank lockLattice lockSpan frequencyRank_add_lockRank primeLog_independent)
open ClockCost (lockCost)

noncomputable section

variable {ι : Type*}

/-! ### Flat means rank one -/

/-- **DEFINITION**. A frequency vector is flat when every pair of frequencies is commensurate:
there are integers `a`, `b`, not both zero, with `a * ω i = b * ω j`. -/
def Flat (ω : ι → ℝ) : Prop :=
  ∀ i j, ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ (a : ℝ) * ω i = (b : ℝ) * ω j

/-- **THEOREM**. For two rationals there are integers, not both zero, with `b * p = a * q`. -/
theorem exists_int_ratio (p q : ℚ) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ (b : ℝ) * p = (a : ℝ) * q := by
  by_cases hq : q = 0
  · exact ⟨1, 0, by simp, by simp [hq]⟩
  · refine ⟨p.num * q.den, q.num * p.den, ?_, ?_⟩
    · intro h
      have h0 : (q.num : ℤ) * p.den = 0 := by exact_mod_cast congrArg Prod.snd h
      have hqn : q.num = 0 :=
        (mul_eq_zero.mp h0).resolve_right fun hd => p.pos.ne' (by exact_mod_cast hd)
      exact hq (Rat.num_eq_zero.mp hqn)
    · have hpc : (p : ℝ) = ((p.num : ℤ) : ℝ) / ((p.den : ℤ) : ℝ) := by
        exact_mod_cast p.num_div_den.symm
      have hqc : (q : ℝ) = ((q.num : ℤ) : ℝ) / ((q.den : ℤ) : ℝ) := by
        exact_mod_cast q.num_div_den.symm
      rw [hpc, hqc]
      push_cast
      field_simp

/-- **THEOREM**. Frequencies on one line are commensurate in pairs. -/
theorem flat_of_span_eq_line {ω : ι → ℝ} {i₀ : ι}
    (hs : span ℚ (Set.range ω) = ℚ ∙ ω i₀) : Flat ω := by
  classical
  intro i j
  have himem : ω i ∈ ℚ ∙ ω i₀ := by rw [← hs]; exact subset_span (Set.mem_range_self i)
  have hjmem : ω j ∈ ℚ ∙ ω i₀ := by rw [← hs]; exact subset_span (Set.mem_range_self j)
  obtain ⟨q, hqi⟩ := (Submodule.mem_span_singleton (R := ℚ)).mp himem
  obtain ⟨q', hqj⟩ := (Submodule.mem_span_singleton (R := ℚ)).mp hjmem
  obtain ⟨A, B, hab, hrat⟩ :
      ∃ A B : ℤ, (A, B) ≠ (0, 0) ∧
        (B : ℝ) * ((q : ℚ) : ℝ) = (A : ℝ) * ((q' : ℚ) : ℝ) := exists_int_ratio q q'
  -- `B * q = A * q'`, so `B * ω i = A * ω j`.
  refine ⟨B, A, fun h => hab (Prod.ext_iff.mpr (Prod.ext_iff.mp h).symm), ?_⟩
  calc (B : ℝ) * ω i = (B : ℝ) * ((q : ℚ) : ℝ) * ω i₀ := by
        rw [← hqi]; simp only [Rat.smul_def, mul_assoc]
    _ = (A : ℝ) * ((q' : ℚ) : ℝ) * ω i₀ := by rw [← hrat]
    _ = (A : ℝ) * ω j := by rw [← hqj]; simp only [Rat.smul_def, mul_assoc]

/-- **THEOREM**. In a flat vector every frequency is a rational multiple of any nonzero one. -/
theorem mem_line_of_flat {ω : ι → ℝ} {i₀ : ι} (h : ω i₀ ≠ 0) (hflat : Flat ω) (i : ι) :
    ω i ∈ ℚ ∙ ω i₀ := by
  obtain ⟨A, B, hab, heq⟩ := hflat i i₀
  have hA : A ≠ 0 := by
    intro hA
    rw [hA] at heq
    simp only [Int.cast_zero, zero_mul] at heq
    have hb : B = 0 :=
      Int.cast_eq_zero.mp (mul_eq_zero.mp heq.symm |>.resolve_right h)
    rw [hA, hb] at hab
    exact hab rfl
  refine (Submodule.mem_span_singleton (R := ℚ)).mpr ⟨(B : ℚ) * (A : ℚ)⁻¹, ?_⟩
  have hs : (((B : ℚ) * (A : ℚ)⁻¹ : ℚ) : ℝ) = (B : ℝ) * (A : ℝ)⁻¹ := by
    push_cast
    rfl
  have hAi : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  rw [Rat.smul_def, hs, show (B : ℝ) * (A : ℝ)⁻¹ = (A : ℝ)⁻¹ * (B : ℝ) from mul_comm _ _,
    mul_assoc, ← heq, ← mul_assoc, inv_mul_cancel₀ hAi, one_mul]

/-- **THEOREM**. A flat vector with a nonzero reference frequency lies on the line through it. -/
theorem span_eq_line_of_flat {ω : ι → ℝ} {i₀ : ι} (h : ω i₀ ≠ 0) (hflat : Flat ω) :
    span ℚ (Set.range ω) = ℚ ∙ ω i₀ := by
  apply le_antisymm
  · refine span_le.2 (fun x hx => ?_)
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hx
    exact SetLike.mem_coe.mpr (mem_line_of_flat h hflat i)
  · exact (Submodule.span_singleton_le_iff_mem (ω i₀) (span ℚ (Set.range ω))).mpr
      (Submodule.subset_span (Set.mem_range_self i₀))

/-- **THEOREM**. With a nonzero reference frequency, the frequencies span a line exactly when
the vector is flat. -/
theorem span_eq_line_iff_flat {ω : ι → ℝ} {i₀ : ι} (h : ω i₀ ≠ 0) :
    span ℚ (Set.range ω) = ℚ ∙ ω i₀ ↔ Flat ω :=
  ⟨flat_of_span_eq_line, span_eq_line_of_flat h⟩

/-- **THEOREM**. Flat iff rank one. If some frequency is nonzero, the frequency rank is `1`
exactly when every pair of frequencies is commensurate. The nonzero hypothesis is needed: the
zero vector is flat and has rank `0`. -/
theorem frequencyRank_eq_one_iff_flat [Fintype ι] {ω : ι → ℝ} {i₀ : ι} (h : ω i₀ ≠ 0) :
    frequencyRank ω = 1 ↔ Flat ω := by
  have hfdim : FiniteDimensional ℚ (span ℚ (Set.range ω)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ω)
  rw [frequencyRank]
  constructor
  · intro hr
    refine (span_eq_line_iff_flat h).mp ?_
    exact (Submodule.eq_of_le_of_finrank_eq (S₁ := ℚ ∙ ω i₀) (S₂ := span ℚ (Set.range ω))
      ((Submodule.span_singleton_le_iff_mem (ω i₀) (span ℚ (Set.range ω))).mpr
        (Submodule.subset_span (Set.mem_range_self i₀)))
      ((finrank_span_singleton h).trans hr.symm)).symm
  · intro hflat
    rw [(span_eq_line_iff_flat h).mpr hflat, finrank_span_singleton h]

/-- **THEOREM**. Scaling all frequencies by one nonzero constant keeps the rank. -/
theorem frequencyRank_const_mul [Fintype ι] {c : ℝ} (hc : c ≠ 0) (ω : ι → ℝ) :
    frequencyRank (fun i => c * ω i) = frequencyRank ω := by
  have hfdim : FiniteDimensional ℚ (span ℚ (Set.range ω)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ω)
  have hmap : span ℚ (Set.range fun i => c * ω i) =
      LinearMap.range ((LinearMap.mulLeft ℚ c).domRestrict (span ℚ (Set.range ω))) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← Set.range_comp]
    rfl
  have hker : LinearMap.ker (LinearMap.mulLeft ℚ c) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc)
  have hinj : Function.Injective
      ((LinearMap.mulLeft ℚ c).domRestrict (span ℚ (Set.range ω))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict, hker, Submodule.comap_bot,
      Submodule.ker_subtype]
  rw [frequencyRank, frequencyRank, hmap, LinearMap.finrank_range_of_inj hinj]

/-! ### Restriction cannot raise rank -/

/-- **THEOREM**. A reading cannot raise rank. For any reading map `f`, the rank of `ω ∘ f` is
at most the rank of `ω`. -/
theorem frequencyRank_comp_le {κ : Type*} [Fintype κ] [Fintype ι] {ω : ι → ℝ} (f : κ → ι) :
    frequencyRank (ω ∘ f) ≤ frequencyRank ω := by
  have hfdim : FiniteDimensional ℚ (span ℚ (Set.range ω)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ω)
  exact Submodule.finrank_mono (span_mono (Set.range_comp_subset_range f ω))

/-- **THEOREM**. A reading of `κ` clocks has rank at most `card κ`. -/
theorem frequencyRank_comp_le_card {κ : Type*} [Fintype κ] [Fintype ι] (ω : ι → ℝ) (f : κ → ι) :
    frequencyRank (ω ∘ f) ≤ Fintype.card κ := by
  have h := frequencyRank_add_lockRank (ω ∘ f)
  omega

/-- **THEOREM**. Restriction cannot raise rank. For an injection `e : Fin m ↪ Fin n`, a reading
of `m` clocks has rank at most the rank of the whole and at most `m`. -/
theorem frequencyRank_restrict_le {n m : ℕ} (e : Fin m ↪ Fin n) (ω : Fin n → ℝ) :
    frequencyRank (ω ∘ e) ≤ frequencyRank ω ∧ frequencyRank (ω ∘ e) ≤ m := by
  exact ⟨frequencyRank_comp_le (⇑e), by simpa using frequencyRank_comp_le_card ω ⇑e⟩

/-- **THEOREM**. A one-clock reading is flat whenever it reads a nonzero frequency: the reading
of clock `i` has rank `1`. -/
theorem frequencyRank_one_clock_reading {n : ℕ} (ω : Fin n → ℝ) (i : Fin n) (h : ω i ≠ 0) :
    frequencyRank (ω ∘ fun _ : Fin 1 => i) = 1 := by
  have h1 := frequencyRank_comp_le_card ω (fun _ : Fin 1 => i)
  have h2 := ClockCost.frequencyRank_pos_of_ne_zero
    (ω := ω ∘ fun _ : Fin 1 => i) (i := 0) (by simpa using h)
  simp only [Fintype.card_fin] at h1
  omega

/-- **THEOREM**. Repeating values keeps the rank. If `v` takes only values of `u`, and `v`
agrees with `u` on `κ` clocks through `g`, then `v` and `u` have the same frequency rank. -/
theorem frequencyRank_repeat {κ : Type*} [Fintype κ] [Fintype ι] {u : κ → ℝ} {v : ι → ℝ}
    (g : κ → ι) (hv : ∀ i, v i ∈ Set.range u) (hgv : ∀ i, v (g i) = u i) :
    frequencyRank v = frequencyRank u := by
  have hfdim : FiniteDimensional ℚ (span ℚ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range u)
  apply le_antisymm
  · rw [frequencyRank, frequencyRank]
    exact Submodule.finrank_mono (span_mono (Set.range_subset_iff.2 hv))
  · rw [← funext hgv]
    exact frequencyRank_comp_le g

/-! ### A flat reading of a non-flat system -/

/-- **THEOREM**. `1` and `√2` are not commensurate: no integers `a`, `b`, not both zero, give
`a * 1 = b * √2`, because `√2` is irrational. -/
theorem one_sqrt_two_not_commensurate (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    (a : ℝ) * 1 ≠ (b : ℝ) * √2 := by
  intro h
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb] at h
    simp only [Int.cast_zero, zero_mul, mul_one] at h
    exact hab (by rw [hb, Int.cast_eq_zero.mp h])
  · exact absurd
      ((eq_div_iff (show (b : ℝ) ≠ 0 by exact_mod_cast hb)).mpr
        (by rw [mul_one] at h; rw [mul_comm]; exact h.symm))
      (Irrational.ne_rational irrational_sqrt_two a b)

/-- **THEOREM**. The system with frequency `1` on clock `0` and `√2` on every other clock is
not flat when it has at least two clocks (`m + 1` clocks, `m ≥ 1`). -/
theorem sqrt_two_system_not_flat {m : ℕ} (hm : 1 ≤ m) :
    ¬ Flat (Fin.cons 1 (fun _ : Fin m => √2)) := by
  intro h
  obtain ⟨a, b, hab, heq⟩ := h 0 ⟨1, by omega⟩
  refine one_sqrt_two_not_commensurate a b hab ?_
  simp only [Fin.cons_zero] at heq
  exact heq

/-- **THEOREM**. That system has frequency rank at least `2`: its rank is positive and is not
`1`. -/
theorem sqrt_two_system_rank_ge_two {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ frequencyRank (Fin.cons 1 (fun _ : Fin m => √2)) := by
  have hr1 : frequencyRank (Fin.cons 1 (fun _ : Fin m => √2)) ≠ 1 := fun hr =>
    sqrt_two_system_not_flat hm
      ((frequencyRank_eq_one_iff_flat (ω := Fin.cons 1 (fun _ : Fin m => √2)) (i₀ := 0)
        (by simp)).mp hr)
  have hp := ClockCost.frequencyRank_pos_of_ne_zero
    (ω := Fin.cons 1 (fun _ : Fin m => √2)) (i := 0) (by simp)
  omega

/-- **THEOREM**. A flat reading of a non-flat system. For every `n ≥ 2` (written `m + 1` with
`m ≥ 1`), the flat system with every frequency `1` and the system with frequency `1` on clock
`0` and `√2` elsewhere agree on clock `0`; the first has rank `1`, the second is not flat and
has rank at least `2`, and their one-clock readings of clock `0` coincide and have rank `1`. -/
theorem flat_reading_of_non_flat_system {m : ℕ} (hm : 1 ≤ m) :
    ∃ ω₁ ω₂ : Fin (m + 1) → ℝ, ω₁ 0 = ω₂ 0 ∧ frequencyRank ω₁ = 1 ∧ 2 ≤ frequencyRank ω₂ ∧
      ¬ Flat ω₂ ∧
      (ω₁ ∘ fun _ : Fin 1 => (0 : Fin (m + 1))) = (ω₂ ∘ fun _ : Fin 1 => (0 : Fin (m + 1))) ∧
      frequencyRank (ω₁ ∘ fun _ : Fin 1 => (0 : Fin (m + 1))) = 1 := by
  refine ⟨fun _ => 1, Fin.cons 1 (fun _ => √2), by simp,
    ClockCost.frequencyRank_const (by rw [Fintype.card_fin]; omega) one_ne_zero (fun i => rfl),
    sqrt_two_system_rank_ge_two hm, sqrt_two_system_not_flat hm, ?_,
    frequencyRank_one_clock_reading (fun _ : Fin (m + 1) => (1 : ℝ)) 0 (by simp)⟩
  funext i
  fin_cases i
  simp

/-- **THEOREM**. General form. For a fixed clock `k`, `1 ≤ r ≤ n` and `c ≠ 0`, there is a
system of frequency rank exactly `r` whose frequency on `k` is `c`. -/
theorem exists_system_of_rank {n : ℕ} (k : Fin n) {r : ℕ} (hr0 : 1 ≤ r) (hr : r ≤ n)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ ω : Fin n → ℝ, frequencyRank ω = r ∧ ω k = c := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  -- one distinct prime per clock
  have hp : Function.Injective (fun i : Fin (m + 1) => (Nat.nth Nat.Prime i.val : ℕ)) :=
    fun i j h => Fin.val_injective ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  -- the repeated value is the logarithm of the prime on clock `k`
  have hL0 : Real.log (Nat.nth Nat.Prime k.val) ≠ 0 :=
    (Real.log_pos (x := (Nat.nth Nat.Prime k.val : ℝ))
      (Nat.cast_lt.mpr
        (Nat.lt_of_lt_of_le (show 1 < k.val + 2 by omega) (Nat.add_two_le_nth_prime k.val)))).ne'
  -- `s = r - 1` clocks other than `k`
  obtain ⟨E, hE⟩ : ∃ E : Fin s → Fin (m + 1),
      E = fun j => k.succAbove (Fin.castLE (by omega) j) := ⟨_, rfl⟩
  have heinj : Function.Injective E := by
    rw [hE]
    intro a b h
    exact Fin.castLE_injective (by omega) (k.succAbove_right_injective h)
  have hek : ∀ j, E j ≠ k := by
    intro j
    rw [hE]
    exact k.succAbove_ne _
  have hkmem : k ∉ Set.range E := fun hmem => (Set.mem_range.mp hmem).elim fun j hj => hek j hj
  -- the clock map: clock `0` is `k`, the others are the clocks of `E`
  obtain ⟨g, hgd⟩ : ∃ g : Fin (s + 1) → Fin (m + 1), g = Fin.cons k E := ⟨_, rfl⟩
  have hg0 : g 0 = k := by rw [hgd]; simp
  have hgs : ∀ j : Fin s, g (Fin.succ j) = E j := by intro j; rw [hgd]; simp
  have hginj : Function.Injective g := by
    rw [hgd]
    exact Fin.cons_injective_of_injective hkmem heinj
  -- the independent family: the value on `k`, then the other `s` prime logarithms
  obtain ⟨U, hU⟩ : ∃ U : Fin (s + 1) → ℝ,
      U = Fin.cons (Real.log (Nat.nth Nat.Prime k.val))
        (fun j : Fin s => Real.log (Nat.nth Nat.Prime (E j).val)) := ⟨_, rfl⟩
  have hli : LinearIndependent ℚ U := by
    have h := primeLog_independent
      (fun i : Fin (s + 1) =>
        (⟨Nat.nth Nat.Prime (g i).val, Nat.prime_nth_prime _⟩ : Nat.Primes))
      (fun i j h => hginj (hp (Subtype.mk.inj h)))
    have hueq : U = fun i => Real.log
        ((⟨Nat.nth Nat.Prime (g i).val, Nat.prime_nth_prime _⟩ : Nat.Primes) : ℕ) := by
      funext i
      rw [hU]
      cases i using Fin.cases with
      | zero => simp [hg0]
      | succ j => simp [hgs j]
    rw [hueq]
    exact h
  have hrank : frequencyRank U = s + 1 := by
    rw [frequencyRank, finrank_span_eq_card hli, Fintype.card_fin]
  -- the system: the other `s` prime logarithms, and the value on `k` everywhere else
  have hval : ∀ i : Fin (m + 1),
      (if i ∈ Set.range E then Real.log (Nat.nth Nat.Prime i.val)
        else Real.log (Nat.nth Nat.Prime k.val)) ∈ Set.range U := by
    intro i
    by_cases h : i ∈ Set.range E
    · obtain ⟨j, rfl⟩ := Set.mem_range.mp h
      simp only [Set.mem_range_self, ↓reduceIte]
      refine ⟨Fin.succ j, ?_⟩
      rw [hU]
      simp
    · simp only [h, ↓reduceIte]
      exact ⟨0, by rw [hU]; simp⟩
  have hagree : ∀ i : Fin (s + 1),
      (if g i ∈ Set.range E then Real.log (Nat.nth Nat.Prime (g i).val)
        else Real.log (Nat.nth Nat.Prime k.val)) = U i := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [hg0]
      simp only [hkmem, ↓reduceIte]
      rw [hU]
      simp
    | succ j =>
      rw [hgs j]
      simp only [Set.mem_range_self, ↓reduceIte]
      rw [hU]
      simp
  have hv := frequencyRank_repeat (u := U)
    (v := fun i : Fin (m + 1) =>
      if i ∈ Set.range E then Real.log (Nat.nth Nat.Prime i.val)
        else Real.log (Nat.nth Nat.Prime k.val))
    g hval hagree
  rw [hrank] at hv
  refine ⟨fun i => (c / Real.log (Nat.nth Nat.Prime k.val)) *
      (if i ∈ Set.range E then Real.log (Nat.nth Nat.Prime i.val)
        else Real.log (Nat.nth Nat.Prime k.val)), ?_, ?_⟩
  · exact (frequencyRank_const_mul (div_ne_zero hc hL0) _).trans hv
  · dsimp only
    simp only [hkmem, ↓reduceIte]
    rw [div_mul_cancel₀ _ hL0]

/-- **THEOREM**. General form, as a flat reading. For a fixed clock `k` and `2 ≤ r ≤ n`, a
flat system and a non-flat system of rank exactly `r` share the one-clock reading of `k`. -/
theorem flat_reading_of_rank_r_system {n : ℕ} (k : Fin n) {r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ n) :
    ∃ ω₁ ω₂ : Fin n → ℝ, frequencyRank ω₁ = 1 ∧ frequencyRank ω₂ = r ∧ ¬ Flat ω₂ ∧
      ω₁ ∘ (fun _ : Fin 1 => k) = ω₂ ∘ (fun _ : Fin 1 => k) := by
  obtain ⟨ω₂, hr₂, hkc⟩ :=
    exists_system_of_rank k (by omega) hr (c := (1 : ℝ)) one_ne_zero
  refine ⟨fun _ => 1, ω₂,
    ClockCost.frequencyRank_const (by rw [Fintype.card_fin]; omega) one_ne_zero (fun i => rfl),
    hr₂, ?_, ?_⟩
  · intro hflat
    have h1 := (frequencyRank_eq_one_iff_flat (ω := ω₂) (i₀ := k)
      (by rw [hkc]; exact one_ne_zero)).mpr hflat
    rw [h1] at hr₂
    exact absurd hr₂ (by omega)
  · funext i
    fin_cases i
    simp [hkc]

/-! ### The flat case is the costliest -/

/-- **THEOREM** (corollary). The flat case pays most. For `n ≥ 1` and `0 < c < 1`, a flat
arrangement with a nonzero frequency has lock rank `n - 1`. Against any arrangement with a
nonzero frequency it keeps the least frequency rank, holds the most locks and pays the most. -/
theorem flat_arrangement_pays_most {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ω ψ : Fin n → ℝ} {i₀ : Fin n} (hω : Flat ω) (hi₀ : ω i₀ ≠ 0) {j : Fin n} (hψ : ψ j ≠ 0) :
    Module.finrank ℚ (lockSpan ω) = n - 1 ∧
      frequencyRank ω ≤ frequencyRank ψ ∧
      Module.finrank ℚ (lockSpan ψ) ≤ Module.finrank ℚ (lockSpan ω) ∧
      lockCost c (Module.finrank ℚ (lockSpan ψ)) ≤
        lockCost c (Module.finrank ℚ (lockSpan ω)) := by
  have hrω : frequencyRank ω = 1 := (frequencyRank_eq_one_iff_flat hi₀).mpr hω
  have hlock : Module.finrank ℚ (lockSpan ω) = n - 1 :=
    (ClockCost.lockRank_maximal_iff_rank_one hn).mpr hrω
  have hrωc : frequencyRank (fun _ : Fin n => ω i₀) = 1 :=
    ClockCost.frequencyRank_const (by rw [Fintype.card_fin]; omega) hi₀ (fun _ => rfl)
  have hlockc : Module.finrank ℚ (lockSpan (fun _ : Fin n => ω i₀)) = n - 1 :=
    (ClockCost.lockRank_maximal_iff_rank_one hn).mpr hrωc
  obtain ⟨h2, h3, h4⟩ := ClockCost.global_clock_pays_most_keeps_least hn hc0 hc1 hi₀
    (ω := fun _ : Fin n => ω i₀) (ψ := ψ) (fun _ => rfl) hψ
  rw [hrωc] at h2
  rw [hlockc] at h3 h4
  rw [hlock]
  refine ⟨rfl, ?_, h3, h4⟩
  rw [hrω]
  exact h2

/-- **THEOREM**. The flat case holds the maximum lock rank. No arrangement with a nonzero
frequency holds more locks than a flat arrangement with a nonzero frequency. -/
theorem lockSpan_finrank_le_flat {n : ℕ} (hn : 1 ≤ n) {ω u : Fin n → ℝ} {i₀ : Fin n}
    (hω : Flat ω) (hi₀ : ω i₀ ≠ 0) {j : Fin n} (hu : u j ≠ 0) :
    Module.finrank ℚ (lockSpan u) ≤ Module.finrank ℚ (lockSpan ω) := by
  have h1 := ClockCost.lockSpan_finrank_le_of_ne_zero hu
  rw [Fintype.card_fin] at h1
  rw [(ClockCost.lockRank_maximal_iff_rank_one hn).mpr ((frequencyRank_eq_one_iff_flat hi₀).mpr hω)]
  omega

/-- **THEOREM**. A non-flat arrangement with a nonzero frequency has frequency rank at least
`2`, so it keeps strictly more rank, holds strictly fewer locks and pays strictly less than a
flat arrangement with a nonzero frequency. -/
theorem non_flat_arrangement_pays_strictly_less {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ω ψ : Fin n → ℝ} {i₀ : Fin n} (hω : Flat ω) (hi₀ : ω i₀ ≠ 0) (hψ : ¬ Flat ψ)
    {j : Fin n} (hψ0 : ψ j ≠ 0) :
    frequencyRank ω < frequencyRank ψ ∧
      Module.finrank ℚ (lockSpan ψ) < Module.finrank ℚ (lockSpan ω) ∧
      lockCost c (Module.finrank ℚ (lockSpan ψ)) <
        lockCost c (Module.finrank ℚ (lockSpan ω)) := by
  have hrω : frequencyRank ω = 1 := (frequencyRank_eq_one_iff_flat hi₀).mpr hω
  have hrψ : frequencyRank ψ ≠ 1 := fun h => hψ ((frequencyRank_eq_one_iff_flat hψ0).mp h)
  have hp : 0 < frequencyRank ψ := ClockCost.frequencyRank_pos_of_ne_zero hψ0
  have h1 := ClockCost.frequencyRank_eq_card_sub_lockRank ω
  have h2 := ClockCost.frequencyRank_eq_card_sub_lockRank ψ
  rw [Fintype.card_fin] at h1 h2
  have hlock : Module.finrank ℚ (lockSpan ψ) < Module.finrank ℚ (lockSpan ω) := by omega
  obtain ⟨_, hcost⟩ := (ClockCost.fewer_locks_iff hc0 hc1).mp hlock
  exact ⟨by omega, hlock, hcost⟩

end

end Unification.FlatLimit

#print axioms Unification.FlatLimit.exists_int_ratio
#print axioms Unification.FlatLimit.flat_of_span_eq_line
#print axioms Unification.FlatLimit.mem_line_of_flat
#print axioms Unification.FlatLimit.span_eq_line_of_flat
#print axioms Unification.FlatLimit.span_eq_line_iff_flat
#print axioms Unification.FlatLimit.frequencyRank_eq_one_iff_flat
#print axioms Unification.FlatLimit.frequencyRank_const_mul
#print axioms Unification.FlatLimit.frequencyRank_comp_le
#print axioms Unification.FlatLimit.frequencyRank_comp_le_card
#print axioms Unification.FlatLimit.frequencyRank_restrict_le
#print axioms Unification.FlatLimit.frequencyRank_one_clock_reading
#print axioms Unification.FlatLimit.frequencyRank_repeat
#print axioms Unification.FlatLimit.one_sqrt_two_not_commensurate
#print axioms Unification.FlatLimit.sqrt_two_system_not_flat
#print axioms Unification.FlatLimit.sqrt_two_system_rank_ge_two
#print axioms Unification.FlatLimit.flat_reading_of_non_flat_system
#print axioms Unification.FlatLimit.exists_system_of_rank
#print axioms Unification.FlatLimit.flat_reading_of_rank_r_system
#print axioms Unification.FlatLimit.flat_arrangement_pays_most
#print axioms Unification.FlatLimit.lockSpan_finrank_le_flat
#print axioms Unification.FlatLimit.non_flat_arrangement_pays_strictly_less
