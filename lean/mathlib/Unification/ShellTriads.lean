import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shell triads: the golden shell ratio is the one that closes triads

A shell model of a cascade keeps one wavenumber per shell, `k n = k₀ λ^n`. Energy moves between
shells through triads: three wavenumbers with `k a + k b = k c`. For most ratios λ, no three
shells form a triad exactly, so the model has to couple shells that do not actually resonate.
The golden ratio is the exception: `φ² = φ + 1` says that every three consecutive shells form an
exact triad. The shells then lie in `ℤ[φ]`, a rank-2 lattice over `ℤ` inside a line. This is the
smallest step beyond a rank-1, flat cascade.

* **Consecutive triads close iff `λ = φ`**. For `λ > 0` and `k₀ ≠ 0`, the consecutive triad
  `k₀ λ^n + k₀ λ^(n+1) = k₀ λ^(n+2)` closes at every shell exactly when `λ` is the golden ratio.
* **No rational ratio closes a consecutive triad**. The usual ratio `λ = 2` never closes one,
  and neither does any other rational `λ`: `λ² = λ + 1` has no rational root.
* **Golden shells are a rank-2 lattice**. `φ^n = fib (n-1) + fib n · φ`, so every shell
  wavenumber has two integer coordinates. The coordinates are unique, `1` and `φ` are
  linearly independent over `ℤ` and over `ℚ` (by irrationality), and the `ℚ`-span of `ℤ[φ]`
  has dimension `2`.
* **Every golden triad is a Fibonacci identity**. If `a ≤ b < c` and `φ^a + φ^b = φ^c`, then
  `b = a + 1` and `c = a + 2`. The consecutive triads are the only exact triads among golden
  shells.

**BRIDGE** (shell models of turbulence). GOY and Sabra shell models (Gledzer 1973; Ohkitani and
Yamada 1989; L'vov et al. 1998) truncate a cascade to one mode per shell. The usual shell ratio
is `λ = 2`, where consecutive shells do not resonate and the couplings are not exact triads
(Biferale 2003, Annu. Rev. Fluid Mech.). Fibonacci-chain and golden-ratio shell constructions
appear in the same literature; which model uses which ratio is not checked here. Only the
arithmetic of the ratios is proved.

**THESIS**. A cascade whose shells truly resonate needs more than one scaling direction. The
golden ratio is the cheapest such choice.

The thesis is not a theorem. What is proved is arithmetic about powers of one real number.
Nothing here says that a fluid cascade selects the golden ratio, or that a real flow's triads
line up with its shells.

## REPORT

**THEOREM**. `consecutive_triads_iff_goldenRatio`: for `λ > 0` and `k₀ ≠ 0`, the consecutive
triad `k₀ λ^n + k₀ λ^(n+1) = k₀ λ^(n+2)` closes at every `n` if and only if `λ = φ`. The step
backwards is `goldenRatio_consecutive_triad`; the step forwards uses `eq_goldenRatio_of_sq_add_one`,
which says the golden ratio is the only positive root of `λ² = λ + 1`.

**THEOREM**. `irrational_of_sq_eq_add_one`: every real root of `λ² = λ + 1` is irrational.
`rational_ratio_closes_no_consecutive_triad`: no rational ratio closes a consecutive triad at
every shell. `rational_ratio_no_triad_at`: for a nonzero rational ratio and `k₀ ≠ 0` the
consecutive triad is inexact at each shell, and `ratio_two_no_consecutive_triad` is the case
`λ = 2`.

**THEOREM**. `goldenRatio_pow_eq_fib_succ` and `goldenRatio_pow_eq_fib_pred`: the Fibonacci
coordinates of the golden shells, from Mathlib's `Real.goldenRatio_mul_fib_succ_add_fib`.
`goldenRatio_pow_mem` and `goldenRatio_pow_mem_goldenLattice`: every shell wavenumber lies in
`ℤ[φ]`. `rat_lindep_eq_zero`, `int_lindep_eq_zero` and `int_coords_inj`: the two coordinates are
unique. `one_goldenRatio_linearIndependent_int`, `one_goldenRatio_linearIndependent_rat` and
`goldenLattice_rank_eq_two`: `1` and `φ` are linearly independent over `ℤ` and over `ℚ`, and the
`ℚ`-span of `ℤ[φ]` has dimension `2`.

**THEOREM**. `golden_triads_are_consecutive`: for `a ≤ b < c` with `φ^a + φ^b = φ^c`, we have
`b = a + 1` and `c = a + 2`. `golden_triad_iff_consecutive` adds the converse, and
`scaled_golden_triads_are_consecutive` is the corollary for a general `k₀ ≠ 0`.

Nothing needed a fallback: the general case of the fourth item is proved directly, not the case
`a = 0` lifted by scaling. Left as BRIDGE: every statement about shell models of turbulence.
The rank is stated as the dimension of the `ℚ`-span; `ℤ` carries no `StrongRankCondition`
instance in this Mathlib, so no `finrank` over `ℤ` is stated.
-/

open scoped goldenRatio

namespace Unification.ShellTriads

/-! ### The quadratic `λ² = λ + 1` -/

/-- **THEOREM**. Among positive numbers, the golden ratio is the only root of `λ² = λ + 1`. -/
theorem eq_goldenRatio_of_sq_add_one {lam : ℝ} (hlam : 0 < lam) (h : lam ^ 2 = lam + 1) : lam = φ := by
  have h1 : 1 < lam :=
    lt_of_mul_lt_mul_right (show 1 * lam < lam * lam by rw [mul_comm]; linarith) hlam.le
  by_contra hne
  have hd : (φ - lam) * (φ + lam) = φ ^ 2 - lam ^ 2 := by ring
  rw [Real.goldenRatio_sq] at hd
  have hz : (φ - lam) * (φ + lam - 1) = 0 := by
    nlinarith [hd]
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact hne (sub_eq_zero.mp h0).symm
  · have h1φ : 1 < φ := Real.one_lt_goldenRatio
    linarith

/-- **THEOREM**. Both roots of `λ² = λ + 1` are irrational: the positive one is `φ` and the
negative one is its conjugate. -/
theorem irrational_of_sq_eq_add_one {lam : ℝ} (h : lam ^ 2 = lam + 1) : Irrational lam := by
  rcases lt_or_ge lam 0 with hlam | hlam
  · have h1 : (1 - lam) ^ 2 = (1 - lam) + 1 := by nlinarith
    have hφ : 1 - lam = φ := eq_goldenRatio_of_sq_add_one (by linarith) h1
    have hconj : lam = Real.goldenConj := by
      have hc := Real.one_sub_goldenConj
      linarith
    rw [hconj]
    exact Real.goldenConj_irrational
  · rcases hlam.eq_or_lt with h0 | hpos
    · subst h0
      norm_num at h
    · rw [eq_goldenRatio_of_sq_add_one hpos h]
      exact Real.goldenRatio_irrational

/-! ### Consecutive triads -/

/-- **THEOREM**. Three consecutive golden shells form an exact triad, at every shell. -/
theorem goldenRatio_consecutive_triad (n : ℕ) : φ ^ n + φ ^ (n + 1) = φ ^ (n + 2) := by
  calc
    φ ^ n + φ ^ (n + 1) = φ ^ n + φ ^ n * φ := by rw [pow_succ]
    _ = φ ^ n * (1 + φ) := by ring
    _ = φ ^ n * φ ^ 2 := by rw [Real.goldenRatio_sq]; ring
    _ = φ ^ (n + 2) := by rw [← pow_add]

/-- **THEOREM**. Consecutive triads close if and only if the shell ratio is the golden ratio.
For `λ > 0` and `k₀ ≠ 0`, `k₀ λ^n + k₀ λ^(n+1) = k₀ λ^(n+2)` holds at every shell `n` exactly
when `λ = φ`. -/
theorem consecutive_triads_iff_goldenRatio {lam k₀ : ℝ} (hlam : 0 < lam) (hk₀ : k₀ ≠ 0) :
    (∀ n : ℕ, k₀ * lam ^ n + k₀ * lam ^ (n + 1) = k₀ * lam ^ (n + 2)) ↔ lam = φ := by
  constructor
  · intro h
    have h0 := h 0
    simp only [pow_zero, mul_one, Nat.zero_add, pow_one] at h0
    refine eq_goldenRatio_of_sq_add_one hlam (mul_left_cancel₀ hk₀ ?_)
    linarith
  · rintro rfl n
    rw [← goldenRatio_consecutive_triad n, mul_add]

/-- **THEOREM**. No rational shell ratio closes a consecutive triad: `λ² = λ + 1` has no
rational root. -/
theorem rational_ratio_closes_no_consecutive_triad {q : ℚ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    ¬ ∀ n : ℕ, k₀ * (q : ℝ) ^ n + k₀ * (q : ℝ) ^ (n + 1) = k₀ * (q : ℝ) ^ (n + 2) := by
  intro h
  have h0 := h 0
  simp only [pow_zero, mul_one, Nat.zero_add, pow_one] at h0
  refine irrational_of_sq_eq_add_one (mul_left_cancel₀ hk₀ ?_) ⟨q, rfl⟩
  linarith

/-- **THEOREM**. For a nonzero rational ratio `λ` and `k₀ ≠ 0`, the consecutive triad is never
exact, at any shell. -/
theorem rational_ratio_no_triad_at {q : ℚ} (hq : q ≠ 0) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (n : ℕ) :
    k₀ * (q : ℝ) ^ n + k₀ * (q : ℝ) ^ (n + 1) ≠ k₀ * (q : ℝ) ^ (n + 2) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  intro h
  have hsq : (q : ℝ) ^ 2 = (q : ℝ) + 1 := by
    refine mul_left_cancel₀ (mul_ne_zero hk₀ (pow_ne_zero n hq0)) ?_
    rw [pow_succ, pow_succ, pow_succ] at h
    rw [pow_two]
    linear_combination -h
  exact irrational_of_sq_eq_add_one hsq ⟨q, rfl⟩

/-- **THEOREM**. The usual shell ratio `λ = 2` closes no consecutive triad, at any shell. -/
theorem ratio_two_no_consecutive_triad {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (n : ℕ) :
    k₀ * (2 : ℝ) ^ n + k₀ * (2 : ℝ) ^ (n + 1) ≠ k₀ * (2 : ℝ) ^ (n + 2) := by
  simpa using rational_ratio_no_triad_at (q := 2) (by norm_num) hk₀ n

/-! ### Golden shells are a rank-2 lattice -/

/-- **THEOREM**. The `n`-th golden shell is a Fibonacci combination of `1` and `φ`:
`φ^(n+1) = fib n + fib (n+1) φ`. This is Mathlib's `Real.goldenRatio_mul_fib_succ_add_fib`. -/
theorem goldenRatio_pow_eq_fib_succ (n : ℕ) :
    φ ^ (n + 1) = (Nat.fib n : ℝ) + Nat.fib (n + 1) * φ := by
  simpa [mul_comm, add_comm] using (Real.goldenRatio_mul_fib_succ_add_fib n).symm

/-- **THEOREM**. In `n - 1` form: `φ^n = fib (n-1) + fib n φ` for `n ≥ 1`. -/
theorem goldenRatio_pow_eq_fib_pred {n : ℕ} (hn : 1 ≤ n) :
    φ ^ n = ((Nat.fib (n - 1) : ℤ) : ℝ) + ((Nat.fib n : ℤ) : ℝ) * φ := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hm
  simp only [Nat.add_sub_cancel]
  push_cast
  simpa [mul_comm] using goldenRatio_pow_eq_fib_succ m

/-- **THEOREM**. `1` and `φ` are linearly independent over `ℚ`, by irrationality: if
`p + q φ = 0` with `p`, `q` rational, then `p = 0` and `q = 0`. -/
theorem rat_lindep_eq_zero {p q : ℚ} (h : (p : ℝ) + (q : ℝ) * φ = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simpa using h
  · exfalso
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have heq : ((-p / q : ℚ) : ℝ) = φ := by
      push_cast
      rw [div_eq_iff hq0]
      linarith
    exact Real.goldenRatio_irrational.ne_rat (-p / q) heq.symm

/-- **THEOREM**. If `a + b φ = 0` with integer `a` and `b`, then `a = 0` and `b = 0`: the
integer coordinates on `ℤ[φ]` are unique. -/
theorem int_lindep_eq_zero {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * φ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ha, hb⟩ := rat_lindep_eq_zero (p := (a : ℚ)) (q := (b : ℚ)) (by exact_mod_cast h)
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- **THEOREM**. Uniqueness of the coordinates: if `a + b φ = x + y φ` with integer `a`, `b`,
`x`, `y`, then `a = x` and `b = y`. -/
theorem int_coords_inj {a b x y : ℤ} (h : (a : ℝ) + (b : ℝ) * φ = (x : ℝ) + (y : ℝ) * φ) :
    a = x ∧ b = y := by
  obtain ⟨h0, h1⟩ := int_lindep_eq_zero (a := a - x) (b := b - y) (by push_cast; linarith)
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

/-- **THEOREM**. `1` and `φ` are linearly independent over `ℤ`. -/
theorem one_goldenRatio_linearIndependent_int : LinearIndependent ℤ (![1, φ] : Fin 2 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ((g 0 : ℤ) : ℝ) + ((g 1 : ℤ) : ℝ) * φ = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, mul_one] using hg
  obtain ⟨h0, h1⟩ := int_lindep_eq_zero h
  intro i
  fin_cases i <;> simp_all

/-- **THEOREM**. `1` and `φ` are linearly independent over `ℚ`. -/
theorem one_goldenRatio_linearIndependent_rat : LinearIndependent ℚ (![1, φ] : Fin 2 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ((g 0 : ℚ) : ℝ) + ((g 1 : ℚ) : ℝ) * φ = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, mul_one] using hg
  obtain ⟨h0, h1⟩ := rat_lindep_eq_zero h
  intro i
  fin_cases i <;> simp_all

/-- The rank-2 lattice `ℤ[φ]` of golden shell wavenumbers: the `ℤ`-span of `1` and `φ`. -/
noncomputable def goldenLattice : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (![1, φ] : Fin 2 → ℝ))

/-- **THEOREM**. Golden shells are a rank-2 lattice. Extending scalars from `ℤ` to `ℚ`, the
span of `ℤ[φ]` has dimension `2`: the lattice needs two coordinates, not one. -/
theorem goldenLattice_rank_eq_two :
    Module.finrank ℚ (Submodule.span ℚ ((goldenLattice : Set ℝ))) = 2 := by
  have h : Submodule.span ℚ ((goldenLattice : Set ℝ)) =
      Submodule.span ℚ (Set.range (![1, φ] : Fin 2 → ℝ)) := by
    rw [goldenLattice]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hx' : x ∈ Submodule.span ℤ (Set.range (![1, φ] : Fin 2 → ℝ)) := hx
      rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hx'
      obtain ⟨c, hc⟩ := hx'
      have hmem : x ∈ Submodule.span ℚ (Set.range (![1, φ] : Fin 2 → ℝ)) := by
        rw [Submodule.mem_span_range_iff_exists_fun ℚ]
        refine ⟨fun i => ((c i : ℚ)), ?_⟩
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]
        push_cast
        norm_num
      exact hmem
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.subset_span
        (s := ((Submodule.span ℤ (Set.range (![1, φ] : Fin 2 → ℝ)) : Set ℝ)))
        (Submodule.subset_span hy)
  rw [h]
  exact finrank_span_eq_card one_goldenRatio_linearIndependent_rat

/-- **THEOREM**. Every golden shell wavenumber has two integer coordinates: there are
integers `a` and `b` with `φ^n = a + b φ`. -/
theorem goldenRatio_pow_mem (n : ℕ) : ∃ a b : ℤ, φ ^ n = ((a : ℤ) : ℝ) + ((b : ℤ) : ℝ) * φ := by
  rcases n with _ | m
  · exact ⟨1, 0, by simp⟩
  · exact ⟨Nat.fib m, Nat.fib (m + 1), by push_cast; exact goldenRatio_pow_eq_fib_succ m⟩

/-- **THEOREM**. Every golden shell wavenumber lies in the lattice `ℤ[φ] = {a + b φ}`. -/
theorem goldenRatio_pow_mem_goldenLattice (n : ℕ) : φ ^ n ∈ goldenLattice := by
  obtain ⟨a, b, hab⟩ := goldenRatio_pow_mem n
  rw [goldenLattice, Submodule.mem_span_range_iff_exists_fun ℤ]
  exact ⟨![a, b], by simpa [Fin.sum_univ_two, Algebra.smul_def, mul_one] using hab.symm⟩

/-! ### Every golden triad is a Fibonacci identity -/

/-- **THEOREM**. The consecutive triads are the only exact triads among golden shells. If
`a ≤ b < c` and `φ^a + φ^b = φ^c`, then `b = a + 1` and `c = a + 2`. -/
theorem golden_triads_are_consecutive {a b c : ℕ} (hab : a ≤ b) (hbc : b < c)
    (h : φ ^ a + φ ^ b = φ ^ c) : b = a + 1 ∧ c = a + 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hbc)
  -- Divide by `φ^a`: `1 + φ^d = φ^(d + e)`, with `e ≥ 1`.
  have hdiv : 1 + φ ^ d = φ ^ (d + e) := by
    refine mul_right_cancel₀ (pow_ne_zero a Real.goldenRatio_ne_zero) ?_
    calc
      (1 + φ ^ d) * φ ^ a = φ ^ a + φ ^ a * φ ^ d := by rw [add_mul, one_mul]; ring
      _ = φ ^ a + φ ^ (a + d) := by rw [pow_add]
      _ = φ ^ (a + d + e) := h
      _ = φ ^ ((d + e) + a) := by rw [Nat.add_comm (d + e) a, Nat.add_assoc]
      _ = φ ^ (d + e) * φ ^ a := pow_add φ (d + e) a
  have he : 0 < e := by omega
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- `d = 0`: `2 = φ^e`, whose `φ`-coordinate `fib e` is zero, so `e = 0`.
    subst hd
    simp only [pow_zero, Nat.zero_add] at hdiv
    have he1 : 1 ≤ e := he
    rw [goldenRatio_pow_eq_fib_pred he1] at hdiv
    have hi := int_coords_inj (a := (Nat.fib (e - 1) : ℤ)) (b := (Nat.fib e : ℤ))
      (x := 2) (y := 0) (by norm_num at hdiv ⊢; exact hdiv.symm)
    have hf : Nat.fib e = 0 := by
      have h0 := hi.2
      simpa using h0
    have := Nat.fib_eq_zero.mp hf
    omega
  · -- `d ≥ 1`: write `d = m + 1` and compare the `φ`-coordinates, then the constant ones.
    obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    subst hm
    have hd1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have he1 : 1 ≤ m + 1 + e := by omega
    rw [goldenRatio_pow_eq_fib_pred hd1, goldenRatio_pow_eq_fib_pred he1] at hdiv
    simp only [Nat.add_sub_cancel] at hdiv
    have hme : m + 1 + e - 1 = m + e := by omega
    rw [hme] at hdiv
    have hi := int_coords_inj (a := 1 + (Nat.fib m : ℤ)) (b := (Nat.fib (m + 1) : ℤ))
      (x := (Nat.fib (m + e) : ℤ)) (y := (Nat.fib (m + 1 + e) : ℤ)) (by
        rw [Int.cast_add, Int.cast_one, add_assoc]
        exact hdiv)
    have hφc : Nat.fib (m + 1 + e) = Nat.fib (m + 1) := by
      have h0 := hi.2
      exact_mod_cast h0.symm
    -- From the `φ`-coordinate: `e = 1`, since `fib` is strictly increasing from index `2`.
    have he1 : e = 1 := by
      by_contra hne
      have hchain : Nat.fib (m + 1) < Nat.fib (m + 1) :=
        calc
          Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
          _ < Nat.fib (m + 3) := by
            simpa [Nat.add_assoc] using Nat.fib_lt_fib_succ (n := m + 2) (by omega)
          _ ≤ Nat.fib (m + 1 + e) := Nat.fib_mono (by omega)
          _ = Nat.fib (m + 1) := hφc
      exact absurd hchain (lt_irrefl _)
    -- With `e = 1`: `fib (m+2) = fib (m+1)`, while `fib (m+2) = fib m + fib (m+1)`, so `m = 0`.
    subst he1
    have hme : m + 1 + 1 = m + 2 := by omega
    rw [hme] at hφc
    have hrec : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    rw [hφc] at hrec
    have hm : Nat.fib m = 0 := by linarith
    have h0 : m = 0 := Nat.fib_eq_zero.mp hm
    subst h0
    exact ⟨rfl, by simp⟩

/-- **THEOREM**. Among golden shells with `a ≤ b < c`, the triad `φ^a + φ^b = φ^c` is exact if
and only if it is the consecutive one, `b = a + 1` and `c = a + 2`. -/
theorem golden_triad_iff_consecutive {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    φ ^ a + φ ^ b = φ ^ c ↔ b = a + 1 ∧ c = a + 2 := by
  constructor
  · exact golden_triads_are_consecutive hab hbc
  · rintro ⟨rfl, rfl⟩
    exact goldenRatio_consecutive_triad a

/-- **THEOREM**. The same for a general shell prefactor: with `k₀ ≠ 0`, an exact triad of
golden shells `k₀ φ^a`, `k₀ φ^b`, `k₀ φ^c` (`a ≤ b < c`) is consecutive. -/
theorem scaled_golden_triads_are_consecutive {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b < c) (h : k₀ * φ ^ a + k₀ * φ ^ b = k₀ * φ ^ c) :
    b = a + 1 ∧ c = a + 2 :=
  golden_triads_are_consecutive hab hbc (by rw [← mul_add] at h; exact mul_left_cancel₀ hk₀ h)

#print axioms eq_goldenRatio_of_sq_add_one
#print axioms irrational_of_sq_eq_add_one
#print axioms goldenRatio_consecutive_triad
#print axioms consecutive_triads_iff_goldenRatio
#print axioms rational_ratio_closes_no_consecutive_triad
#print axioms rational_ratio_no_triad_at
#print axioms ratio_two_no_consecutive_triad
#print axioms goldenRatio_pow_eq_fib_succ
#print axioms goldenRatio_pow_eq_fib_pred
#print axioms rat_lindep_eq_zero
#print axioms int_lindep_eq_zero
#print axioms int_coords_inj
#print axioms one_goldenRatio_linearIndependent_int
#print axioms one_goldenRatio_linearIndependent_rat
#print axioms goldenLattice_rank_eq_two
#print axioms goldenRatio_pow_mem
#print axioms goldenRatio_pow_mem_goldenLattice
#print axioms golden_triads_are_consecutive
#print axioms golden_triad_iff_consecutive
#print axioms scaled_golden_triads_are_consecutive

end Unification.ShellTriads
