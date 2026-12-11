import Unification.TimeLineMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Full alignment of the prime clocks is exponentially rare on the time line

Write `n = π(P)` and `S_P(t) = ∑_{p ≤ P} cos(t log p)`, so `|S_P| ≤ n`, with `S_P = n` only when
every clock is in phase. `alignFrac P a T` is the fraction of `t ∈ [0, T]` with `a ≤ S_P(t)`, and
`alignFracAbs P a T` the fraction with `a ≤ |S_P(t)|`.

**THEOREM** (`cos_moment_le_gaussian`). For one uniform phase `θ`,
`E cos^{2k} θ = C(2k, k) / 4^k ≤ (2k)! / (k! · 4^k)`, the `2k`-th moment of a centred Gaussian with
variance `1/2`. The moment is the number of balanced words on one clock, `C(2k, k)`, over `4^k`.

**THEOREM** (`torusMoment_le_gaussian`). `torusMoment (primeClocks P) (2k) ≤ (2k)!/(k!·2^k) · (n/2)^k`:
the sum of `n` independent phases is moment-dominated by a Gaussian of variance `n/2`. A balanced
word of length `2k + 2` is fixed by its last letter (`2n` choices), the position of a partner letter
on the same clock with the opposite sign (`2k + 1` choices) and the balanced word of length `2k`
left after removing both, so there are at most `(2k)!/k! · n^k` balanced words of length `2k`.

**THEOREM** (`torus_cosh_moment_le`). The truncated exponential moment of the torus is at most
`exp(λ² n / 4)`, the bound `I₀(λ)^n ≤ exp(λ² n / 4)` cut off at any finite order.

**THEOREM** (`alignment_tail`, `alignment_tail_abs`). For every `a > 0`,
`limsup_{T → ∞} frac_T(a) ≤ 2 · exp(−a² / n)`, and the same bound holds for the two-sided event
`a ≤ |S_P|`. At each finite `T`, Markov's inequality is applied to a truncated hyperbolic cosine
`∑_{k < K} (λ S_P)^{2k} / (2k)!`; its time average converges, by `tendsto_timeAvg_reading_pow`, to
the same truncation of the torus moments, which is at most `exp(λ² n / 4)`. Letting `K → ∞` gives
`exp(λ² n / 4) / cosh(λ a) ≤ 2 exp(λ² n / 4 − λ a)`, and `λ = 2a / n` gives `2 exp(−a² / n)`.

**THEOREM** (`alignment_fraction_exponential`). For every `c > 0`, the long-time fraction of time
with `S_P ≥ c · n` is at most `2 · exp(−c² n)`, and for fixed `c` it tends to `0` as `P → ∞`.

**BRIDGE** (Khintchine). Moments of sums of independent symmetric variables are dominated by
Gaussian moments.

**BRIDGE** (Chernoff, Hoeffding). Exponential moments and Markov's inequality give Gaussian tails
for sums of independent bounded variables; `CubeHoeffding` carries out the same pattern on the
binary cube.

**BRIDGE** (Kronecker–Weyl). The flow `t ↦ (t log p)_p` is equidistributed in the prime torus.

**THESIS**. On one time line read through many prime clocks, a state that needs every clock in
phase is exponentially rare and is never reached once the clocks are unbounded; an alignment
demanded of the whole is spread across all of them instead.
-/

namespace Unification.AlignmentRare

open Unification.TimeLineHull Unification.TimeLineMoments
open scoped BigOperators Nat
open MeasureTheory Filter

noncomputable section

open Classical

/-! ## Balanced words: one step of the recursion -/

/-- **DEFINITION**. The contribution of one letter to the exponent of the clock `p`. -/
def letterExp {s : Finset ℕ} (p : ℕ) (x : ↥s × Bool) : ℤ :=
  if ((x.1 : ℕ)) = p then signZ x.2 else 0

lemma exponent_eq_sum {s : Finset ℕ} {k : ℕ} (w : Word s k) (p : ℕ) :
    exponent s w p = ∑ i, letterExp p (w i) := rfl

lemma signZ_mul_self (b : Bool) : signZ b * signZ b = 1 := by
  cases b <;> simp [signZ]

lemma signZ_not (b : Bool) : signZ (!b) = -signZ b := by
  cases b <;> simp [signZ]

/-- A letter and its sign-flipped partner cancel. -/
lemma letterExp_cancel {s : Finset ℕ} (p : ℕ) (x : ↥s × Bool) :
    letterExp p x + letterExp p (x.1, !x.2) = 0 := by
  unfold letterExp
  by_cases h : ((x.1 : ℕ)) = p <;> simp [h, signZ_not]

/-- The exponent of a word of length `k + 2`, split into its last letter, one more letter and the
rest. -/
lemma exponent_split {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) (j : Fin (k + 1)) (p : ℕ) :
    exponent s w p = letterExp p (w (Fin.last (k + 1))) + letterExp p (Fin.init w j) +
      exponent s (Fin.removeNth j (Fin.init w)) p := by
  rw [exponent_eq_sum, exponent_eq_sum, Fin.sum_univ_castSucc,
    Fin.sum_univ_succAbove (fun i => letterExp p (w (Fin.castSucc i))) j]
  simp only [Fin.init, Fin.removeNth]
  ring

/-- In a balanced word the last letter has a partner: an earlier letter on the same clock with the
opposite sign. -/
lemma exists_partner {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) (hw : exponent s w = 0) :
    ∃ j : Fin (k + 1),
      Fin.init w j = ((w (Fin.last (k + 1))).1, !(w (Fin.last (k + 1))).2) := by
  by_contra hne
  push Not at hne
  set x := w (Fin.last (k + 1)) with hx
  have h0 : exponent s w ((x.1 : ℕ)) = 0 := by rw [hw]; rfl
  rw [exponent_eq_sum, Fin.sum_univ_castSucc] at h0
  have hlast : letterExp ((x.1 : ℕ)) (w (Fin.last (k + 1))) = signZ x.2 := by
    rw [← hx]
    simp [letterExp]
  have hterm : ∀ i : Fin (k + 1), 0 ≤ signZ x.2 * letterExp ((x.1 : ℕ)) (w i.castSucc) := by
    intro i
    unfold letterExp
    split_ifs with h
    · have hb : (w i.castSucc).2 = x.2 := by
        by_contra hb'
        apply hne i
        show w i.castSucc = (x.1, !x.2)
        refine Prod.ext (Subtype.ext h) ?_
        show (w i.castSucc).2 = !x.2
        revert hb'
        generalize (w i.castSucc).2 = c
        generalize x.2 = d
        cases c <;> cases d <;> decide
      rw [hb, signZ_mul_self]
      norm_num
    · simp
  have hsum : 0 ≤ signZ x.2 * ∑ i : Fin (k + 1), letterExp ((x.1 : ℕ)) (w i.castSucc) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => hterm i
  have heq : ∑ i : Fin (k + 1), letterExp ((x.1 : ℕ)) (w i.castSucc) = -signZ x.2 := by
    rw [hlast] at h0
    linarith
  rw [heq, mul_neg, signZ_mul_self] at hsum
  norm_num at hsum

/-- Removing the last letter and a partner from a balanced word leaves a balanced word. -/
lemma removeNth_balanced {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) (hw : exponent s w = 0)
    (j : Fin (k + 1))
    (hj : Fin.init w j = ((w (Fin.last (k + 1))).1, !(w (Fin.last (k + 1))).2)) :
    exponent s (Fin.removeNth j (Fin.init w)) = 0 := by
  funext p
  have h := exponent_split w j p
  rw [hw, hj] at h
  have hc := letterExp_cancel p (w (Fin.last (k + 1)))
  simp only [Pi.zero_apply] at h ⊢
  linarith

/-- **DEFINITION**. The partner position chosen for the last letter (any choice; `0` if none). -/
def partner {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) : Fin (k + 1) :=
  if h : ∃ j : Fin (k + 1),
      Fin.init w j = ((w (Fin.last (k + 1))).1, !(w (Fin.last (k + 1))).2)
  then Classical.choose h else 0

lemma partner_spec {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) (hw : exponent s w = 0) :
    Fin.init w (partner w) = ((w (Fin.last (k + 1))).1, !(w (Fin.last (k + 1))).2) := by
  have h := exists_partner w hw
  unfold partner
  split_ifs
  exact Classical.choose_spec h

/-- **DEFINITION**. A word of length `k + 2`, recorded as its last letter, the partner position
and the word of length `k` left after removing both. -/
def shorten {s : Finset ℕ} {k : ℕ} (w : Word s (k + 2)) :
    (↥s × Bool) × Fin (k + 1) × Word s k :=
  (w (Fin.last (k + 1)), partner w, Fin.removeNth (partner w) (Fin.init w))

/-- A balanced word is determined by its shortening. -/
lemma eq_of_shorten {s : Finset ℕ} {k : ℕ} {w₁ w₂ : Word s (k + 2)}
    (h₁ : exponent s w₁ = 0) (h₂ : exponent s w₂ = 0) (h : shorten w₁ = shorten w₂) :
    w₁ = w₂ := by
  simp only [shorten, Prod.mk.injEq] at h
  obtain ⟨hl, hp, hr⟩ := h
  have hi : Fin.init w₁ = Fin.init w₂ := by
    calc Fin.init w₁ = Fin.insertNth (partner w₁) (Fin.init w₁ (partner w₁))
          (Fin.removeNth (partner w₁) (Fin.init w₁)) :=
          (Fin.insertNth_self_removeNth _ _).symm
      _ = Fin.insertNth (partner w₂) (Fin.init w₂ (partner w₂))
          (Fin.removeNth (partner w₂) (Fin.init w₂)) := by
          rw [partner_spec w₁ h₁, partner_spec w₂ h₂, hr, hl, hp]
      _ = Fin.init w₂ := Fin.insertNth_self_removeNth _ _
  calc w₁ = Fin.snoc (Fin.init w₁) (w₁ (Fin.last (k + 1))) := (Fin.snoc_init_self (q := w₁)).symm
    _ = Fin.snoc (Fin.init w₂) (w₂ (Fin.last (k + 1))) := by rw [hi, hl]
    _ = w₂ := Fin.snoc_init_self (q := w₂)

/-- **THEOREM**. There are at most `2n(k + 1)` times as many balanced words of length `k + 2` as of
length `k`. -/
theorem card_balancedWords_succ_succ (s : Finset ℕ) (k : ℕ) :
    (balancedWords s (k + 2)).card ≤ 2 * s.card * (k + 1) * (balancedWords s k).card := by
  have hinj : Set.InjOn shorten (balancedWords s (k + 2) : Set (Word s (k + 2))) := by
    intro w₁ h₁ w₂ h₂ h
    rw [Finset.mem_coe] at h₁ h₂
    exact eq_of_shorten (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h
  have hcard := Finset.card_le_card_of_injOn (s := balancedWords s (k + 2))
    (t := (Finset.univ : Finset (↥s × Bool)) ×ˢ
      ((Finset.univ : Finset (Fin (k + 1))) ×ˢ balancedWords s k)) shorten (by
        intro w hw
        rw [Finset.mem_coe] at hw ⊢
        have hw' := (Finset.mem_filter.mp hw).2
        rw [Finset.mem_product, Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, removeNth_balanced w hw' _ (partner_spec w hw')⟩⟩) hinj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, Fintype.card_fin] at hcard
  calc (balancedWords s (k + 2)).card ≤ s.card * 2 * ((k + 1) * (balancedWords s k).card) := hcard
    _ = 2 * s.card * (k + 1) * (balancedWords s k).card := by ring

/-- **THEOREM**. Balanced words of length `2k` number at most `(2k)!/k! · n^k`. -/
theorem card_balancedWords_even_le (s : Finset ℕ) (k : ℕ) :
    (balancedWords s (2 * k)).card * k ! ≤ (2 * k)! * s.card ^ k := by
  induction k with
  | zero =>
    have h : (balancedWords s 0).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
    simpa using h
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h2]
    have hrec := card_balancedWords_succ_succ s (2 * m)
    have hf : (2 * m + 2)! = (2 * m + 2) * ((2 * m + 1) * (2 * m)!) := by
      show (2 * m + 1 + 1)! = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m)!)
      rw [Nat.factorial_succ, Nat.factorial_succ]
    calc (balancedWords s (2 * m + 2)).card * (m + 1)!
        ≤ 2 * s.card * (2 * m + 1) * (balancedWords s (2 * m)).card * (m + 1)! :=
          Nat.mul_le_mul_right _ hrec
      _ = 2 * s.card * (2 * m + 1) * (m + 1) * ((balancedWords s (2 * m)).card * m !) := by
          rw [Nat.factorial_succ]
          ring
      _ ≤ 2 * s.card * (2 * m + 1) * (m + 1) * ((2 * m)! * s.card ^ m) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 * m + 2)! * s.card ^ (m + 1) := by
          rw [hf]
          ring

/-! ## Gaussian domination of the moments -/

/-- **THEOREM**. The `2k`-th moment of `card s` independent phases is at most
`(2k)!/(k!·2^k) · (card s / 2)^k`, the `2k`-th moment of a centred Gaussian of variance
`card s / 2`. -/
theorem torusMoment_even_le (s : Finset ℕ) (k : ℕ) :
    torusMoment s (2 * k) ≤
      ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((s.card : ℝ) / 2) ^ k := by
  rw [torusMoment_eq]
  have hc : ((balancedWords s (2 * k)).card : ℝ) * (k ! : ℝ) ≤ ((2 * k)! : ℝ) * (s.card : ℝ) ^ k := by
    exact_mod_cast card_balancedWords_even_le s k
  have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hpow : ((2 ^ (2 * k) : ℕ) : ℝ) = 2 ^ k * 2 ^ k := by
    push_cast
    rw [two_mul, pow_add]
  rw [hpow, div_pow]
  calc (2 ^ k * 2 ^ k : ℝ)⁻¹ * ((balancedWords s (2 * k)).card : ℝ)
      = ((balancedWords s (2 * k)).card * (k ! : ℝ)) / ((k ! : ℝ) * 2 ^ k * 2 ^ k) := by
        field_simp
    _ ≤ (((2 * k)! : ℝ) * (s.card : ℝ) ^ k) / ((k ! : ℝ) * 2 ^ k * 2 ^ k) :=
        div_le_div_of_nonneg_right hc (by positivity)
    _ = ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((s.card : ℝ) ^ k / 2 ^ k) := by
        field_simp

/-- **THEOREM**. Gaussian domination for the prime clocks: with `n = π(P)`,
`torusMoment (primeClocks P) (2k) ≤ (2k)!/(k!·2^k) · (n/2)^k`. -/
theorem torusMoment_le_gaussian (P k : ℕ) :
    torusMoment (primeClocks P) (2 * k) ≤
      ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Nat.primeCounting P : ℝ) / 2) ^ k := by
  have h := torusMoment_even_le (primeClocks P) k
  rwa [primeClocks_card] at h

/-! ## One uniform phase -/

instance uniqueSingleton (p : ℕ) : Unique (↥({p} : Finset ℕ)) where
  default := ⟨p, Finset.mem_singleton_self p⟩
  uniq q := Subtype.ext (Finset.mem_singleton.mp q.2)

lemma exponent_singleton {p m : ℕ} (w : Word {p} m) :
    exponent {p} w = 0 ↔ (∑ i, signZ (w i).2) = 0 := by
  have hval : ∀ i, ((w i).1 : ℕ) = p := fun i => Finset.mem_singleton.mp (w i).1.property
  constructor
  · intro h
    have h1 := congrFun h p
    simp only [exponent, hval, ite_true, Pi.zero_apply] at h1
    exact h1
  · intro h
    funext q
    by_cases hq : q = p
    · rw [hq]
      simp only [exponent, hval, ite_true, Pi.zero_apply]
      exact h
    · exact exponent_eq_zero_of_not_mem _ w (by simpa using hq)

/-- **THEOREM**. On one clock the balanced words of length `2k` are the sign patterns with `k`
plus signs: there are `C(2k, k)` of them. -/
theorem card_balancedWords_singleton (p k : ℕ) :
    (balancedWords {p} (2 * k)).card = (2 * k).choose k := by
  have hc : ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).card = (2 * k).choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_bij' (fun w _ => Finset.univ.filter fun i => (w i).2 = true)
    (fun A _ => fun i => ((⟨p, Finset.mem_singleton_self p⟩ : ↥({p} : Finset ℕ)), decide (i ∈ A)))
    ?_ ?_ ?_ ?_
  · intro w hw
    have h := (exponent_singleton w).mp (Finset.mem_filter.mp hw).2
    have hs := signSum_eq_two_mul_card (fun i => (w i).2)
    rw [hs] at h
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have h' : ((Finset.univ.filter fun i => (w i).2 = true).card : ℤ) = k := by
      push_cast at h
      linarith
    exact_mod_cast h'
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [exponent_singleton]
    have hs := signSum_eq_two_mul_card (fun i : Fin (2 * k) => decide (i ∈ A))
    have hA' : (Finset.univ.filter fun i : Fin (2 * k) => decide (i ∈ A) = true) = A := by
      ext i
      simp
    rw [hA', hA.2] at hs
    rw [hs]
    push_cast
    ring
  · intro w _
    funext i
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (Finset.mem_singleton.mp (w i).1.property).symm
    · simp
  · intro A _
    ext i
    simp

/-- The torus moment of one clock is the moment of one uniform phase. -/
lemma integral_phaseCos_pow (p k : ℕ) :
    (∫ θ, phaseCos θ ^ k ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) =
      torusMoment {p} k := by
  rw [torusMoment, torusMeasure,
    ← (measurePreserving_funUnique (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (↥({p} : Finset ℕ))).integral_comp' (fun θ => phaseCos θ ^ k)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [torusReading, Fintype.sum_unique]
  rfl

/-- **THEOREM**. For one uniform phase `θ`, `E cos^{2k} θ = C(2k, k) / 4^k`, and this is at most
`(2k)! / (k! · 4^k)`, the `2k`-th moment of a centred Gaussian of variance `1/2`. -/
theorem cos_moment_le_gaussian (k : ℕ) :
    (∫ θ, phaseCos θ ^ (2 * k) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi))) =
        ((2 * k).choose k : ℝ) / 4 ^ k ∧
      ((2 * k).choose k : ℝ) / 4 ^ k ≤ ((2 * k)! : ℝ) / ((k ! : ℝ) * 4 ^ k) := by
  constructor
  · rw [integral_phaseCos_pow 2, torusMoment_eq, card_balancedWords_singleton]
    push_cast
    rw [pow_mul]
    norm_num
    ring
  · have hnat : (2 * k).choose k * k ! ≤ (2 * k)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega] at h
      calc (2 * k).choose k * k ! ≤ (2 * k).choose k * k ! * k ! :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
        _ = (2 * k)! := h
    have hreal : ((2 * k).choose k : ℝ) * (k ! : ℝ) ≤ ((2 * k)! : ℝ) := by exact_mod_cast hnat
    have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((2 * k).choose k : ℝ) * ((k ! : ℝ) * 4 ^ k)
        = (((2 * k).choose k : ℝ) * (k ! : ℝ)) * 4 ^ k := by ring
      _ ≤ ((2 * k)! : ℝ) * 4 ^ k := mul_le_mul_of_nonneg_right hreal (by positivity)

/-! ## The truncated exponential moment -/

/-- **DEFINITION**. The hyperbolic cosine cut off after `K` terms. -/
def coshTrunc (K : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range K, x ^ (2 * k) / ((2 * k)! : ℝ)

lemma coshTrunc_nonneg (K : ℕ) (x : ℝ) : 0 ≤ coshTrunc K x :=
  Finset.sum_nonneg fun k _ => div_nonneg ((even_two_mul k).pow_nonneg x) (by positivity)

lemma coshTrunc_mono (K : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ |y|) :
    coshTrunc K x ≤ coshTrunc K y := by
  unfold coshTrunc
  refine Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)
  calc x ^ (2 * k) ≤ |y| ^ (2 * k) := pow_le_pow_left₀ hx hxy _
    _ = y ^ (2 * k) := (even_two_mul k).pow_abs y

lemma one_le_coshTrunc {K : ℕ} (hK : 1 ≤ K) (x : ℝ) : 1 ≤ coshTrunc K x := by
  have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => x ^ (2 * k) / ((2 * k)! : ℝ))
    (fun k _ => div_nonneg ((even_two_mul k).pow_nonneg x) (by positivity)) h0
  simpa [coshTrunc] using h

lemma tendsto_coshTrunc (x : ℝ) :
    Tendsto (fun K => coshTrunc K x) atTop (nhds (Real.cosh x)) :=
  (Real.hasSum_cosh x).tendsto_sum_nat

/-- One term of the truncated exponential moment against the Gaussian term. -/
lemma moment_term_le (s : Finset ℕ) (lam : ℝ) (k : ℕ) :
    lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment s (2 * k) ≤
      (lam ^ 2 * (s.card : ℝ) / 4) ^ k / (k ! : ℝ) := by
  have hf : (0 : ℝ) < ((2 * k)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment s (2 * k)
      ≤ lam ^ (2 * k) / ((2 * k)! : ℝ) *
          (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((s.card : ℝ) / 2) ^ k) :=
        mul_le_mul_of_nonneg_left (torusMoment_even_le s k)
          (div_nonneg ((even_two_mul k).pow_nonneg lam) hf.le)
    _ = (lam ^ 2 * (s.card : ℝ) / 4) ^ k / (k ! : ℝ) := by
        have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
          rw [← mul_pow]
          norm_num
        rw [div_pow, div_pow, mul_pow, h4, pow_mul]
        field_simp

/-- **THEOREM**. The exponential moment of independent phases, truncated at any order, is at most
`exp(λ² n / 4)` with `n = card s`. -/
theorem torus_cosh_moment_le (s : Finset ℕ) (lam : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment s (2 * k) ≤
      Real.exp (lam ^ 2 * (s.card : ℝ) / 4) :=
  (Finset.sum_le_sum fun k _ => moment_term_le s lam k).trans
    (Real.sum_le_exp_of_nonneg (by positivity) K)

/-! ## The time line -/

/-- **DEFINITION**. The fraction of `t ∈ [0, T]` at which the reading reaches `a`. -/
def alignFrac (P : ℕ) (a T : ℝ) : ℝ :=
  (volume {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ primeReading P t}).toReal / T

/-- **DEFINITION**. The fraction of `t ∈ [0, T]` at which the reading reaches `a` in absolute
value. -/
def alignFracAbs (P : ℕ) (a T : ℝ) : ℝ :=
  (volume {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ |primeReading P t|}).toReal / T

lemma continuous_primeReading (P : ℕ) : Continuous (primeReading P) := by
  unfold primeReading
  fun_prop

lemma alignFrac_nonneg (P : ℕ) (a : ℝ) {T : ℝ} (hT : 0 < T) : 0 ≤ alignFrac P a T :=
  div_nonneg ENNReal.toReal_nonneg hT.le

lemma alignFracAbs_nonneg (P : ℕ) (a : ℝ) {T : ℝ} (hT : 0 < T) : 0 ≤ alignFracAbs P a T :=
  div_nonneg ENNReal.toReal_nonneg hT.le

lemma alignFrac_le_one (P : ℕ) (a : ℝ) {T : ℝ} (hT : 0 < T) : alignFrac P a T ≤ 1 := by
  have h : volume {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ primeReading P t} ≤ volume (Set.Icc 0 T) :=
    measure_mono fun t ht => ht.1
  rw [Real.volume_Icc, sub_zero] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hT.le] at h'
  rw [alignFrac, div_le_one hT]
  exact h'

lemma alignFrac_le_abs (P : ℕ) (a : ℝ) {T : ℝ} (hT : 0 < T) :
    alignFrac P a T ≤ alignFracAbs P a T := by
  have hsub : {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ primeReading P t} ⊆
      {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ |primeReading P t|} :=
    fun t ht => ⟨ht.1, ht.2.trans (le_abs_self _)⟩
  have hfin : volume {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ |primeReading P t|} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun t (ht : t ∈ {t : ℝ | t ∈ Set.Icc 0 T ∧
      a ≤ |primeReading P t|}) => ht.1)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (measure_mono hsub)) hT.le

lemma timeAvg_const_mul_real (c : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    timeAvg (fun t => c * f t) T = c * timeAvg f T := by
  simp only [timeAvg, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- **THEOREM**. Markov's inequality at a finite time: the fraction of `[0, T]` with `a ≤ |S_P|`,
times the truncated cosine at `λ a`, is at most the time average of the truncated cosine of
`λ S_P`. -/
theorem markov_step (P : ℕ) {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (K : ℕ) {T : ℝ}
    (hT : 0 < T) :
    alignFracAbs P a T * coshTrunc K (lam * a) ≤
      timeAvg (fun t => coshTrunc K (lam * primeReading P t)) T := by
  set A : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 T ∧ a ≤ |primeReading P t|} with hA
  set g : ℝ → ℝ := fun t => coshTrunc K (lam * primeReading P t) with hg
  have hcontR := continuous_primeReading P
  have hcont : Continuous g := by
    simp only [hg, coshTrunc]
    exact continuous_finsetSum _ fun k _ => ((continuous_const.mul hcontR).pow _).div_const _
  have hmeas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hcontR.abs.measurable)
  have hsub : A ⊆ Set.Icc 0 T := fun x hx => hx.1
  have hfin : volume A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn g (Set.Icc 0 T) volume := hcont.integrableOn_Icc
  have h1 : volume.real A • coshTrunc K (lam * a) ≤ ∫ x in A, g x :=
    setIntegral_ge_of_const_le hmeas hfin
      (fun x hx => coshTrunc_mono K (mul_nonneg hlam ha) (by
        rw [abs_mul, abs_of_nonneg hlam]
        exact mul_le_mul_of_nonneg_left hx.2 hlam))
      (hint.mono_set hsub)
  have h2 : (∫ x in A, g x) ≤ ∫ x in Set.Icc 0 T, g x :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => coshTrunc_nonneg K _)
      (Eventually.of_forall hsub)
  have h3 : (∫ x in Set.Icc 0 T, g x) = T * timeAvg g T := by
    rw [integral_Icc_eq_integral_Ioc, timeAvg, intervalIntegral.integral_of_le hT.le, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [alignFracAbs, div_mul_eq_mul_div, div_le_iff₀ hT]
  calc (volume A).toReal * coshTrunc K (lam * a)
      = volume.real A • coshTrunc K (lam * a) := by rw [measureReal_def, smul_eq_mul]
    _ ≤ ∫ x in Set.Icc 0 T, g x := h1.trans h2
    _ = T * timeAvg g T := h3
    _ = timeAvg g T * T := mul_comm _ _

/-- **THEOREM**. The time average of the truncated cosine of `λ S_P` converges to the same
truncation of the torus moments. -/
theorem tendsto_timeAvg_coshTrunc (P K : ℕ) (lam : ℝ) :
    Tendsto (fun T => timeAvg (fun t => coshTrunc K (lam * primeReading P t)) T) atTop
      (nhds (∑ k ∈ Finset.range K,
        lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment (primeClocks P) (2 * k))) := by
  have hcontR := continuous_primeReading P
  have hfun : (fun t => coshTrunc K (lam * primeReading P t)) =
      fun t => ∑ k ∈ Finset.range K, lam ^ (2 * k) / ((2 * k)! : ℝ) * primeReading P t ^ (2 * k) := by
    funext t
    unfold coshTrunc
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  rw [hfun]
  refine tendsto_timeAvg_sum (Finset.range K)
    (fun k t => lam ^ (2 * k) / ((2 * k)! : ℝ) * primeReading P t ^ (2 * k))
    (fun k => lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment (primeClocks P) (2 * k))
    (fun k _ => continuous_const.mul (hcontR.pow _)) (fun k _ => ?_)
  have h := (tendsto_timeAvg_reading_pow P (2 * k)).const_mul (lam ^ (2 * k) / ((2 * k)! : ℝ))
  have he : (fun T => timeAvg (fun t => lam ^ (2 * k) / ((2 * k)! : ℝ) * primeReading P t ^ (2 * k)) T) =
      fun T => lam ^ (2 * k) / ((2 * k)! : ℝ) * timeAvg (fun t => primeReading P t ^ (2 * k)) T :=
    funext fun T => timeAvg_const_mul_real _ _ T
  exact he ▸ h

/-- A real function, eventually nonnegative and eventually below `c + ε` for every `ε > 0`, has
limsup at most `c`. -/
lemma limsup_le_of_forall {u : ℝ → ℝ} (h0 : ∀ᶠ T in atTop, 0 ≤ u T) {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ T in atTop, u T ≤ c + ε) : limsup u atTop ≤ c :=
  le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop h0) (h ε hε)

/-- The eventual two-sided tail bound: for every `ε > 0` and all large `T`, the fraction of
`[0, T]` with `a ≤ |S_P|` is at most `2 exp(−a²/n) + ε`. -/
lemma eventually_alignFracAbs_le (P : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, alignFracAbs P a T ≤
      2 * Real.exp (-(a ^ 2 / (Nat.primeCounting P : ℝ))) + ε := by
  set n : ℝ := (Nat.primeCounting P : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set lam : ℝ := 2 * a / n with hlamdef
  have hlam : 0 ≤ lam := div_nonneg (by linarith) hn0
  have hid : lam ^ 2 * n / 4 - lam * a = -(a ^ 2 / n) := by
    rcases hn0.eq_or_lt with h | h
    · rw [hlamdef, ← h]
      simp
    · have hne : n ≠ 0 := h.ne'
      rw [hlamdef]
      field_simp
      ring
  have hB : Real.exp (lam ^ 2 * n / 4) / Real.cosh (lam * a) ≤ 2 * Real.exp (-(a ^ 2 / n)) := by
    have hc : Real.exp (lam * a) / 2 ≤ Real.cosh (lam * a) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(lam * a))]
    rw [div_le_iff₀ (Real.cosh_pos _)]
    calc Real.exp (lam ^ 2 * n / 4) = Real.exp (-(a ^ 2 / n)) * Real.exp (lam * a) := by
          rw [← Real.exp_add]
          congr 1
          linarith
      _ = 2 * Real.exp (-(a ^ 2 / n)) * (Real.exp (lam * a) / 2) := by ring
      _ ≤ 2 * Real.exp (-(a ^ 2 / n)) * Real.cosh (lam * a) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
  set B : ℝ := Real.exp (lam ^ 2 * n / 4) / Real.cosh (lam * a) with hBdef
  have hK : ∀ᶠ K in atTop, Real.exp (lam ^ 2 * n / 4) / coshTrunc K (lam * a) < B + ε / 2 :=
    (tendsto_const_nhds.div (tendsto_coshTrunc (lam * a)) (Real.cosh_pos _).ne').eventually
      (Iio_mem_nhds (by linarith))
  obtain ⟨K, hK1, hKlt⟩ := ((eventually_ge_atTop 1).and hK).exists
  have hg1 : 1 ≤ coshTrunc K (lam * a) := one_le_coshTrunc hK1 _
  have hgpos : 0 < coshTrunc K (lam * a) := by linarith
  set E : ℝ := ∑ k ∈ Finset.range K,
    lam ^ (2 * k) / ((2 * k)! : ℝ) * torusMoment (primeClocks P) (2 * k) with hEdef
  have hEK : E ≤ Real.exp (lam ^ 2 * n / 4) := by
    have h := torus_cosh_moment_le (primeClocks P) lam K
    rwa [primeClocks_card] at h
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_timeAvg_coshTrunc P K lam).eventually (Iio_mem_nhds
      (show E < E + ε / 2 by linarith))] with T hT hlt
  have hm := markov_step P ha.le hlam K hT
  have h1 : alignFracAbs P a T ≤ (Real.exp (lam ^ 2 * n / 4) + ε / 2) / coshTrunc K (lam * a) := by
    rw [le_div_iff₀ hgpos]
    linarith
  have h2 : ε / 2 / coshTrunc K (lam * a) ≤ ε / 2 := div_le_self (by linarith) hg1
  calc alignFracAbs P a T
      ≤ (Real.exp (lam ^ 2 * n / 4) + ε / 2) / coshTrunc K (lam * a) := h1
    _ = Real.exp (lam ^ 2 * n / 4) / coshTrunc K (lam * a) + ε / 2 / coshTrunc K (lam * a) :=
        add_div _ _ _
    _ ≤ 2 * Real.exp (-(a ^ 2 / n)) + ε := by linarith

/-! ## The theorems -/

/-- **THEOREM**. Two-sided alignment tail: for every `a > 0`, the long-time fraction of time with
`a ≤ |S_P|` is at most `2 · exp(−a² / n)`, `n = π(P)`. -/
theorem alignment_tail_abs (P : ℕ) {a : ℝ} (ha : 0 < a) :
    limsup (fun T => alignFracAbs P a T) atTop ≤
      2 * Real.exp (-(a ^ 2 / (Nat.primeCounting P : ℝ))) :=
  limsup_le_of_forall ((eventually_gt_atTop 0).mono fun _ hT => alignFracAbs_nonneg P a hT)
    fun _ hε => eventually_alignFracAbs_le P ha hε

/-- **THEOREM**. Alignment tail: for every `a > 0`,
`limsup_{T → ∞} (1/T) · |{t ∈ [0, T] : S_P(t) ≥ a}| ≤ 2 · exp(−a² / n)`, `n = π(P)`. -/
theorem alignment_tail (P : ℕ) {a : ℝ} (ha : 0 < a) :
    limsup (fun T => alignFrac P a T) atTop ≤
      2 * Real.exp (-(a ^ 2 / (Nat.primeCounting P : ℝ))) :=
  limsup_le_of_forall ((eventually_gt_atTop 0).mono fun _ hT => alignFrac_nonneg P a hT)
    fun _ hε => by
      filter_upwards [eventually_gt_atTop 0, eventually_alignFracAbs_le P ha hε] with T hT h
      exact (alignFrac_le_abs P a hT).trans h

/-- **THEOREM**. For every `c > 0` and every `P`, the long-time fraction of time with
`S_P ≥ c · n` is at most `2 · exp(−c² n)`, `n = π(P)`. -/
theorem alignment_fraction_le {c : ℝ} (hc : 0 < c) (P : ℕ) :
    limsup (fun T => alignFrac P (c * Nat.primeCounting P) T) atTop ≤
      2 * Real.exp (-(c ^ 2 * Nat.primeCounting P)) := by
  rcases (Nat.cast_nonneg (Nat.primeCounting P) : (0 : ℝ) ≤ _).eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine limsup_le_of_forall ((eventually_gt_atTop 0).mono fun _ hT => alignFrac_nonneg P 0 hT)
      fun ε hε => ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    linarith [alignFrac_le_one P 0 hT]
  · have ha : 0 < c * (Nat.primeCounting P : ℝ) := mul_pos hc h
    have htail := alignment_tail P ha
    have e : (c * (Nat.primeCounting P : ℝ)) ^ 2 / (Nat.primeCounting P : ℝ) =
        c ^ 2 * (Nat.primeCounting P : ℝ) := by
      field_simp
    rwa [e] at htail

/-- **THEOREM**. Full alignment is exponentially rare: for every `c > 0` the long-time fraction of
time with `S_P ≥ c · π(P)` is at most `2 · exp(−c² π(P))`, so it falls exponentially as clocks are
added, and for fixed `c` it tends to `0` as `P → ∞`. -/
theorem alignment_fraction_exponential {c : ℝ} (hc : 0 < c) :
    (∀ P : ℕ, limsup (fun T => alignFrac P (c * Nat.primeCounting P) T) atTop ≤
        2 * Real.exp (-(c ^ 2 * Nat.primeCounting P))) ∧
      Tendsto (fun P : ℕ => limsup (fun T => alignFrac P (c * Nat.primeCounting P) T) atTop)
        atTop (nhds 0) := by
  refine ⟨alignment_fraction_le hc, ?_⟩
  have hup : Tendsto (fun P : ℕ => 2 * Real.exp (-(c ^ 2 * Nat.primeCounting P))) atTop
      (nhds 0) := by
    have h1 : Tendsto (fun P : ℕ => c ^ 2 * (Nat.primeCounting P : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop
        (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    rw [mul_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun P => ?_)
    (alignment_fraction_le hc)
  exact le_limsup_of_frequently_le
    ((eventually_gt_atTop 0).mono fun _ hT => alignFrac_nonneg P _ hT).frequently
    (isBoundedUnder_of_eventually_le
      ((eventually_gt_atTop 0).mono fun _ hT => alignFrac_le_one P _ hT))

#print axioms card_balancedWords_succ_succ
#print axioms card_balancedWords_even_le
#print axioms torusMoment_even_le
#print axioms torusMoment_le_gaussian
#print axioms card_balancedWords_singleton
#print axioms cos_moment_le_gaussian
#print axioms torus_cosh_moment_le
#print axioms markov_step
#print axioms tendsto_timeAvg_coshTrunc
#print axioms alignment_tail_abs
#print axioms alignment_tail
#print axioms alignment_fraction_le
#print axioms alignment_fraction_exponential

end

end Unification.AlignmentRare

/-!
## REPORT

Everything in the brief is proved, with zero `sorry`, zero `native_decide` and no new axioms.
Differences from the wording of the brief:

* `alignment_tail`: the explicit constant is `C = 2`, so the bound is `2 · exp(−a² / n)`. The factor
  `2` comes from `cosh(λa) ≥ e^{λa} / 2`: only even moments are used, so the route bounds the
  two-sided event `a ≤ |S_P|` (`alignment_tail_abs`) and the one-sided bound follows from it.
* The exponential moment is used in truncated form (`torus_cosh_moment_le`: every truncation of
  `E cosh(λ S)` over the torus is at most `exp(λ² n / 4)`), because the time averages converge one
  moment at a time; `I₀(λ)^n` itself is not formed.
* `cos_moment_le_gaussian` states the uniform phase as `θ ∈ ℝ / 2πℤ` with the normalised Haar
  measure and `phaseCos θ = cos θ` (`phaseCos_coe`).
* `alignment_fraction_exponential` holds for every `c > 0`; the brief's restriction `c ≤ 1` is not
  needed (for `c > 1` the event is empty). The case `π(P) = 0` is included: there `a = 0` and the
  bound reads `limsup ≤ 2`.
* `frac_T` is `alignFrac P a T = |{t ∈ [0, T] : a ≤ S_P(t)}| / T`, with `|·|` Lebesgue measure.
* The brief's build line names `Unification.JointPeriod`; this module was built as
  `Unification.AlignmentRare`.
-/
