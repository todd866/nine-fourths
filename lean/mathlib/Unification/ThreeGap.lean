import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Three gaps

**THEOREM**. For a real step `α` and `N ≥ 1`, the points `k·α` on the circle, `k < N`, cut the
circle into arcs of at most three lengths. If three lengths occur, the largest is the sum of the
other two.

**THEOREM**. For the golden step `α = φ − 1` and `N = fib n` with `n ≥ 3`, there are exactly two
lengths, and the larger is `φ` times the smaller.

**BRIDGE**. Steinhaus conjectured the three-gap theorem; Sós (1958) and Świerczkowski (1959)
proved it.

**BRIDGE**. Phyllotaxis reads the same gaps as leaves spaced by the golden angle.

**THESIS**. A clock stepping by the golden fraction spreads its visits over the cycle as evenly as
any irrational can.

## REPORT

`three_gap` gives `δ > 0` and `ε > 0` such that every forward gap equals `δ`, `ε`, or `δ + ε`,
and `max δ ε < δ + ε`. The third length is the sum of the other two, so when `δ ≠ ε` and all
three values occur, they are the three lengths and the largest is the sum of the other two.
`golden_gaps` starts at `n ≥ 3`: `fib 1 = fib 2 = 1` is a single arc of length 1. For `n ≥ 3`
it states two lengths, the larger `φ` times the smaller; the proof takes them to be
`psiAbs ^ (n - 1)` and `psiAbs ^ (n - 2)`, which the statement itself does not fix. Cassini's identity, the same one as `FareyLocks.cassini_pred`, sends the nearest hits to
`fib (n - 1)` and `fib (n - 2)`. Those indices sum to `fib n`, so the third Steinhaus length does
not occur. The step size uses `Real.fib_succ_sub_goldenRatio_mul_fib`.
-/

noncomputable section

namespace Unification.ThreeGap

open Classical
open scoped goldenRatio

/-- Position of step `k` on the circle `ℝ/ℤ`. -/
def phase (α : ℝ) (k : ℕ) : ℝ := Int.fract ((k : ℝ) * α)

/-- Forward distance on the circle from step `k` to step `j`. -/
def phaseDist (α : ℝ) (k j : ℕ) : ℝ := Int.fract (phase α j - phase α k)

/-- There is a step `j < N` whose position differs from step `k`. -/
def hasOther (α : ℝ) (N k : ℕ) : Prop :=
  ∃ j, j < N ∧ phase α j ≠ phase α k

theorem phase_zero (α : ℝ) : phase α 0 = 0 := by
  simp [phase]

theorem phase_nonneg (α : ℝ) (k : ℕ) : 0 ≤ phase α k :=
  Int.fract_nonneg _

theorem phase_lt_one (α : ℝ) (k : ℕ) : phase α k < 1 :=
  Int.fract_lt_one _

/-- **THEOREM**. Stepping forward by `m` moves the phase by `phase α m`. -/
theorem phaseDist_add (α : ℝ) (k m : ℕ) : phaseDist α k (k + m) = phase α m := by
  unfold phaseDist phase
  rw [Int.fract_fract_sub_fract]
  congr 1
  simp only [Nat.cast_add]
  ring

theorem phaseDist_of_le (α : ℝ) {k i : ℕ} (hik : k ≤ i) :
    phaseDist α k i = phase α (i - k) := by
  have h := phaseDist_add α k (i - k)
  rwa [Nat.add_sub_of_le hik] at h

/-- **THEOREM**. Stepping backward by `k - j` crosses the cut, so the forward distance is the
complement of that phase. -/
theorem phaseDist_sub (α : ℝ) {k j : ℕ} (hjk : j < k) (hne : phase α (k - j) ≠ 0) :
    phaseDist α k j = 1 - phase α (k - j) := by
  have hne' : Int.fract (((k - j : ℕ) : ℝ) * α) ≠ 0 := by
    simpa [phase] using hne
  unfold phaseDist phase
  rw [Int.fract_fract_sub_fract]
  have hdiff : (j : ℝ) * α - (k : ℝ) * α = -(((k - j : ℕ) : ℝ) * α) := by
    rw [Nat.cast_sub (Nat.le_of_lt hjk)]
    ring
  rw [hdiff, Int.fract_neg hne']

/-- **THEOREM**. The phase of a difference is the fractional part of the phase difference. -/
theorem phase_sub (α : ℝ) {p q : ℕ} (h : q ≤ p) :
    phase α (p - q) = Int.fract (phase α p - phase α q) := by
  unfold phase
  rw [Nat.cast_sub h]
  have hmul : ((p : ℝ) - (q : ℝ)) * α = (p : ℝ) * α - (q : ℝ) * α := by ring
  rw [hmul, ← Int.fract_fract_sub_fract]

theorem phase_eq_zero_of_add {α : ℝ} {k m : ℕ} (h : phase α (k + m) = phase α k) :
    phase α m = 0 := by
  have hsub : phase α (k + m - k) = 0 := by
    rw [phase_sub α (Nat.le_add_right k m), h, sub_self, Int.fract_zero]
  rwa [Nat.add_sub_cancel_left] at hsub

theorem phase_eq_zero_of_sub {α : ℝ} {k m : ℕ} (hm : m ≤ k)
    (h : phase α (k - m) = phase α k) : phase α m = 0 := by
  have hsub : phase α (k - (k - m)) = 0 := by
    rw [phase_sub α (Nat.sub_le _ _), h, sub_self, Int.fract_zero]
  have : k - (k - m) = m := Nat.sub_sub_self hm
  rwa [this] at hsub

theorem fract_sub_of_phase_eq (α : ℝ) {j i : ℕ} (h : phase α j = phase α i) :
    Int.fract ((j : ℝ) * α - (i : ℝ) * α) = 0 := by
  rw [← Int.fract_fract_sub_fract]
  unfold phase at h
  rw [h, sub_self, Int.fract_zero]

/-- **THEOREM**. If no positive step before `N` lands on `0`, the steps `k < N` have distinct
phases. -/
theorem phase_injective_of_noReturn {α : ℝ} {N : ℕ}
    (hret : ∀ k, 1 ≤ k → k < N → phase α k ≠ 0) {i j : ℕ}
    (hi : i < N) (hj : j < N) (hij : phase α i = phase α j) : i = j := by
  wlog hijle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (le_of_not_ge hijle)).symm
  have hph : phase α (j - i) = 0 := by
    rw [phase_sub α hijle, hij, sub_self, Int.fract_zero]
  by_cases heq : i = j
  · exact heq
  · exact absurd hph (hret (j - i) (by omega) (by omega))

/-- **THEOREM**. Adding a whole number of return steps does not move the phase. -/
theorem phase_add_period {α : ℝ} {d : ℕ} (hper : phase α d = 0) (q r : ℕ) :
    phase α (q * d + r) = phase α r := by
  unfold phase at hper ⊢
  have hdα : (d : ℝ) * α = ↑⌊(d : ℝ) * α⌋ := by
    have h := Int.floor_add_fract ((d : ℝ) * α)
    rw [hper, add_zero] at h
    exact h.symm
  have hmul : ((q * d + r : ℕ) : ℝ) * α =
      (r : ℝ) * α + ((q : ℤ) : ℝ) * (Int.floor ((d : ℝ) * α) : ℝ) := by
    calc
      ((q * d + r : ℕ) : ℝ) * α = (q : ℝ) * ((d : ℝ) * α) + (r : ℝ) * α := by
        simp only [Nat.cast_add, Nat.cast_mul]
        ring
      _ = (q : ℝ) * (Int.floor ((d : ℝ) * α) : ℝ) + (r : ℝ) * α := by
        nth_rw 1 [hdα]
      _ = ((q : ℤ) : ℝ) * (Int.floor ((d : ℝ) * α) : ℝ) + (r : ℝ) * α := by
        rw [← Int.cast_natCast q]
      _ = (r : ℝ) * α + ((q : ℤ) : ℝ) * (Int.floor ((d : ℝ) * α) : ℝ) := by
        ring
  rw [hmul, ← Int.cast_mul, Int.fract_add_intCast]

theorem phase_mod {α : ℝ} {d : ℕ} (_hd : 0 < d) (hper : phase α d = 0) (k : ℕ) :
    phase α k = phase α (k % d) := by
  have h := phase_add_period hper (k / d) (k % d)
  rw [Nat.mul_comm] at h
  simpa [Nat.div_add_mod k d] using h

theorem phaseDist_congr {α : ℝ} {k j k' j' : ℕ}
    (hk : phase α k = phase α k') (hj : phase α j = phase α j') :
    phaseDist α k j = phaseDist α k' j' := by
  simp [phaseDist, hk, hj]

/-- **THEOREM**. Among the steps whose phase differs from `k`, some forward distance is minimal. -/
theorem exists_gap_witness (α : ℝ) (N k : ℕ) (h : hasOther α N k) :
    ∃ j, j < N ∧ phase α j ≠ phase α k ∧
      ∀ i, i < N → phase α i ≠ phase α k → phaseDist α k j ≤ phaseDist α k i := by
  classical
  let T : Set ℕ := {j | j < N ∧ phase α j ≠ phase α k}
  have hfin : T.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (Finset.range N)) ?_
    intro j hj
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1)
  have hne : T.Nonempty := by
    obtain ⟨j, hj, hne⟩ := h
    exact ⟨j, hj, hne⟩
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image T (fun j => phaseDist α k j) hfin hne
  exact ⟨j, hj.1, hj.2, fun i hi hne' => hmin i ⟨hi, hne'⟩⟩

/-- Forward gap at step `k` among the `N` points. A lone point leaves the whole circle. -/
noncomputable def gapAt (α : ℝ) (N k : ℕ) : ℝ :=
  if h : hasOther α N k then
    phaseDist α k (Classical.choose (exists_gap_witness α N k h))
  else
    1

theorem gapAt_of_unique {α : ℝ} {N k : ℕ} (h : ¬ hasOther α N k) : gapAt α N k = 1 := by
  simp [gapAt, h]

/-- **THEOREM**. A value that is achieved and no larger than every other forward distance is the
gap. -/
theorem gapAt_eq_of_is_min {α : ℝ} {N k : ℕ} {g : ℝ}
    (hex : ∃ j, j < N ∧ phase α j ≠ phase α k ∧ phaseDist α k j = g)
    (hle : ∀ j, j < N → phase α j ≠ phase α k → g ≤ phaseDist α k j) :
    gapAt α N k = g := by
  have hne : hasOther α N k := by
    obtain ⟨j, hj, hjne, _⟩ := hex
    exact ⟨j, hj, hjne⟩
  simp only [gapAt, hne, dite_true]
  set j := Classical.choose (exists_gap_witness α N k hne) with hjdef
  obtain ⟨hjN, hjne, hjmin⟩ := Classical.choose_spec (exists_gap_witness α N k hne)
  have hgj : g ≤ phaseDist α k j := hle j hjN hjne
  obtain ⟨i, hiN, hine, hig⟩ := hex
  have hji : phaseDist α k j ≤ phaseDist α k i := hjmin i hiN hine
  linarith

/-- **THEOREM**. A return at `d` makes the gap at `k` the gap of the residue `k % d`. -/
theorem gapAt_period {α : ℝ} {d N k : ℕ} (hd : 0 < d) (hper : phase α d = 0)
    (_hk : k < N) (hdN : d ≤ N) : gapAt α N k = gapAt α d (k % d) := by
  set r := k % d with hr
  have hrN : r < d := Nat.mod_lt _ hd
  have hphase : phase α k = phase α r := by
    simpa [hr] using phase_mod hd hper k
  by_cases hother : hasOther α N k
  · have hother' : hasOther α d r := by
      obtain ⟨j, hj, hne⟩ := hother
      refine ⟨j % d, Nat.mod_lt _ hd, ?_⟩
      intro heq
      apply hne
      calc
        phase α j = phase α (j % d) := phase_mod hd hper j
        _ = phase α r := heq
        _ = phase α k := hphase.symm
    have hspec := Classical.choose_spec (exists_gap_witness α N k hother)
    have hspec' := Classical.choose_spec (exists_gap_witness α d r hother')
    simp only [gapAt, hother, hother', dite_true]
    set jN := Classical.choose (exists_gap_witness α N k hother)
    set jD := Classical.choose (exists_gap_witness α d r hother')
    obtain ⟨hjN, hjNne, hjNmin⟩ := hspec
    obtain ⟨hjD, hjDne, hjDmin⟩ := hspec'
    have hdistN : phaseDist α k jN = phaseDist α r (jN % d) := by
      apply phaseDist_congr hphase
      exact phase_mod hd hper jN
    have hmem : phase α (jN % d) ≠ phase α r := by
      intro heq
      apply hjNne
      calc
        phase α jN = phase α (jN % d) := phase_mod hd hper jN
        _ = phase α r := heq
        _ = phase α k := hphase.symm
    have hle1 : phaseDist α r jD ≤ phaseDist α r (jN % d) :=
      hjDmin _ (Nat.mod_lt _ hd) hmem
    have hdistD : phaseDist α k jD = phaseDist α r jD :=
      phaseDist_congr hphase rfl
    have hmemD : phase α jD ≠ phase α k := by
      intro heq
      apply hjDne
      calc
        phase α jD = phase α k := heq
        _ = phase α r := hphase
    have hle2 : phaseDist α k jN ≤ phaseDist α k jD := hjNmin _ (lt_of_lt_of_le hjD hdN) hmemD
    linarith
  · have hother' : ¬ hasOther α d r := by
      intro ⟨i, hi, hne⟩
      apply hother
      refine ⟨i, lt_of_lt_of_le hi hdN, ?_⟩
      intro heq
      apply hne
      calc
        phase α i = phase α k := heq
        _ = phase α r := hphase
    simp [gapAt, hother, hother']

/-- **THEOREM**. A return before `N` has a least positive index. -/
theorem exists_minimal_return {α : ℝ} {N : ℕ}
    (h : ∃ k, 1 ≤ k ∧ k < N ∧ phase α k = 0) :
    ∃ d, 1 ≤ d ∧ d < N ∧ phase α d = 0 ∧ ∀ k, 1 ≤ k → k < d → phase α k ≠ 0 := by
  classical
  obtain ⟨k0, hk0⟩ := h
  let T : Set ℕ := {k | 1 ≤ k ∧ k < N ∧ phase α k = 0}
  have hfin : T.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (Finset.range N)) ?_
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk.2.1)
  have hne : T.Nonempty := ⟨k0, hk0⟩
  obtain ⟨d, hd, hmin⟩ := Set.exists_min_image T id hfin hne
  refine ⟨d, hd.1, hd.2.1, hd.2.2, ?_⟩
  intro m hm1 hmd hzero
  have hmN : m < N := lt_trans hmd hd.2.1
  have hmT : m ∈ T := ⟨hm1, hmN, hzero⟩
  have hle : d ≤ m := hmin m hmT
  omega

/-- **THEOREM**. With no earlier return, every forward gap equals the least positive phase `δ`,
the least complementary phase `ε`, or `δ + ε`. -/
theorem noReturn_gap_trichotomy (α : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hret : ∀ k, 1 ≤ k → k < N → phase α k ≠ 0) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ max δ ε < δ + ε ∧
      ∀ k < N, gapAt α N k = δ ∨ gapAt α N k = ε ∨ gapAt α N k = δ + ε := by
  have hIcc : (Finset.Icc 1 (N - 1)).Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hamin⟩ :=
    Finset.exists_min_image (Finset.Icc 1 (N - 1)) (phase α) hIcc
  obtain ⟨b, hb, hbmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 (N - 1)) (phase α) hIcc
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N - 1 := (Finset.mem_Icc.mp ha).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hbN : b ≤ N - 1 := (Finset.mem_Icc.mp hb).2
  have haLt : a < N := by omega
  have hbLt : b < N := by omega
  set δ : ℝ := phase α a
  set γ : ℝ := phase α b
  set ε : ℝ := 1 - γ
  have hεdef : ε = 1 - γ := rfl
  have hδdef : δ = phase α a := rfl
  have hγdef : γ = phase α b := rfl
  have hδpos : 0 < δ := lt_of_le_of_ne' (phase_nonneg α a) (hret a ha1 haLt)
  have hγlt : γ < 1 := phase_lt_one α b
  have hεpos : 0 < ε := by
    have : γ < 1 := hγlt
    dsimp [ε]
    linarith
  have hδleγ : δ ≤ γ := hamin b hb
  have hinj : ∀ {i j : ℕ}, i < N → j < N → phase α i = phase α j → i = j :=
    fun hi hj => phase_injective_of_noReturn hret hi hj
  have hmem : ∀ {m : ℕ}, 1 ≤ m → m ≤ N - 1 → m ∈ Finset.Icc 1 (N - 1) :=
    fun hm1 hmN => Finset.mem_Icc.mpr ⟨hm1, hmN⟩
  have hsum_ge : N ≤ a + b := by
    by_contra hlt
    have hlt' : a + b < N := by omega
    have hcmem : a + b ∈ Finset.Icc 1 (N - 1) := hmem (by omega) (by omega)
    have hphase : phase α (a + b) = Int.fract (δ + γ) := by
      have hδ : δ = Int.fract ((a : ℝ) * α) := by simp [δ, phase]
      have hγ : γ = Int.fract ((b : ℝ) * α) := by simp [γ, phase]
      rw [hδ, hγ]
      unfold phase
      rw [Nat.cast_add]
      have hmul : ((a : ℝ) + (b : ℝ)) * α = (a : ℝ) * α + (b : ℝ) * α := by ring
      rw [hmul, ← Int.fract_fract_add_fract]
    have hsum : δ + γ = 1 + (δ - ε) := by
      dsimp [ε]
      ring
    rcases lt_trichotomy δ ε with hltδ | heq | hgtδ
    · have hlt1 : δ + γ < 1 := by linarith [hsum]
      have hnn : 0 ≤ δ + γ := by linarith [phase_nonneg α a, phase_nonneg α b]
      have hph : phase α (a + b) = δ + γ := by
        rw [hphase, Int.fract_eq_self.mpr ⟨hnn, hlt1⟩]
      have hle : phase α (a + b) ≤ γ := hbmax _ hcmem
      linarith
    · have hone : δ + γ = 1 := by linarith [hsum, heq]
      have hph : phase α (a + b) = 0 := by
        rw [hphase, hone, Int.fract_one]
      exact hret (a + b) (by omega) (by omega) hph
    · have hgt1 : 1 ≤ δ + γ := by linarith [hsum]
      have hlt2 : δ + γ < 2 := by
        linarith [phase_lt_one α a, phase_lt_one α b]
      have hfl : ⌊δ + γ⌋ = 1 := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · exact_mod_cast hgt1
        · exact_mod_cast hlt2
      have hph : phase α (a + b) = δ + γ - 1 := by
        rw [hphase, Int.fract, hfl]
        push_cast
        ring
      have hge : δ ≤ phase α (a + b) := hamin _ hcmem
      linarith
  have hpos_step : ∀ m, 1 ≤ m → m < a → δ + ε ≤ phase α m := by
    intro m hm1 hma
    by_contra hlt
    have hlt' : phase α m < δ + ε := by linarith
    have hmN : m ≤ N - 1 := by omega
    have hge : δ ≤ phase α m := hamin m (hmem hm1 hmN)
    have hgt : δ < phase α m := by
      apply lt_of_le_of_ne hge
      intro heq
      have : m = a := hinj (by omega) haLt (heq.symm.trans (by simp [δ]))
      omega
    have hph : phase α (a - m) = δ - phase α m + 1 := by
      rw [phase_sub α (Nat.le_of_lt hma)]
      have hfloor : ⌊δ - phase α m⌋ = -1 := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · have hlo : -1 ≤ δ - phase α m := by
            linarith [phase_lt_one α m, hδpos]
          exact_mod_cast hlo
        · have hhi : δ - phase α m < 0 := by linarith [hgt]
          exact_mod_cast hhi
      rw [Int.fract, hfloor]
      simp only [δ]
      push_cast
      ring
    have hbig : γ < phase α (a - m) := by
      rw [hph]
      linarith [hεdef, hlt']
    have hle : phase α (a - m) ≤ γ := by
      have hm' : 1 ≤ a - m := by omega
      have hmN' : a - m ≤ N - 1 := by omega
      exact hbmax _ (hmem hm' hmN')
    linarith
  have hneg_step : ∀ m, 1 ≤ m → m < b → δ + ε ≤ 1 - phase α m := by
    intro m hm1 hmb
    by_contra hlt
    have hlt' : 1 - phase α m < δ + ε := by linarith
    have hmN : m ≤ N - 1 := by omega
    have hleγ : phase α m ≤ γ := hbmax m (hmem hm1 hmN)
    have hltγ : phase α m < γ := by
      apply lt_of_le_of_ne hleγ
      intro heq
      have : m = b := hinj (by omega) hbLt (heq.trans (by simp [γ]))
      omega
    have hph : phase α (b - m) = γ - phase α m := by
      rw [phase_sub α (Nat.le_of_lt hmb)]
      apply Int.fract_eq_self.mpr
      constructor <;> linarith [phase_nonneg α m]
    have hsmall : phase α (b - m) < δ := by
      rw [hph]
      linarith [hεdef, hlt']
    have hm' : 1 ≤ b - m := by omega
    have hmN' : b - m ≤ N - 1 := by omega
    have hge : δ ≤ phase α (b - m) := hamin _ (hmem hm' hmN')
    linarith
  have hmax : max δ ε < δ + ε := max_lt (by linarith) (by linarith)
  refine ⟨δ, ε, hδpos, hεpos, hmax, ?_⟩
  intro k hk
  by_cases hka : k + a < N
  · left
    have hkb : k < b := by omega
    apply gapAt_eq_of_is_min
    · refine ⟨k + a, hka, ?_, phaseDist_add α k a⟩
      intro heq
      exact hret a ha1 haLt (phase_eq_zero_of_add heq)
    · intro i hi hine
      by_cases hik : k ≤ i
      · have hne : i ≠ k := by
          intro heq
          apply hine
          subst heq
          rfl
        have hm1 : 1 ≤ i - k := by omega
        have hmN : i - k ≤ N - 1 := by omega
        rw [phaseDist_of_le α hik]
        exact hamin _ (hmem hm1 hmN)
      · have hik' : i < k := by omega
        have hm1 : 1 ≤ k - i := by omega
        have hmlb : k - i < b := by omega
        have hne0 : phase α (k - i) ≠ 0 := hret _ hm1 (by omega)
        rw [phaseDist_sub α hik' hne0]
        have hge : δ + ε ≤ 1 - phase α (k - i) := hneg_step _ hm1 hmlb
        linarith
  · by_cases hkb : b ≤ k
    · right; left
      apply gapAt_eq_of_is_min
      · refine ⟨k - b, by omega, ?_, ?_⟩
        · intro heq
          exact hret b hb1 hbLt (phase_eq_zero_of_sub hkb heq)
        · have hj : k - b < k := Nat.sub_lt_of_pos_le hb1 hkb
          have hstep : k - (k - b) = b := Nat.sub_sub_self hkb
          have hne0 : phase α (k - (k - b)) ≠ 0 := by
            rw [hstep]
            exact hret b hb1 hbLt
          rw [phaseDist_sub α hj hne0, hstep, hεdef, hγdef]
      · intro i hi hine
        by_cases hik : k ≤ i
        · have hne : i ≠ k := by
            intro heq
            apply hine
            simp [heq]
          have hm1 : 1 ≤ i - k := by omega
          have hm_lt : i - k < a := by
            have hka' : N ≤ k + a := by omega
            omega
          rw [phaseDist_of_le α hik]
          have hge : δ + ε ≤ phase α (i - k) := hpos_step _ hm1 hm_lt
          linarith
        · have hik' : i < k := by omega
          have hm1 : 1 ≤ k - i := by omega
          have hne0 : phase α (k - i) ≠ 0 := hret _ hm1 (by omega)
          rw [phaseDist_sub α hik' hne0]
          have hmN : k - i ≤ N - 1 := by omega
          have hle : phase α (k - i) ≤ γ := hbmax _ (hmem hm1 hmN)
          linarith [hle, hεdef]
    · right; right
      have hka' : N ≤ k + a := by omega
      have hkb' : k < b := by omega
      have hab : a ≠ b := by
        intro heq
        have honly : ∀ m, 1 ≤ m → m < N → m = a := by
          intro m hm1 hmN
          have hge : δ ≤ phase α m := hamin m (hmem hm1 (by omega))
          have hle : phase α m ≤ γ := hbmax m (hmem hm1 (by omega))
          have hγδ : γ = δ := by simp only [γ, δ, heq]
          have hph : phase α m = phase α a := by
            have : phase α m = δ := by linarith
            simpa only [δ] using this
          exact hinj (by omega) haLt hph
        have hN2 : N = 2 := by
          by_contra hN
          have h2 : 2 < N := by omega
          have h1 : 1 = a := honly 1 (by omega) (by omega)
          have h2a : 2 = a := honly 2 (by omega) (by omega)
          omega
        have ha1' : a = 1 := (honly 1 (by omega) (by omega)).symm
        omega
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · -- `a < b`: the sum is the backward step `b - a`.
        have hm1 : 1 ≤ b - a := by omega
        have hmk : b - a ≤ k := by omega
        have hph : phase α (b - a) = 1 - (δ + ε) := by
          have hsubp : phase α (b - a) = Int.fract (γ - δ) :=
            phase_sub α (Nat.le_of_lt hlt)
          have hpos : 0 < γ - δ := by
            have hltp : δ < γ := by
              apply lt_of_le_of_ne hδleγ
              intro heq
              exact hab (hinj haLt hbLt (by simpa only [δ, γ] using heq))
            linarith
          have hlt1 : γ - δ < 1 := by linarith [phase_nonneg α a, phase_lt_one α b]
          rw [hsubp, Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩]
          rw [hεdef]
          ring
        apply gapAt_eq_of_is_min
        · refine ⟨k - (b - a), by omega, ?_, ?_⟩
          · intro heq
            have hmk : b - a ≤ k := by omega
            exact hret (b - a) hm1 (by omega) (phase_eq_zero_of_sub hmk heq)
          · have hne0 : phase α (b - a) ≠ 0 := hret _ hm1 (by omega)
            have hj : k - (b - a) < k :=
              Nat.sub_lt_of_pos_le (by omega : 0 < b - a) hmk
            have hstep : k - (k - (b - a)) = b - a := Nat.sub_sub_self hmk
            have hne0' : phase α (k - (k - (b - a))) ≠ 0 := by
              rwa [hstep]
            rw [phaseDist_sub α hj hne0', hstep, hph]
            ring
        · intro i hi hine
          by_cases hik : k ≤ i
          · have hne : i ≠ k := by
              intro heq
              apply hine
              simp [heq]
            have hm1' : 1 ≤ i - k := by omega
            have hm_lt : i - k < a := by omega
            rw [phaseDist_of_le α hik]
            exact hpos_step _ hm1' hm_lt
          · have hik' : i < k := by omega
            have hm1' : 1 ≤ k - i := by omega
            have hmlb : k - i < b := by omega
            have hne0 : phase α (k - i) ≠ 0 := hret _ hm1' (by omega)
            rw [phaseDist_sub α hik' hne0]
            exact hneg_step _ hm1' hmlb
      · -- `b < a`: the sum is the forward step `a - b`.
        have hm1 : 1 ≤ a - b := by omega
        have hph : phase α (a - b) = δ + ε := by
          have hsubp : phase α (a - b) = Int.fract (δ - γ) :=
            phase_sub α (Nat.le_of_lt hgt)
          have hneg1 : -1 < δ - γ := by
            linarith [phase_lt_one α a, phase_nonneg α b]
          have hlt0 : δ - γ < 0 := by
            have hltp : δ < γ := by
              apply lt_of_le_of_ne hδleγ
              intro heq
              exact hab (hinj haLt hbLt (by simpa only [δ, γ] using heq))
            linarith
          have hfl : ⌊δ - γ⌋ = -1 := by
            rw [Int.floor_eq_iff]
            refine ⟨?_, ?_⟩
            · have hlo : -1 ≤ δ - γ := by linarith [hneg1]
              exact_mod_cast hlo
            · exact_mod_cast hlt0
          rw [hsubp, Int.fract, hfl, hεdef]
          push_cast
          ring
        apply gapAt_eq_of_is_min
        · refine ⟨k + (a - b), by omega, ?_, ?_⟩
          · intro heq
            exact hret (a - b) hm1 (by omega) (phase_eq_zero_of_add heq)
          · rw [phaseDist_add, hph]
        · intro i hi hine
          by_cases hik : k ≤ i
          · have hne : i ≠ k := by
              intro heq
              apply hine
              subst heq
              rfl
            have hm1' : 1 ≤ i - k := by omega
            have hm_lt : i - k < a := by omega
            rw [phaseDist_of_le α hik]
            exact hpos_step _ hm1' hm_lt
          · have hik' : i < k := by omega
            have hm1' : 1 ≤ k - i := by omega
            have hmlb : k - i < b := by omega
            have hne0 : phase α (k - i) ≠ 0 := hret _ hm1' (by omega)
            rw [phaseDist_sub α hik' hne0]
            exact hneg_step _ hm1' hmlb

/-- **THEOREM**. The three-gap theorem. For `N ≥ 1` steps of size `α`, every forward gap on the
circle equals `δ`, `ε`, or `δ + ε`, with `0 < δ`, `0 < ε`, and `max δ ε < δ + ε`. Thus there are
at most three lengths. When `δ ≠ ε`, the three candidates are distinct and the largest, `δ + ε`,
is the sum of the other two. -/
theorem three_gap (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ max δ ε < δ + ε ∧
      ∀ k < N, gapAt α N k = δ ∨ gapAt α N k = ε ∨ gapAt α N k = δ + ε := by
  revert hN
  refine Nat.strongRecOn (motive := fun N => 1 ≤ N →
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ max δ ε < δ + ε ∧
        ∀ k < N, gapAt α N k = δ ∨ gapAt α N k = ε ∨ gapAt α N k = δ + ε) N ?_
  intro N ih hN
  by_cases hret : ∃ d, 1 ≤ d ∧ d < N ∧ phase α d = 0
  · obtain ⟨d, hd1, hdN, hd0, _hmin⟩ := exists_minimal_return hret
    obtain ⟨δ, ε, hδ, hε, hmax, hgap⟩ := ih d hdN hd1
    refine ⟨δ, ε, hδ, hε, hmax, ?_⟩
    intro k hk
    rw [gapAt_period (by omega : 0 < d) hd0 hk (le_of_lt hdN)]
    exact hgap (k % d) (Nat.mod_lt _ (by omega))
  · by_cases hN2 : 2 ≤ N
    · have hno : ∀ k, 1 ≤ k → k < N → phase α k ≠ 0 := by
        intro k hk1 hkN hzero
        exact hret ⟨k, hk1, hkN, hzero⟩
      exact noReturn_gap_trichotomy α hN2 hno
    · have hN1 : N = 1 := by omega
      subst hN1
      refine ⟨1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hnone : ¬ hasOther α 1 0 := by
        intro ⟨j, hj, hne⟩
        have hj0 : j = 0 := by omega
        apply hne
        simp [hj0]
      simp [gapAt_of_unique hnone]

/-! ### Golden gaps -/

/-- The golden step `φ − 1`, equal to `1 / φ` and to `-ψ`. -/
def goldenStep : ℝ := φ - 1

theorem goldenStep_eq_neg_conj : goldenStep = -ψ := by
  unfold goldenStep
  linarith [Real.goldenRatio_add_goldenConj]

theorem goldenStep_eq_inv : goldenStep = φ⁻¹ := by
  rw [goldenStep_eq_neg_conj, Real.inv_goldenRatio]

/-- Absolute value of the conjugate, `φ⁻¹ ∈ (0, 1)`. -/
def psiAbs : ℝ := -ψ

theorem psiAbs_eq_goldenStep : psiAbs = goldenStep := by
  rw [psiAbs, goldenStep_eq_neg_conj]

theorem psiAbs_pos : 0 < psiAbs := neg_pos.mpr Real.goldenConj_neg

theorem psiAbs_lt_one : psiAbs < 1 := by
  rw [psiAbs]
  linarith [Real.neg_one_lt_goldenConj]

theorem psiAbs_sq : psiAbs ^ 2 = 1 - psiAbs := by
  unfold psiAbs
  have hsq := Real.goldenConj_sq
  calc
    (-ψ) ^ 2 = ψ ^ 2 := by ring
    _ = ψ + 1 := hsq
    _ = 1 - (-ψ) := by ring

theorem psiAbs_one_sub_sq : 1 - psiAbs ^ 2 = psiAbs := by
  linarith [psiAbs_sq]

theorem psi_pow_even_odd (n : ℕ) : ψ ^ n = (-1) ^ n * psiAbs ^ n := by
  have h : ψ = -psiAbs := by simp [psiAbs]
  rw [h, neg_pow]

theorem goldenStep_irrational : Irrational goldenStep := by
  rw [goldenStep_eq_neg_conj]
  exact Irrational.neg Real.goldenConj_irrational

/-- **THEOREM**. A positive number of golden steps never lands on an integer. -/
theorem goldenStep_noReturn (k : ℕ) (hk : 1 ≤ k) : phase goldenStep k ≠ 0 := by
  intro hzero
  have hirr := goldenStep_irrational
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold phase at hzero
  have hfloor : (k : ℝ) * goldenStep = ↑⌊(k : ℝ) * goldenStep⌋ := by
    have h := Int.floor_add_fract ((k : ℝ) * goldenStep)
    rw [hzero, add_zero] at h
    exact h.symm
  have hrat : goldenStep = (⌊(k : ℝ) * goldenStep⌋ : ℝ) / (k : ℝ) := by
    rw [eq_div_iff hk0, mul_comm]
    exact hfloor
  apply hirr
  refine ⟨(⌊(k : ℝ) * goldenStep⌋ : ℚ) / (k : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact hrat.symm

theorem fib_mul_goldenStep (m : ℕ) (hm : 1 ≤ m) :
    (Nat.fib m : ℝ) * goldenStep = (Nat.fib (m - 1) : ℝ) - ψ ^ m := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib m
  have hfib : Nat.fib (m + 1) = Nat.fib m + Nat.fib (m - 1) := by
    have h2 := Nat.fib_add_two (n := m - 1)
    have hsucc : m - 1 + 2 = m + 1 := by omega
    have hpred : m - 1 + 1 = m := by omega
    simpa [hsucc, hpred, Nat.add_comm] using h2
  have hφ : (Nat.fib m : ℝ) * φ = (Nat.fib (m + 1) : ℝ) - ψ ^ m := by
    linarith
  unfold goldenStep
  have hcast : (Nat.fib (m + 1) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m - 1) : ℝ) := by
    exact_mod_cast hfib
  linarith

/-- **THEOREM**. An odd Fibonacci step of the golden angle has phase `ψAbs ^ m`. -/
theorem phase_fib_odd (m : ℕ) (hm : 1 ≤ m) (hodd : Odd m) :
    phase goldenStep (Nat.fib m) = psiAbs ^ m := by
  have hmul := fib_mul_goldenStep m hm
  rw [psi_pow_even_odd, Odd.neg_one_pow hodd] at hmul
  have hpow : 0 ≤ psiAbs ^ m := pow_nonneg (le_of_lt psiAbs_pos) m
  have hlt : psiAbs ^ m < 1 := by
    have h1 : psiAbs ^ m ≤ psiAbs := by
      simpa [pow_one] using
        pow_le_pow_of_le_one (le_of_lt psiAbs_pos) (le_of_lt psiAbs_lt_one) hm
    linarith [psiAbs_lt_one]
  have hrepr : (Nat.fib m : ℝ) * goldenStep =
      (Nat.fib (m - 1) : ℝ) + psiAbs ^ m := by
    linarith
  unfold phase
  rw [hrepr, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hpow, hlt⟩]

/-- **THEOREM**. An even Fibonacci step of the golden angle has phase `1 - ψAbs ^ m`. -/
theorem phase_fib_even (m : ℕ) (hm : 2 ≤ m) (heven : Even m) :
    phase goldenStep (Nat.fib m) = 1 - psiAbs ^ m := by
  have hmul := fib_mul_goldenStep m (by omega)
  rw [psi_pow_even_odd, Even.neg_one_pow heven, one_mul] at hmul
  have hlt : psiAbs ^ m < 1 := by
    have hle : psiAbs ^ m ≤ psiAbs ^ 2 :=
      pow_le_pow_of_le_one (le_of_lt psiAbs_pos) (le_of_lt psiAbs_lt_one) hm
    have hsq : psiAbs ^ 2 < 1 := by
      rw [psiAbs_sq]
      linarith [psiAbs_pos]
    linarith
  have hone : 1 ≤ Nat.fib (m - 1) := Nat.fib_pos.2 (by omega)
  have hrepr : (Nat.fib m : ℝ) * goldenStep =
      ((Nat.fib (m - 1) - 1 : ℕ) : ℝ) + (1 - psiAbs ^ m) := by
    have hsub : (Nat.fib (m - 1) : ℝ) = ((Nat.fib (m - 1) - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hone).symm
    linarith
  have hnonneg : 0 ≤ 1 - psiAbs ^ m := by linarith
  have hfrac : 1 - psiAbs ^ m < 1 := by
    have : 0 < psiAbs ^ m := pow_pos psiAbs_pos m
    linarith
  unfold phase
  rw [hrepr, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hnonneg, hfrac⟩]

private theorem psiAbs_six : psiAbs ^ 6 = 9 - 4 * √5 := by
  have hα : psiAbs = (√5 - 1) / 2 := by
    unfold psiAbs
    rw [show ψ = (1 - √5) / 2 by rfl]
    ring
  have hsq5 : √5 ^ 2 = 5 := by rw [Real.sq_sqrt (by norm_num)]
  have h2 : psiAbs ^ 2 = (3 - √5) / 2 := by
    rw [hα]
    calc
      ((√5 - 1) / 2) ^ 2 = (√5 - 1) ^ 2 / 4 := by ring
      _ = (√5 ^ 2 - 2 * √5 + 1) / 4 := by ring
      _ = (5 - 2 * √5 + 1) / 4 := by rw [hsq5]
      _ = (3 - √5) / 2 := by ring
  have h4 : psiAbs ^ 4 = (7 - 3 * √5) / 2 := by
    have hmul : psiAbs ^ 4 = psiAbs ^ 2 * psiAbs ^ 2 := by
      conv_lhs =>
        arg 2
        rw [show (4 : ℕ) = 2 + 2 by rfl]
      rw [pow_add]
    rw [hmul, h2]
    calc
      ((3 - √5) / 2) * ((3 - √5) / 2) = (3 - √5) ^ 2 / 4 := by ring
      _ = (9 - 6 * √5 + √5 ^ 2) / 4 := by ring
      _ = (9 - 6 * √5 + 5) / 4 := by rw [hsq5]
      _ = (7 - 3 * √5) / 2 := by ring
  calc
    psiAbs ^ 6 = psiAbs ^ 4 * psiAbs ^ 2 := by
      conv_lhs =>
        arg 2
        rw [show (6 : ℕ) = 4 + 2 by rfl]
      rw [pow_add]
    _ = ((7 - 3 * √5) / 2) * ((3 - √5) / 2) := by rw [h4, h2]
    _ = (7 - 3 * √5) * (3 - √5) / 4 := by ring
    _ = (21 - 7 * √5 - 9 * √5 + 3 * √5 ^ 2) / 4 := by ring
    _ = (21 - 16 * √5 + 15) / 4 := by rw [hsq5]; ring
    _ = 9 - 4 * √5 := by ring

private theorem psiAbs_six_lt : psiAbs ^ 6 < (√5 - 2) / 2 := by
  rw [psiAbs_six]
  have hsq : √5 ^ 2 = 5 := by rw [Real.sq_sqrt (by norm_num)]
  have h20 : (20 : ℝ) < 9 * √5 := by
    have h20nn : (0 : ℝ) ≤ 20 := by norm_num
    have h9 : (0 : ℝ) ≤ 9 * √5 := by positivity
    rw [← sq_lt_sq₀ h20nn h9]
    nlinarith [hsq]
  linarith

private theorem fib_mul_psiAbs_pow (n : ℕ) :
    (Nat.fib n : ℝ) * psiAbs ^ n = (1 - (-1) ^ n * ψ ^ (2 * n)) / √5 := by
  rw [Real.coe_fib_eq, show psiAbs = -ψ by rfl, neg_pow]
  calc
    (φ ^ n - ψ ^ n) / √5 * ((-1) ^ n * ψ ^ n)
        = (-1) ^ n * (φ ^ n * ψ ^ n - ψ ^ n * ψ ^ n) / √5 := by ring
    _ = (-1) ^ n * ((φ * ψ) ^ n - ψ ^ (n + n)) / √5 := by rw [mul_pow, ← pow_add]
    _ = (-1) ^ n * ((-1) ^ n - ψ ^ (2 * n)) / √5 := by
      rw [Real.goldenRatio_mul_goldenConj, ← two_mul]
    _ = ((-1) ^ n * (-1) ^ n - (-1) ^ n * ψ ^ (2 * n)) / √5 := by ring
    _ = (1 - (-1) ^ n * ψ ^ (2 * n)) / √5 := by
      rw [← pow_add]
      exact congrArg (fun z => (z - (-1) ^ n * ψ ^ (2 * n)) / √5)
        (Even.neg_one_pow ⟨n, rfl⟩)

/-- **THEOREM**. Twice the conjugate weight of `fib n` is less than one for `n ≥ 3`, so a
Fibonacci grid of spacing `1 / fib n` is coarser than the golden error. -/
private theorem two_fib_mul_psiAbs_pow_lt_one (n : ℕ) (hn : 3 ≤ n) :
    2 * (Nat.fib n : ℝ) * psiAbs ^ n < 1 := by
  rw [mul_assoc, fib_mul_psiAbs_pow]
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have hdiv : 2 * ((1 - (-1) ^ n * ψ ^ (2 * n)) / √5) =
      (2 * (1 - (-1) ^ n * ψ ^ (2 * n))) / √5 := by ring
  rw [hdiv, div_lt_iff₀ h5]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]
    have h2 : (2 : ℝ) < √5 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hnn : 0 ≤ ψ ^ (2 * n) := by
      conv_rhs =>
        arg 2
        rw [Nat.mul_comm]
      rw [pow_mul]
      exact sq_nonneg _
    linarith
  · rw [h.neg_one_pow]
    have hle : ψ ^ (2 * n) ≤ psiAbs ^ 6 := by
      have hψ : ψ ^ 2 = psiAbs ^ 2 := by unfold psiAbs; ring
      rw [show (2 : ℕ) * n = 2 * n by rfl, pow_mul, hψ]
      have h3 : (psiAbs ^ 2) ^ 3 = psiAbs ^ 6 := by rw [← pow_mul]
      rw [← h3]
      exact pow_le_pow_of_le_one (sq_nonneg _)
        (by rw [psiAbs_sq]; linarith [psiAbs_pos]) (by omega)
    linarith [psiAbs_six_lt, hle]

private theorem cassini_pred (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.fib (n + 1) : ℤ) * Nat.fib (n - 1) - (Nat.fib n : ℤ) ^ 2) = (-1) ^ n := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) from by omega, Int.natAbs_natCast, Int.fib_natCast,
    Int.fib_natCast, Int.fib_natCast] at h
  exact h

private theorem fib_succ_eq (n : ℕ) (hn : 1 ≤ n) :
    Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1) := by
  have h := Nat.fib_add_two (n := n - 1)
  simpa [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, Nat.add_comm] using h

private theorem fib_eq_sum (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2) := by
  have h := Nat.fib_add_two (n := n - 2)
  simpa [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega, Nat.add_comm] using h

private theorem fib_pred_sq_zmod (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.fib (n - 1) : ZMod (Nat.fib n)) ^ 2) =
      (-1 : ZMod (Nat.fib n)) ^ n := by
  have hcas := cassini_pred n (by omega)
  have hrec := fib_succ_eq n (by omega)
  set N := Nat.fib n
  have hcast := congr_arg (fun z : ℤ => (z : ZMod N)) hcas
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hcast
  rw [ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hcast
  have hrecZ : (Nat.fib (n + 1) : ZMod N) = Nat.fib (n - 1) := by
    rw [hrec, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hrecZ, ← sq] at hcast
  rw [hcast]
  rw [show ((-1 : ℤ) : ZMod N) = (-1 : ZMod N) by rw [Int.cast_neg, Int.cast_one]]

/-- For `n ≥ 3`, index of the hit closest to `0` from above, among `k < fib n`. -/
def goldenAbove (n : ℕ) : ℕ :=
  if Even n then Nat.fib (n - 1) else Nat.fib (n - 2)

/-- For `n ≥ 3`, index of the hit closest to `0` from below, among `k < fib n`. -/
def goldenBelow (n : ℕ) : ℕ :=
  if Even n then Nat.fib (n - 2) else Nat.fib (n - 1)

private theorem goldenAbove_add_below (n : ℕ) (hn : 3 ≤ n) :
    goldenAbove n + goldenBelow n = Nat.fib n := by
  have hsum := fib_eq_sum n (by omega)
  rcases Nat.even_or_odd n with h | h
  · rw [goldenAbove, goldenBelow, ite_eq_left h, ite_eq_left h]
    exact hsum.symm
  · rw [goldenAbove, goldenBelow, ite_eq_right (Nat.not_even_iff_odd.mpr h),
      ite_eq_right (Nat.not_even_iff_odd.mpr h), add_comm]
    exact hsum.symm

private theorem fib_at_least_two (n : ℕ) (hn : 3 ≤ n) : 2 ≤ Nat.fib n := by
  have hsum := fib_eq_sum n (by omega)
  have h1 : 1 ≤ Nat.fib (n - 1) := Nat.succ_le_of_lt (Nat.fib_pos.2 (by omega))
  have h2 : 1 ≤ Nat.fib (n - 2) := Nat.succ_le_of_lt (Nat.fib_pos.2 (by omega))
  omega

private theorem goldenAbove_mem (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ goldenAbove n ∧ goldenAbove n < Nat.fib n := by
  have hsum := fib_eq_sum n (by omega)
  have hpred : 0 < Nat.fib (n - 1) := Nat.fib_pos.2 (by omega)
  have hpre2 : 0 < Nat.fib (n - 2) := Nat.fib_pos.2 (by omega)
  rcases Nat.even_or_odd n with h | h
  · rw [goldenAbove, ite_eq_left h]
    refine ⟨Nat.succ_le_of_lt hpred, ?_⟩
    rw [hsum]
    exact Nat.lt_add_of_pos_right hpre2
  · rw [goldenAbove, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    refine ⟨Nat.succ_le_of_lt hpre2, ?_⟩
    rw [hsum]
    exact Nat.lt_add_of_pos_left hpred

private theorem goldenBelow_mem (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ goldenBelow n ∧ goldenBelow n < Nat.fib n := by
  have hsum := fib_eq_sum n (by omega)
  have hpred : 0 < Nat.fib (n - 1) := Nat.fib_pos.2 (by omega)
  have hpre2 : 0 < Nat.fib (n - 2) := Nat.fib_pos.2 (by omega)
  rcases Nat.even_or_odd n with h | h
  · rw [goldenBelow, ite_eq_left h]
    refine ⟨Nat.succ_le_of_lt hpre2, ?_⟩
    rw [hsum, Nat.add_comm]
    exact Nat.lt_add_of_pos_right hpred
  · rw [goldenBelow, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    refine ⟨Nat.succ_le_of_lt hpred, ?_⟩
    rw [hsum, Nat.add_comm]
    exact Nat.lt_add_of_pos_left hpre2

private theorem zmod_nat_eq_mod {N a b : ℕ} (hb : b < N)
    (h : (a : ZMod N) = b) : a % N = b := by
  have hval := congr_arg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hval

private theorem zmod_sub_one (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]

private theorem goldenAbove_mod (n : ℕ) (hn : 3 ≤ n) :
    (goldenAbove n * Nat.fib (n - 1)) % Nat.fib n = 1 := by
  set N := Nat.fib n
  set β := Nat.fib (n - 1)
  have hN : 1 < N := by
    have := fib_at_least_two n hn
    omega
  rcases Nat.even_or_odd n with h | h
  · rw [goldenAbove, ite_eq_left h]
    have hs := fib_pred_sq_zmod n (by omega)
    rw [h.neg_one_pow] at hs
    have hcast : ((β ^ 2 : ℕ) : ZMod N) = 1 := by simpa [Nat.cast_pow] using hs
    have hmod := zmod_nat_eq_mod hN (hcast.trans Nat.cast_one.symm)
    simpa [Nat.pow_two] using hmod
  · rw [goldenAbove, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    have hsum := fib_eq_sum n (by omega)
    have hneg : (Nat.fib (n - 2) : ZMod N) = -β := by
      have : (Nat.fib (n - 2) : ZMod N) + β = 0 := by
        rw [← Nat.cast_add, Nat.add_comm, ← hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left this
    have hs := fib_pred_sq_zmod n (by omega)
    rw [h.neg_one_pow] at hs
    have hprod : ((Nat.fib (n - 2) * β : ℕ) : ZMod N) = 1 := by
      rw [Nat.cast_mul, hneg]
      calc
        (-(β : ZMod N)) * (β : ZMod N) = -((β : ZMod N) ^ 2) := by ring
        _ = -(-1 : ZMod N) := by rw [hs]
        _ = 1 := by ring
    exact zmod_nat_eq_mod hN (hprod.trans Nat.cast_one.symm)

private theorem goldenBelow_mod (n : ℕ) (hn : 3 ≤ n) :
    (goldenBelow n * Nat.fib (n - 1)) % Nat.fib n = Nat.fib n - 1 := by
  set N := Nat.fib n
  set β := Nat.fib (n - 1)
  have hN : 1 < N := by
    have := fib_at_least_two n hn
    omega
  have hnegFib : (Nat.fib (n - 2) : ZMod N) = -β := by
    have hsum := fib_eq_sum n (by omega)
    have : (Nat.fib (n - 2) : ZMod N) + β = 0 := by
      rw [← Nat.cast_add, Nat.add_comm, ← hsum, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  rcases Nat.even_or_odd n with h | h
  · rw [goldenBelow, ite_eq_left h]
    have hs := fib_pred_sq_zmod n (by omega)
    rw [h.neg_one_pow] at hs
    have hprod : ((Nat.fib (n - 2) * β : ℕ) : ZMod N) = (N - 1 : ℕ) := by
      rw [Nat.cast_mul, hnegFib, zmod_sub_one N (by omega)]
      calc
        (-(β : ZMod N)) * (β : ZMod N) = -((β : ZMod N) ^ 2) := by ring
        _ = -1 := by rw [hs]
    exact zmod_nat_eq_mod (by omega : N - 1 < N) hprod
  · rw [goldenBelow, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    have hs := fib_pred_sq_zmod n (by omega)
    rw [h.neg_one_pow] at hs
    have hprod : ((β * β : ℕ) : ZMod N) = (N - 1 : ℕ) := by
      rw [Nat.cast_mul, ← sq, hs, zmod_sub_one N (by omega)]
    exact zmod_nat_eq_mod (by omega : N - 1 < N) hprod

private theorem abs_eta_lt (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    |(k : ℝ) * ψ ^ n / (Nat.fib n : ℝ)| < 1 / (2 * (Nat.fib n : ℝ)) := by
  set N := Nat.fib n
  have hN : 0 < N := Nat.fib_pos.2 (by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := two_fib_mul_psiAbs_pow_lt_one n hn
  have habsψ : |ψ ^ n| = psiAbs ^ n := by
    rw [psi_pow_even_odd, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (le_of_lt psiAbs_pos) _)]
  have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hpow : 0 ≤ psiAbs ^ n := pow_nonneg (le_of_lt psiAbs_pos) _
  have hψ : 0 < psiAbs ^ n := pow_pos psiAbs_pos _
  calc
    |(k : ℝ) * ψ ^ n / N| = (k : ℝ) * psiAbs ^ n / N := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), habsψ, abs_of_pos hNr]
    _ ≤ ((N : ℝ) - 1) * psiAbs ^ n / N := by
      have hk1 : (k : ℝ) ≤ (N : ℝ) - 1 := by linarith
      have hmul : (k : ℝ) * psiAbs ^ n ≤ ((N : ℝ) - 1) * psiAbs ^ n :=
        mul_le_mul_of_nonneg_right hk1 hpow
      exact div_le_div_of_nonneg_right hmul hNr.le
    _ < 1 / (2 * N) := by
      have h2N : (0 : ℝ) < 2 * N := mul_pos (by norm_num) hNr
      rw [div_lt_div_iff₀ hNr h2N]
      have hmain : 2 * ((N : ℝ) - 1) * psiAbs ^ n < 1 := by
        have hcmp : ((N : ℝ) - 1) * psiAbs ^ n < (N : ℝ) * psiAbs ^ n := by
          have hltN : (N : ℝ) - 1 < N := by linarith
          nlinarith [hψ]
        nlinarith [h2]
      nlinarith [hNr]

/-- Residue of step `k` on the convergent grid `fib (n - 1) / fib n`. -/
def goldenRes (n k : ℕ) : ℕ := (k * Nat.fib (n - 1)) % Nat.fib n

private theorem golden_phase_formula (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    phase goldenStep k =
      (goldenRes n k : ℝ) / Nat.fib n - (k : ℝ) * ψ ^ n / Nat.fib n := by
  set N := Nat.fib n
  set β := Nat.fib (n - 1)
  have hN : 0 < N := Nat.fib_pos.2 (by omega)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmul := fib_mul_goldenStep n (by omega)
  have hrepr : (k : ℝ) * goldenStep =
      ((k * β : ℕ) : ℝ) / N - (k : ℝ) * ψ ^ n / N := by
    calc
      (k : ℝ) * goldenStep = ((k : ℝ) * goldenStep * N) / N :=
        (mul_div_cancel_right₀ ((k : ℝ) * goldenStep) hNne).symm
      _ = ((k : ℝ) * (N * goldenStep)) / N := by ring
      _ = ((k : ℝ) * ((β : ℝ) - ψ ^ n)) / N := by rw [hmul]
      _ = ((k : ℝ) * (β : ℝ) - (k : ℝ) * ψ ^ n) / N := by ring
      _ = ((k * β : ℕ) : ℝ) / N - (k : ℝ) * ψ ^ n / N := by rw [Nat.cast_mul]; ring
  set q := (k * β) / N
  set r := goldenRes n k
  have hrdef : r = (k * β) % N := rfl
  have hdiv : k * β = N * q + r := by
    rw [hrdef]
    exact (Nat.div_add_mod (k * β) N).symm
  have hexpr : (k : ℝ) * goldenStep =
      (q : ℝ) + ((r : ℝ) / N - (k : ℝ) * ψ ^ n / N) := by
    rw [hrepr]
    have : ((k * β : ℕ) : ℝ) = (N : ℝ) * q + r := by exact_mod_cast hdiv
    rw [this]
    field_simp [hNne]
    ring
  set expr := (r : ℝ) / N - (k : ℝ) * ψ ^ n / N
  have habs : |(k : ℝ) * ψ ^ n / (N : ℝ)| < 1 / (2 * (N : ℝ)) :=
    abs_eta_lt n k hn hk
  have hmem : 0 ≤ expr ∧ expr < 1 := by
    have hrlt : r < N := by rw [hrdef]; exact Nat.mod_lt _ hN
    have hupper : expr < 1 := by
      have hle : expr ≤ (r : ℝ) / N + |(k : ℝ) * ψ ^ n / N| := by
        have : -((k : ℝ) * ψ ^ n / N) ≤ |(k : ℝ) * ψ ^ n / N| := neg_le_abs _
        linarith
      have hrle : (r : ℝ) ≤ (N : ℝ) - 1 := by
        have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hrlt)
        linarith
      have : (r : ℝ) / N + |(k : ℝ) * ψ ^ n / N| < 1 := by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have hden : (0 : ℝ) < 2 * N := mul_pos (by norm_num) hNr
        have hhalf : ((N : ℝ) - 1) / N + 1 / (2 * N) < 1 := by
          rw [div_add_div _ _ hNr.ne' hden.ne']
          rw [div_lt_one (mul_pos hNr hden)]
          linarith
        have habslt : |(k : ℝ) * ψ ^ n / N| < 1 / (2 * N) := habs
        have hrdiv : (r : ℝ) / N ≤ ((N : ℝ) - 1) / N := by
          exact div_le_div_of_nonneg_right hrle hNr.le
        linarith
      linarith
    by_cases hr0 : r = 0
    · have hk0 : k = 0 := by
        have hdvd : N ∣ k * β := by
          rw [hrdef] at hr0
          exact Nat.dvd_of_mod_eq_zero hr0
        have hcop : Nat.Coprime N β := by
          simpa [N, β, show n - 1 + 1 = n by omega] using
            (Nat.fib_coprime_fib_succ (n - 1)).symm
        have hNk : N ∣ k := hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_comm] at hdvd)
        exact Nat.eq_zero_of_dvd_of_lt hNk hk
      subst hk0
      have : expr = 0 := by simp [expr, hr0]
      exact ⟨by linarith, hupper⟩
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr0)
      have hlower : 0 ≤ expr := by
        have : (r : ℝ) / N - |(k : ℝ) * ψ ^ n / N| ≤ expr := by
          have : -|(k : ℝ) * ψ ^ n / N| ≤ -((k : ℝ) * ψ ^ n / N) :=
            neg_le_neg (le_abs_self _)
          linarith
        have hpos : 0 < (r : ℝ) / N - |(k : ℝ) * ψ ^ n / N| := by
          have hNr : (0 : ℝ) < N := by exact_mod_cast hN
          have : 1 / N - 1 / (2 * N) ≤ (r : ℝ) / N - |(k : ℝ) * ψ ^ n / N| := by
            have hdiv : (1 : ℝ) / N ≤ (r : ℝ) / N := by
              exact div_le_div_of_nonneg_right hr1 hNr.le
            linarith [habs]
          have hhalf : (0 : ℝ) < 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
            have heq : (1 : ℝ) / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
              field_simp [hNne]
              norm_num
            rw [heq]
            positivity
          linarith
        linarith
      exact ⟨hlower, hupper⟩
  unfold phase
  rw [hexpr, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr hmem]

private theorem golden_phase_mono {n i j : ℕ} (hn : 3 ≤ n) (hi : i < Nat.fib n)
    (hj : j < Nat.fib n) (hij : goldenRes n i < goldenRes n j) :
    phase goldenStep i < phase goldenStep j := by
  rw [golden_phase_formula n i hn hi, golden_phase_formula n j hn hj]
  set N := Nat.fib n
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.fib_pos.2 (by omega)
  have hiabs : |(i : ℝ) * ψ ^ n / (N : ℝ)| < 1 / (2 * (N : ℝ)) := abs_eta_lt n i hn hi
  have hjabs : |(j : ℝ) * ψ ^ n / (N : ℝ)| < 1 / (2 * (N : ℝ)) := abs_eta_lt n j hn hj
  have hres : (1 : ℝ) ≤ (goldenRes n j : ℝ) - (goldenRes n i : ℝ) := by
    have hnat : goldenRes n i + 1 ≤ goldenRes n j := Nat.succ_le_of_lt hij
    have hcast : (goldenRes n i : ℝ) + 1 ≤ goldenRes n j := by exact_mod_cast hnat
    linarith
  have hsum : |(i : ℝ) * ψ ^ n / N| + |(j : ℝ) * ψ ^ n / N| < 1 / N := by
    have hadd : (1 : ℝ) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNr
      calc
        (1 : ℝ) / (2 * N) + 1 / (2 * N) = (1 + 1) / (2 * N) := by rw [← add_div]
        _ = 2 / (2 * N) := by norm_num
        _ = 1 / N := by field_simp [hN0]
    linarith
  have hi_le : -((i : ℝ) * ψ ^ n / N) ≤ |(i : ℝ) * ψ ^ n / N| := neg_le_abs _
  have hj_le : (j : ℝ) * ψ ^ n / N ≤ |(j : ℝ) * ψ ^ n / N| := le_abs_self _
  have hdiv : (1 : ℝ) / N ≤ ((goldenRes n j : ℝ) - goldenRes n i) / N := by
    exact div_le_div_of_nonneg_right hres hNr.le
  have hshift : (j : ℝ) * ψ ^ n / N - (i : ℝ) * ψ ^ n / N <
      ((goldenRes n j : ℝ) - goldenRes n i) / N := by
    have hle : (j : ℝ) * ψ ^ n / N - (i : ℝ) * ψ ^ n / N ≤
        |(i : ℝ) * ψ ^ n / N| + |(j : ℝ) * ψ ^ n / N| := by
      linarith
    linarith
  rw [sub_div] at hshift
  linarith

private theorem beta_unit (n : ℕ) (hn : 3 ≤ n) :
    (Nat.fib (n - 1) : ZMod (Nat.fib n)) *
        ((Nat.fib (n - 1) : ZMod (Nat.fib n)) * ((-1 : ℤ) ^ n : ZMod (Nat.fib n))) = 1 := by
  set N := Nat.fib n
  set β : ZMod N := ↑(Nat.fib (n - 1))
  have hs := fib_pred_sq_zmod n (by omega)
  have hpow : ((-1 : ℤ) ^ n : ZMod N) = (-1 : ZMod N) ^ n := by
    rw [show ((-1 : ℤ) : ZMod N) = (-1 : ZMod N) by rw [Int.cast_neg, Int.cast_one]]
  calc
    β * (β * ((-1 : ℤ) ^ n : ZMod N)) = (β ^ 2) * ((-1 : ℤ) ^ n : ZMod N) := by ring
    _ = ((-1 : ZMod N) ^ n) * ((-1 : ℤ) ^ n : ZMod N) := by rw [hs]
    _ = ((-1 : ZMod N) ^ n) * ((-1 : ZMod N) ^ n) := by rw [hpow]
    _ = (-1 : ZMod N) ^ (n + n) := by rw [← pow_add]
    _ = 1 := by
      have he : Even (n + n) := ⟨n, rfl⟩
      rw [he.neg_one_pow]

private theorem goldenRes_injective {n i j : ℕ} (hn : 3 ≤ n) (hi : i < Nat.fib n)
    (hj : j < Nat.fib n) (hij : goldenRes n i = goldenRes n j) : i = j := by
  set N := Nat.fib n
  set β := Nat.fib (n - 1)
  have hmod : (i * β) % N = (j * β) % N := by simpa [goldenRes, N, β] using hij
  have hZ : ((i : ℕ) : ZMod N) * β = ((j : ℕ) : ZMod N) * β := by
    have : NeZero N := ⟨(Nat.fib_pos.2 (by omega)).ne'⟩
    have hcast : ((i * β : ℕ) : ZMod N) = (j * β : ℕ) := by
      apply ZMod.val_injective N
      rw [ZMod.val_natCast, ZMod.val_natCast, hmod]
    simpa [Nat.cast_mul] using hcast
  let u : ZMod N := (β : ZMod N) * ((-1 : ℤ) ^ n : ZMod N)
  have hunit : (β : ZMod N) * u = 1 := by
    simpa [u, N, β] using beta_unit n hn
  have hcancel : ((i : ℕ) : ZMod N) = j := by
    have hmul := congr_arg (fun z : ZMod N => z * u) hZ
    have hi' : ((i : ℕ) : ZMod N) * ((β : ZMod N) * u) = ((j : ℕ) : ZMod N) * ((β : ZMod N) * u) := by
      simpa [mul_assoc] using hmul
    simpa [hunit, mul_one] using hi'
  have hi' := ZMod.val_natCast_of_lt hi
  have hj' := ZMod.val_natCast_of_lt hj
  apply_fun ZMod.val at hcancel
  rwa [hi', hj'] at hcancel

private theorem goldenRes_succ (n k : ℕ) (hn : 3 ≤ n) (_hk : k < Nat.fib n) :
    goldenRes n ((k + goldenAbove n) % Nat.fib n) = (goldenRes n k + 1) % Nat.fib n := by
  set N := Nat.fib n
  set β := Nat.fib (n - 1)
  set a := goldenAbove n
  have ha := goldenAbove_mod n hn
  have hmul : ((k + a) % N * β) % N = ((k + a) * β) % N := by
    rw [Nat.mul_mod, Nat.mul_mod (k + a), Nat.mod_mod]
  have hadd : ((k + a) * β) % N = (goldenRes n k + (a * β) % N) % N := by
    rw [Nat.add_mul, Nat.add_mod]
    simp [goldenRes, N, β]
  have ha' : (a * β) % N = 1 := ha
  unfold goldenRes
  rw [hmul, hadd, ha']
  rfl

private theorem phase_goldenAbove (n : ℕ) (hn : 3 ≤ n) :
    phase goldenStep (goldenAbove n) =
      if Even n then psiAbs ^ (n - 1) else psiAbs ^ (n - 2) := by
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left h, goldenAbove, ite_eq_left h]
    have hodd : Odd (n - 1) := by
      rcases h with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    exact phase_fib_odd (n - 1) (by omega) hodd
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), goldenAbove, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    have hodd : Odd (n - 2) := by
      rcases h with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    exact phase_fib_odd (n - 2) (by omega) hodd

private theorem compl_phase_goldenBelow (n : ℕ) (hn : 3 ≤ n) :
    1 - phase goldenStep (goldenBelow n) =
      if Even n then psiAbs ^ (n - 2) else psiAbs ^ (n - 1) := by
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left h, goldenBelow, ite_eq_left h]
    have he : Even (n - 2) := by
      rcases h with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    rw [phase_fib_even (n - 2) (by
      rcases h with ⟨t, rfl⟩
      omega) he]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), goldenBelow, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    have he : Even (n - 1) := by
      rcases h with ⟨t, rfl⟩
      exact ⟨t, by omega⟩
    rw [phase_fib_even (n - 1) (by omega) he]
    ring

private theorem phaseDist_eq_sub {α : ℝ} {k j : ℕ} (h : phase α k < phase α j) :
    phaseDist α k j = phase α j - phase α k := by
  unfold phaseDist
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [phase_lt_one α j, phase_nonneg α k]⟩

private theorem phaseDist_eq_wrap {α : ℝ} {k j : ℕ} (h : phase α j < phase α k) :
    phaseDist α k j = 1 - (phase α k - phase α j) := by
  unfold phaseDist
  have hx : phase α j - phase α k = -(phase α k - phase α j) := by ring
  rw [hx]
  have hpos : 0 < phase α k - phase α j := by linarith
  have hlt : phase α k - phase α j < 1 := by linarith [phase_lt_one α k, phase_nonneg α j]
  rw [Int.fract_neg (by rw [Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩]; linarith)]
  rw [Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩]

private theorem golden_succ_res_ne (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    goldenRes n ((k + goldenAbove n) % Nat.fib n) ≠ goldenRes n k := by
  set N := Nat.fib n
  have hN : 2 ≤ N := fib_at_least_two n hn
  have hres := goldenRes_succ n k hn hk
  intro h
  rw [hres] at h
  by_cases hlt : goldenRes n k + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hr : goldenRes n k = N - 1 := by
      have : goldenRes n k < N := Nat.mod_lt _ (by omega)
      omega
    rw [hr] at h
    have hmod : (N - 1 + 1) % N = 0 := by
      rw [show N - 1 + 1 = N by omega, Nat.mod_self]
    rw [hmod] at h
    omega

private theorem golden_succ_phase_ne (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    phase goldenStep ((k + goldenAbove n) % Nat.fib n) ≠ phase goldenStep k := by
  intro heq
  have hres := golden_succ_res_ne n k hn hk
  set succ := (k + goldenAbove n) % Nat.fib n
  have hs : succ < Nat.fib n := Nat.mod_lt _ (Nat.fib_pos.2 (by omega))
  rcases lt_or_gt_of_ne hres with hlt | hgt
  · exact (ne_of_lt (golden_phase_mono hn hs hk hlt)) heq
  · exact (ne_of_lt (golden_phase_mono hn hk hs hgt)) heq.symm

private theorem golden_succ_min (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    ∀ i, i < Nat.fib n → phase goldenStep i ≠ phase goldenStep k →
      phaseDist goldenStep k ((k + goldenAbove n) % Nat.fib n) ≤
        phaseDist goldenStep k i := by
  intro i hi hine
  set N := Nat.fib n
  set succ := (k + goldenAbove n) % N
  have hN : 0 < N := Nat.fib_pos.2 (by omega)
  have hs : succ < N := Nat.mod_lt _ hN
  have hres := goldenRes_succ n k hn hk
  have hr0 : goldenRes n 0 = 0 := by simp [goldenRes]
  have hres_ne : goldenRes n i ≠ goldenRes n k := by
    intro h
    exact hine (by
      have : i = k := goldenRes_injective hn hi hk h
      simp [this])
  by_cases hr : goldenRes n k = N - 1
  · have hres0 : goldenRes n succ = 0 := by
      rw [hres, hr, show N - 1 + 1 = N by omega, Nat.mod_self]
    have hsucc0 : succ = 0 :=
      goldenRes_injective hn hs (by omega) (hres0.trans hr0.symm)
    have hkpos : phase goldenStep 0 < phase goldenStep k := by
      have hrpos : goldenRes n 0 < goldenRes n k := by
        rw [hr0, hr]
        exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le (fib_at_least_two n hn))
      exact golden_phase_mono hn hN hk hrpos
    have hdist : phaseDist goldenStep k succ = 1 - phase goldenStep k := by
      rw [hsucc0, phaseDist_eq_wrap hkpos, phase_zero, sub_zero]
    have hlt : goldenRes n i < goldenRes n k := by
      have hri : goldenRes n i < N := Nat.mod_lt _ hN
      rw [hr]
      exact lt_of_le_of_ne (Nat.le_sub_one_of_lt hri) (fun heq => hres_ne (heq.trans hr.symm))
    have hpi : phase goldenStep i < phase goldenStep k := golden_phase_mono hn hi hk hlt
    rw [hdist, phaseDist_eq_wrap hpi]
    linarith [phase_nonneg goldenStep i]
  · have hrlt : goldenRes n k < N - 1 :=
      lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.mod_lt _ hN)) hr
    have hsuccLt : goldenRes n k + 1 < N := by
      have h1 : 1 ≤ N := le_trans (by decide) (fib_at_least_two n hn)
      have h := Nat.add_lt_add_right hrlt 1
      rwa [Nat.sub_add_cancel h1] at h
    have hresS : goldenRes n succ = goldenRes n k + 1 := by
      rw [hres, Nat.mod_eq_of_lt hsuccLt]
    have hps : phase goldenStep k < phase goldenStep succ :=
      golden_phase_mono hn hk hs (by rw [hresS]; exact Nat.lt_succ_self _)
    have hdist : phaseDist goldenStep k succ =
        phase goldenStep succ - phase goldenStep k := phaseDist_eq_sub hps
    rw [hdist]
    rcases lt_or_gt_of_ne hres_ne with hlt | hgt
    · have hpi : phase goldenStep i < phase goldenStep k := golden_phase_mono hn hi hk hlt
      rw [phaseDist_eq_wrap hpi]
      linarith [phase_lt_one goldenStep succ, phase_nonneg goldenStep i]
    · have hge : goldenRes n succ ≤ goldenRes n i := by
        rw [hresS]
        exact Nat.succ_le_of_lt hgt
      have hpi : phase goldenStep succ ≤ phase goldenStep i := by
        rcases eq_or_lt_of_le hge with heq | hlt'
        · have : i = succ := goldenRes_injective hn hi hs heq.symm
          simp [this]
        · exact (golden_phase_mono hn hs hi hlt').le
      rw [phaseDist_eq_sub (golden_phase_mono hn hk hi hgt)]
      linarith

private theorem golden_gapAt_eq (n k : ℕ) (hn : 3 ≤ n) (hk : k < Nat.fib n) :
    gapAt goldenStep (Nat.fib n) k =
      if k + goldenAbove n < Nat.fib n then phase goldenStep (goldenAbove n)
      else 1 - phase goldenStep (goldenBelow n) := by
  set N := Nat.fib n
  set a := goldenAbove n
  set b := goldenBelow n
  have ha := goldenAbove_mem n hn
  have hb := goldenBelow_mem n hn
  have hadd := goldenAbove_add_below n hn
  set succ := (k + a) % N
  have hN : 0 < N := Nat.fib_pos.2 (by omega)
  have hs : succ < N := Nat.mod_lt _ hN
  have hne := golden_succ_phase_ne n k hn hk
  have hmin := golden_succ_min n k hn hk
  by_cases hkadd : k + a < N
  · have hsucc : succ = k + a := Nat.mod_eq_of_lt hkadd
    have hdist : phaseDist goldenStep k succ = phase goldenStep a := by
      rw [hsucc, phaseDist_add]
    rw [ite_eq_left hkadd]
    apply gapAt_eq_of_is_min
    · exact ⟨succ, hs, hne, hdist⟩
    · intro i hi hine
      rw [← hdist]
      exact hmin i hi hine
  · have hge : N ≤ k + a := by omega
    have haN : a < N := ha.2
    have hlt2 : k + a - N < N := by omega
    have hsucc : succ = k + a - N := by
      simp only [succ]
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt hlt2
    have hj : succ < k := by omega
    have hstep : k - succ = b := by
      have hbsub : b = N - a := by omega
      have : k - (k + a - N) = N - a := by omega
      simpa [hsucc, hbsub] using this
    have hdist : phaseDist goldenStep k succ = 1 - phase goldenStep b := by
      have hneB : phase goldenStep (k - succ) ≠ 0 := by
        rw [hstep]
        exact goldenStep_noReturn b hb.1
      have hsub := phaseDist_sub goldenStep hj hneB
      rwa [hstep] at hsub
    rw [ite_eq_right hkadd]
    apply gapAt_eq_of_is_min
    · exact ⟨succ, hs, hne, hdist⟩
    · intro i hi hine
      rw [← hdist]
      exact hmin i hi hine

/-- **THEOREM**. For the golden step `α = φ − 1` and `N = fib n` with `n ≥ 3`, the forward gaps
take exactly two lengths, and the larger is `φ` times the smaller. -/
theorem golden_gaps (n : ℕ) (hn : 3 ≤ n) :
    ∃ s ℓ : ℝ, 0 < s ∧ s < ℓ ∧ ℓ = φ * s ∧
      (∀ k < Nat.fib n, gapAt goldenStep (Nat.fib n) k = s ∨
        gapAt goldenStep (Nat.fib n) k = ℓ) ∧
      (∃ k < Nat.fib n, gapAt goldenStep (Nat.fib n) k = s) ∧
      (∃ k < Nat.fib n, gapAt goldenStep (Nat.fib n) k = ℓ) := by
  set N := Nat.fib n
  set s := psiAbs ^ (n - 1)
  set ℓ := psiAbs ^ (n - 2)
  have hN : 0 < N := Nat.fib_pos.2 (by omega)
  have hspos : 0 < s := pow_pos psiAbs_pos _
  have hℓpos : 0 < ℓ := pow_pos psiAbs_pos _
  have hsℓ : s = ℓ * psiAbs := by
    simp only [s, ℓ]
    have hidx : n - 1 = (n - 2) + 1 := by omega
    rw [hidx]
    exact (pow_succ psiAbs (n - 2)).symm
  have hlt : s < ℓ := by
    rw [hsℓ]
    have : ℓ * psiAbs < ℓ * 1 := mul_lt_mul_of_pos_left psiAbs_lt_one hℓpos
    simpa using this
  have hratio : ℓ = φ * s := by
    have hφ : φ * psiAbs = 1 := by
      rw [psiAbs_eq_goldenStep, goldenStep_eq_inv, mul_inv_cancel₀ Real.goldenRatio_ne_zero]
    calc
      ℓ = ℓ * (φ * psiAbs) := by rw [hφ, mul_one]
      _ = φ * (ℓ * psiAbs) := by ring
      _ = φ * s := by rw [← hsℓ]
  have hpa := phase_goldenAbove n hn
  have hpb := compl_phase_goldenBelow n hn
  have h0lt : 0 < N := hN
  have h0 : gapAt goldenStep N 0 = phase goldenStep (goldenAbove n) := by
    have hlt : 0 + goldenAbove n < N := by
      simpa using (goldenAbove_mem n hn).2
    rw [golden_gapAt_eq n 0 hn h0lt, ite_eq_left hlt]
  have hbmem := goldenBelow_mem n hn
  have hb : gapAt goldenStep N (goldenBelow n) = 1 - phase goldenStep (goldenBelow n) := by
    have hnot : ¬ goldenBelow n + goldenAbove n < N := by
      have hadd := goldenAbove_add_below n hn
      omega
    rw [golden_gapAt_eq n (goldenBelow n) hn hbmem.2, ite_eq_right hnot]
  refine ⟨s, ℓ, hspos, hlt, hratio, ?_, ?_, ?_⟩
  · intro k hk
    rw [golden_gapAt_eq n k hn hk, hpa, hpb]
    by_cases hkadd : k + goldenAbove n < N
    · rw [ite_eq_left hkadd]
      rcases Nat.even_or_odd n with h | h
      · rw [ite_eq_left h]; left; rfl
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]; right; rfl
    · rw [ite_eq_right hkadd]
      rcases Nat.even_or_odd n with h | h
      · rw [ite_eq_left h]; right; rfl
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]; left; rfl
  · rcases Nat.even_or_odd n with h | h
    · refine ⟨0, h0lt, ?_⟩
      rw [h0, hpa, ite_eq_left h]
    · refine ⟨goldenBelow n, hbmem.2, ?_⟩
      rw [hb, hpb, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
  · rcases Nat.even_or_odd n with h | h
    · refine ⟨goldenBelow n, hbmem.2, ?_⟩
      rw [hb, hpb, ite_eq_left h]
    · refine ⟨0, h0lt, ?_⟩
      rw [h0, hpa, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

end Unification.ThreeGap
