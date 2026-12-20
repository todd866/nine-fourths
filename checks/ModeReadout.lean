import Unification.QuantumClassicalCrossover
import Unification.NavierStokesSubstrate
import Unification.OscillatorNavierStokes.ReversibleHandover
import Unification.RegistrationCore

/-!
# How many active modes can one report distinguish?

Run `lake env lean ../../checks/ModeReadout.lean` from `lean/mathlib`.

For each finite active support the observer chooses one format and a code for its
mode labels. Both can change at each instant. The choice of format cannot itself
signal the input label. A report contains a member of a fixed finite type P and
d axes of m values each, with integer m ≥ 1 and d ≥ 0. Assuming each axis costs
c m² with c > 0, the exact capacity at credit B ≥ 0 is

    K = |P| · 2^⌊B/(4c)⌋.

Binary axes attain this because m ≤ 2^(m−1) and 4(m−1) ≤ m². This counts distinct
reports. It imposes no bound on the number of internal degrees of freedom.

Take the Leray lower bound and the energy bound as hypotheses. At a label t, any
finite active state reaching U(t) within energy e(t) needs at least U(t)²/E₀ modes.
The same U(t)² fixes the frequency Ω = U(t)²/ν. If the single-mode Gaussian rate
at Ω falls strictly below its value at E₀ K n / ν, more than n labels share some
report for every affordable code. Taking the larger of that frequency threshold
and the bandwidth L gives a sufficient cutoff for both crowding and rate < γ/e.
The examples show why equality at the cutoff can still allow perfect readout.

Credit is assumed to be initial credit plus a fixed nonnegative allowance per
elapsed registration. A bounded count then supplies a uniform bound on credit.
Resolving every active label on qualifying supports arbitrarily near T forces
an unbounded count, incompatible with a shared clock with any bounded count.

This checks instantaneous label recovery. Coarse observables may still be exact.
The examples supply admissible states at two labels without asserting a solution
of a nonlinear evolution equation or a thermodynamic origin for the credit rule.
-/

namespace ModeReadout
open Set Unification.LerayRegistration Unification.OscillatorNavierStokes
open Unification.QuantumClassicalCrossover Unification.RegistrationCore
open HilbertSpine.NavierStokesSubstrate
noncomputable section

private def bits (c credit : ℝ) : ℕ := ⌊credit / (4 * c)⌋₊

-- The second factor is the local record. The first is a retained partner.
private abbrev Report (P : Type*) (d m : ℕ) := P × (Fin d → Fin m)

variable {cost : ℝ → ℝ} {c credit : ℝ} {d m : ℕ}

private theorem capacity (P : Type*) [Fintype P]
    (pin : InverseSquarePinning cost c) (hc : 0 < c) (hm : 1 ≤ m)
    (paid : (d : ℝ) * cost m ≤ credit) :
    Fintype.card (Report P d m) ≤ Fintype.card P * 2 ^ bits c credit := by
  -- One m-valued axis can be replaced by m−1 binary axes at no extra cost.
  have many : m ≤ 2 ^ (m - 1) := by
    have := Nat.lt_two_pow_self (n := m - 1)
    omega
  have cheap : 4 * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ)^2 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have fit : d * (m - 1) ≤ bits c credit := by
    rw [pin _ (by exact_mod_cast hm)] at paid
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity : 0 < 4 * c), Nat.cast_mul]
    apply le_trans _ paid
    linarith only [mul_le_mul_of_nonneg_left cheap (show 0 ≤ (d : ℝ) * c by positivity)]
  simp only [Report, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  calc
    m ^ d ≤ (2 ^ (m - 1))^d := Nat.pow_le_pow_left many _
    _ = 2 ^ (d * (m - 1)) := by rw [← pow_mul, Nat.mul_comm (m - 1)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) fit

-- Zero paid axes are allowed. The format is fixed across all input
-- labels at a given instant, so its choice carries no extra message.
private theorem exactCapacity (P S : Type*) [Fintype P] [Fintype S]
    (pin : InverseSquarePinning cost c) (hc : 0 < c) (budget : 0 ≤ credit) :
    (∃ d m : ℕ, 1 ≤ m ∧ (d : ℝ) * cost m ≤ credit ∧ Nonempty (S ↪ Report P d m)) ↔
      Fintype.card S ≤ Fintype.card P * 2 ^ bits c credit := by
  constructor
  · rintro ⟨d, m, hm, paid, ⟨code⟩⟩
    exact (Fintype.card_le_of_embedding code).trans (capacity P pin hc hm paid)
  · intro hn
    refine ⟨bits c credit, 2, by decide, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
    · have h := (le_div_iff₀ (by positivity : 0 < 4 * c)).mp
        (Nat.floor_le (div_nonneg budget (by positivity : 0 ≤ 4 * c)))
      rw [pin _ (by norm_num)]
      norm_num
      unfold bits
      linarith
    · simpa only [Report, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hn

private theorem collision {S R : Type*} [Fintype S] [Fintype R]
    (record : S → R) {n : ℕ} (limit : Fintype.card R * n < Fintype.card S) :
    ∃ (group : Finset S) (report : R), n < group.card ∧ ∀ i ∈ group, record i = report := by
  classical
  obtain ⟨report, _, large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := record) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) limit
  exact ⟨_, report, large, fun _ hi => (Finset.mem_filter.mp hi).2⟩

section Window

variable (F : LerayBlowup) (H : EnergyBound F) (P : Type*) [Fintype P]

-- A label in the clocked model, before its terminal label.
private abbrev Label := ↥(Ico (0 : ℝ) F.T)
private def start : Label F := ⟨0, le_rfl, F.T_pos⟩

-- An upper bound on the frequency if each report covers at most n labels.
private def threshold (c credit : ℝ) (n : ℕ) :=
  H.E₀ * (↑(Fintype.card P * 2 ^ bits c credit * n : ℕ) : ℝ) / F.ν

private def cutoff (L c credit : ℝ) (n : ℕ) :=
  max L (threshold F H P c credit n)

private def Aliases (t : Label F) (cost : ℝ → ℝ) (credit : ℝ) (n : ℕ) : Prop :=
  ∀ x (s : Finset ℕ), ActiveOn x s → ‖x‖^2 ≤ H.e t → F.U t ≤ peak x →
    ∀ d m : ℕ, 1 ≤ m → (d : ℝ) * cost m ≤ credit →
    ∀ record : ↥s → Report P d m,
    ∃ (group : Finset ↥s) (report : Report P d m),
      n < group.card ∧ ∀ i ∈ group, record i = report

-- At a single label the Gaussian rate alone certifies crowding, given
-- the bandwidth, energy bound, viscosity and observer budget.
private theorem smallRate (pin : InverseSquarePinning cost c) (hc : 0 < c)
    {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) (t : Label F) (credit : ℝ) (n : ℕ)
    (slow : goldenRate γ L (viscousFrequency F t) <
      goldenRate γ L (threshold F H P c credit n)) :
    Aliases F H P t cost credit n := by
  have short : threshold F H P c credit n < viscousFrequency F t := by
    by_contra! h
    apply slow.not_ge
    have hΩ : 0 ≤ viscousFrequency F t := div_nonneg (sq_nonneg _) F.ν_pos.le
    unfold goldenRate
    apply mul_le_mul_of_nonneg_left _ hγ.le
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact pow_le_pow_left₀ (div_nonneg hΩ hL.le) (div_le_div_of_nonneg_right h hL.le) 2
  unfold threshold at short
  intro x s active energy covers d m hm paid record
  let N := Fintype.card P * 2 ^ bits c credit * n
  rw [viscousFrequency, div_lt_div_iff_of_pos_right F.ν_pos, mul_comm] at short
  have count := (required_modes F H t.property active.supportedIn energy covers).2
  have many : N < s.card := by
    have e := ((lt_div_iff₀ H.E₀_pos).mpr short).trans_le count
    exact_mod_cast e
  apply collision record
  rw [Fintype.card_coe]
  exact (Nat.mul_le_mul_right n (capacity P pin hc hm paid)).trans_lt many

-- Direct use of the same instantaneous U² in both imported comparisons.
private theorem window (pin : InverseSquarePinning cost c) (hc : 0 < c)
    {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) (credit : ℝ) (n : ℕ) :
    let B := cutoff F H P L c credit n
    handoverTime F B < F.T ∧
    ∀ t : Label F, handoverTime F B < t.val →
      goldenRate γ L (viscousFrequency F t) < γ * Real.exp (-1) ∧
      Aliases F H P t cost credit n := by
  let B := cutoff F H P L c credit n
  have above : L ≤ B := le_max_left _ _
  have pos := hL.trans_le above
  refine ⟨handoverTime_lt F pos, ?_⟩
  intro t ht
  have fast := viscousFrequency_gt F pos (t := t.val) ⟨ht, t.property.2⟩
  refine ⟨goldenRate_lt_of_gt hγ hL (above.trans_lt fast), ?_⟩
  apply smallRate F H P pin hc hγ hL
  have faster : threshold F H P c credit n < viscousFrequency F t :=
    (le_max_right _ _).trans_lt fast
  have nonneg : 0 ≤ threshold F H P c credit n :=
    div_nonneg (mul_nonneg H.E₀_pos.le (Nat.cast_nonneg _)) F.ν_pos.le
  unfold goldenRate
  apply mul_lt_mul_of_pos_left _ hγ
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right faster hL) (div_nonneg nonneg hL.le) (by decide)

-- A bounded observer may redesign its axes and change its encoding
-- at every label. Initial credit and the allowance per tick are fixed.
private theorem boundedObserver (pin : InverseSquarePinning cost c) (hc : 0 < c)
    {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) (A : TickCount (Label F)) (fin : A.Ends)
    (initial : ℝ) {unit : ℝ} (hu : 0 ≤ unit) :
    ∃ C : ℝ, ∀ n : ℕ,
      let B := cutoff F H P L c C n
      handoverTime F B < F.T ∧
      ∀ t : Label F, handoverTime F B < t.val →
        goldenRate γ L (viscousFrequency F t) < γ * Real.exp (-1) ∧
        Aliases F H P t cost (initial + unit * A.elapsed (start F) t) n := by
  obtain ⟨M, upper⟩ := fin
  let C := initial + unit * (M - A.count (start F))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨inside, both⟩ := window F H P pin hc hγ hL C n
  refine ⟨inside, fun t ht => ?_⟩
  have cap : initial + unit * A.elapsed (start F) t ≤ C := by
    have bound : A.count t ≤ M := upper (mem_range_self t)
    unfold C TickCount.elapsed
    gcongr
  obtain ⟨rate, crowded⟩ := both t ht
  exact ⟨rate, fun x s a b e d m hm paid =>
    crowded x s a b e d m hm (paid.trans cap)⟩

-- The observer need only resolve every label along a sequence
-- approaching F.T. A bounded comparison clock cannot share its rate.
private theorem resolvingClock (pin : InverseSquarePinning cost c) (hc : 0 < c)
    (A : TickCount (Label F)) (initial : ℝ) {unit : ℝ} (hu : 0 ≤ unit)
    (resolve : ∀ r < F.T, ∃ (t : Label F), ∃ x, ∃ s : Finset ℕ, r < t.val ∧
      ActiveOn x s ∧ ‖x‖^2 ≤ H.e t ∧ F.U t ≤ peak x ∧
      ∃ d m : ℕ, 1 ≤ m ∧ (d : ℝ) * cost m ≤ initial + unit * A.elapsed (start F) t ∧
        Nonempty (↥s ↪ Report P d m)) :
    A.Unending ∧ ∀ D : TickCount (Label F), D.Ends → ¬ A.SharedClock D := by
  suffices unbounded : A.Unending from
    ⟨unbounded, fun _ fin => no_shared_clock unbounded fin⟩
  by_contra bounded
  -- Any positive band will do. Only the record conclusion is needed.
  obtain ⟨C, all⟩ := boundedObserver F H P pin hc (γ := 1) (L := 1) one_pos one_pos
    A ((TickCount.not_unending_iff_ends A).mp bounded) initial hu
  obtain ⟨before, late⟩ := all 1
  obtain ⟨t, x, s, ht, active, energy, peakBound, d, m, hm, paid, ⟨code⟩⟩ := resolve _ before
  obtain ⟨group, w, size, same⟩ :=
    (late t ht).2 x s active energy peakBound d m hm paid code
  obtain ⟨i, hi, j, hj, diff⟩ := Finset.one_lt_card.mp size
  exact diff (code.injective ((same i hi).trans (same j hj).symm))

end Window

section Example
-- This is a Leray lower-bound datum. It asserts no PDE solution.
private def datum : LerayBlowup where
  T := 2
  ν := 1
  A := 3
  T_pos := by norm_num
  ν_pos := by norm_num
  A_pos := by norm_num
  U t := 3 * (2 - t) ^ (-(1 / 2 : ℝ))
  leray _ _ := le_rfl

private def bound : EnergyBound datum where
  e _ := 1
  E₀ := 1
  E₀_pos := one_pos
  bounded _ _ := le_rfl

private def sample : Label datum := ⟨1, by norm_num [datum]⟩
private def price (m : ℝ) := m^2
private theorem quadratic : InverseSquarePinning price 1 :=
  fun _ _ => (one_mul _).symm

private def edge : Label datum := ⟨7 / 8, by norm_num [datum]⟩

-- At the cutoff itself the rate equals the threshold and a full
-- readout is possible. The strict comparison in smallRate matters.
private theorem eightModes :
    handoverTime datum (cutoff datum bound (Fin 2) 8 1 8 1) = edge.val ∧
    goldenRate 1 8 (viscousFrequency datum edge) =
      goldenRate 1 8 (threshold datum bound (Fin 2) 1 8 1) ∧
    ¬ Aliases datum bound (Fin 2) edge price 8 1 := by
  have sq : (datum.U edge)^2 = 8 := by
    change (3 * ((2 : ℝ) - 7 / 8) ^ (-(1 / 2 : ℝ)))^2 = 8
    rw [mul_pow, ← Real.rpow_natCast ((2 - 7 / 8 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 - 7 / 8)]
    norm_num [Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [handoverTime, cutoff, threshold, bound, edge, datum, bits, max_def]
  · rw [viscousFrequency, sq]
    norm_num [threshold, bound, datum, bits]
  · intro crowd
    have energy : ‖spread 1 8‖^2 ≤ bound.e edge :=
      (spread_norm_sq zero_le_one (by decide : 1 ≤ 8)).le
    have covers : datum.U edge ≤ peak (spread 1 8) := by
      rw [spread_peak zero_le_one]
      norm_num
      exact Real.le_sqrt_of_sq_le sq.le
    obtain ⟨code⟩ : Nonempty (↥(Finset.Icc 1 (8 : ℕ)) ↪ Report (Fin 2) 2 2) := by
      apply Function.Embedding.nonempty_of_card_le
      norm_num [Report, Fintype.card_coe, Nat.card_Icc, Fintype.card_fun]
    obtain ⟨g, w, size, same⟩ := crowd _ _ (spread_active one_pos 8) energy covers
      2 2 (by decide) (by norm_num [price]) code
    obtain ⟨i, hi, j, hj, diff⟩ := Finset.one_lt_card.mp size
    exact diff (code.injective ((same i hi).trans (same j hj).symm))

-- At label 1, the spread state meets both bounds exactly. With a
-- two-valued partner, credit 8 buys 8 labels. Credit 12 buys 16.
private theorem nineModes :
    let S := ↥(Finset.Icc 1 (9 : ℕ))
    goldenRate 1 8 (viscousFrequency datum sample) < Real.exp (-1) ∧
    (∀ d m : ℕ, 1 ≤ m → (d : ℝ) * price m ≤ 8 →
      ∀ record : S → Report (Fin 2) d m, ∃ group : Finset S, 1 < group.card ∧
        ∃ report, ∀ i ∈ group, record i = report) ∧
    (∃ d m : ℕ, 1 ≤ m ∧ (d : ℝ) * price m ≤ 12 ∧ Nonempty (S ↪ Report (Fin 2) d m)) := by
  have t : handoverTime datum (cutoff datum bound (Fin 2) 8 1 8 1) < sample.val := by
    norm_num [handoverTime, cutoff, threshold, bound, sample, datum, bits, max_def]
  obtain ⟨rate, grouped⟩ := (window datum bound (Fin 2) quadratic one_pos
    (γ := 1) (L := 8) one_pos (by norm_num) 8 1).2 sample t
  refine ⟨by simpa using rate, ?_, ?_⟩
  · have energy : ‖spread 1 9‖^2 ≤ bound.e sample :=
      (spread_norm_sq zero_le_one (by decide : 1 ≤ 9)).le
    have covers : datum.U sample ≤ peak (spread 1 9) := by
      rw [spread_peak zero_le_one]
      norm_num [datum, sample]
    intro d m hm paid record
    obtain ⟨g, w, large, same⟩ :=
      grouped _ _ (spread_active one_pos 9) energy covers d m hm paid record
    exact ⟨g, large, w, same⟩
  · apply (exactCapacity (Fin 2) _ quadratic one_pos (by norm_num : (0 : ℝ) ≤ 12)).mpr
    norm_num [Fintype.card_coe, Nat.card_Icc, bits]
end Example

#print axioms exactCapacity
#print axioms smallRate
#print axioms window
#print axioms boundedObserver
#print axioms resolvingClock
#print axioms eightModes
#print axioms nineModes

end
end ModeReadout
