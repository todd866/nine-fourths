import DimensionalUnification.Hangs.Record
import DimensionalUnification.Hangs.Threshold
import DimensionalUnification.Hangs.WholeMaking

/-!
# When there is a record: where two modes line up

A record is an alignment (`Record`), and the whole's history keeps alignments and makes none. So "when is a record made?"
need not ask for an act, or for a clock. It can ask **where in the one state** there is a record. This file answers that for two modes.

The energy that two modes carry together depends on one thing, how far one leads the other: it is `1 + cos (θ q - θ p)` (`pair_energy`).
Whether each holds the record of the other depends on that too. So one relation between the two bears on both.

* `Pays`: the phases of the whole at which the two carry enough, above the whole's own mean, for one bit. This is the threshold of
  `Threshold`, asked of the state and not of a label (`registers_iff`). It is the same for the two modes in either order (`pays_symm`).
* `each_holds_the_other`: **where they pay, there is a record.** A state of the whole that is there only has no interference between the
  two halves of either mode's turn. The view of each mode is a record, and the other holds it.
* `pays_somewhere`: the undisturbed whole has a part where the two pay, and a part where they do not.
* `record_in_part`: the undisturbed whole shows no entropy at `p`. The part of it where the two pay shows `log 2` in halves of a turn, and
  `log 3` in thirds. The parts do interfere in the whole, and that is why it shows none.
* `comes_round`: the point that the whole's history has come to is in `Pays` again after every label, and out of it again.

To ask what the rest shows where a part of the one state stands so, with no clock outside, is what Page and Wootters did (1983). This is a
bridge to them, with the lead of one mode over another in the place of a clock.

**What the energy does here, and what it does not.** Lining up is enough for a record, and it is not needed: any fixed lead gives one,
whatever energy goes with it (`any_lead`). Nor does the energy limit what the record shows. What two modes carry above the mean is always
less than `log 3` (`less_than_three`), and yet the part where they pay shows `log 3` in thirds. What the threshold does fix is a width: how
far one mode may lead the other. Premise 20, that alignment is when enough energy passes to erase a bit, is therefore not reached here.
In this file no energy passes from anything to anything.

**Not shown.** Why we meet the part of the state where the two line up, and not the rest. That is the question of why one alternative is
met, in another form. A state that is in `Pays` does not stay there along the history, since one mode gains on the other. Its record does
stay (`Record.history_keeps`). Here the two that line up are the two that hold each other's record, while `Threshold` keeps the
record, the supply and the bath apart. If energy is never negative, no state is exactly in such a part, only as near as we like
(`ForwardOnly.never`, `Record.view_near`).
-/

namespace DimensionalUnification.When

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.Record DimensionalUnification.Alignment
open DimensionalUnification.WholeMaking (by_)
open scoped ComplexConjugate ComplexOrder

noncomputable section

/-! ## What two modes carry together -/

theorem unit_coe (x : ℝ) : unit (x : ModePhase) = Complex.exp (x * Complex.I) := by
  simp [unit, AddCircle.toCircle_apply_mk, Circle.coe_exp]

/-- **Two modes carry `1 + cos` of the lead of one over the other.** -/
theorem pair_energy (x y : ℝ) : collective ![(x : ModePhase), (y : ModePhase)] = 1 + Real.cos (y - x) := by
  have h : ‖∑ j, unit (![(x : ModePhase), (y : ModePhase)] j)‖ ^ 2 = 2 + 2 * Real.cos (y - x) := by
    rw [Fin.sum_univ_two]
    change ‖unit (x : ModePhase) + unit (y : ModePhase)‖ ^ 2 = _
    rw [unit_coe, unit_coe, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  rw [collective, intensity, h]
  push_cast
  ring

/-- **Where the two modes pay for a bit**: what they carry is above the whole's mean, `1`, by at least `log 2`. -/
def Pays (p q : Nat.Primes) : Set State := {θ | 1 + Real.log 2 ≤ collective ![θ p, θ q]}

/-- It is the threshold of `Threshold`, asked of the state. -/
theorem registers_iff (p q : Nat.Primes) (t : ℝ) : Registers ![p, q] (1 + Real.log 2) t ↔ flow t ∈ Pays p q := by
  have : reading ![p, q] t = ![flow t p, flow t q] := by
    funext j
    fin_cases j <;> rfl
  rw [Registers, this]
  rfl

/-- In real phases. -/
theorem pays_iff {p q : Nat.Primes} {θ : State} {x y : ℝ} (hx : θ p = x) (hy : θ q = y) :
    θ ∈ Pays p q ↔ Real.log 2 ≤ Real.cos (y - x) := by
  change 1 + Real.log 2 ≤ collective ![θ p, θ q] ↔ _
  rw [hx, hy, pair_energy, add_le_add_iff_left]

theorem exists_real (φ : ModePhase) : ∃ x : ℝ, φ = x := (QuotientAddGroup.mk_surjective φ).imp fun _ h => h.symm

/-- **Neither mode comes first.** -/
theorem pays_symm (p q : Nat.Primes) : Pays p q = Pays q p := by
  ext θ
  obtain ⟨x, hx⟩ := exists_real (θ p)
  obtain ⟨y, hy⟩ := exists_real (θ q)
  rw [pays_iff hx hy, pays_iff hy hx, ← Real.cos_neg, neg_sub]

/-- What two modes carry above the mean is always less than `log 3`. -/
theorem less_than_three (φ : Fin 2 → ModePhase) : collective φ < 1 + Real.log 3 := by
  have h : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have := collective_le φ
  push_cast at this
  linarith

/-! ## Where they pay, there is a record -/

/-- A quarter turn back. -/
def quarter : ModePhase := ((-(Real.pi / 2) : ℝ) : ModePhase)

theorem step_two_of_cos {u : ℝ} (h : 0 < Real.cos u) : step 2 ((u + Real.pi / 2 : ℝ) : ModePhase) = 0 := by
  have hπ := Real.pi_pos
  rw [step_coe]
  have e : (u + Real.pi / 2) * (2 : ℕ) / (2 * Real.pi) = (u + Real.pi / 2) / Real.pi := by
    push_cast
    field_simp
  rw [e]
  set k : ℤ := ⌊(u + Real.pi / 2) / Real.pi⌋ with hk
  rcases Int.even_or_odd k with hev | hodd
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr (by exact_mod_cast hev.two_dvd)
  · exfalso
    have h1 : (k : ℝ) * Real.pi ≤ u + Real.pi / 2 := (le_div_iff₀ hπ).mp (Int.floor_le _)
    have h2 : u + Real.pi / 2 < (k + 1 : ℝ) * Real.pi := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one _)
    have h3 : 0 ≤ Real.sin (u + Real.pi / 2 - k * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_int_mul_pi, hodd.neg_one_zpow, Real.sin_add_pi_div_two] at h3
    linarith

/-- Where the two pay, neither leads the other by a quarter turn. -/
theorem step_of_pays {p q : Nat.Primes} {θ : State} (h : θ ∈ Pays p q) : step 2 (θ q - θ p - quarter) = 0 := by
  obtain ⟨x, hx⟩ := exists_real (θ p)
  obtain ⟨y, hy⟩ := exists_real (θ q)
  have hc : 0 < Real.cos (y - x) := (Real.log_pos one_lt_two).trans_le ((pays_iff hx hy).mp h)
  rw [hx, hy, quarter, ← AddCircle.coe_sub, ← AddCircle.coe_sub, sub_neg_eq_add]
  exact step_two_of_cos hc

/-- Nor by a sixth of one. -/
theorem step_three_of_pays {p q : Nat.Primes} {θ : State} (h : θ ∈ Pays p q) :
    step 3 (θ q - θ p - ((-(Real.pi / 3) : ℝ) : ModePhase)) = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨x, hx⟩ := exists_real (θ p)
  obtain ⟨y, hy⟩ := exists_real (θ q)
  have hc : 1 / 2 < Real.cos (y - x) := by
    have := (pays_iff hx hy).mp h
    linarith [Real.log_two_gt_d9]
  set v := toIocMod Real.two_pi_pos (-Real.pi) (y - x) with hv
  obtain ⟨m1, m2⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (y - x)
  have hk : y - x = v + toIocDiv Real.two_pi_pos (-Real.pi) (y - x) * (2 * Real.pi) := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (y - x)
    rw [zsmul_eq_mul] at this
    exact this.symm
  have e : ((y - x : ℝ) : ModePhase) = (v : ModePhase) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨toIocDiv Real.two_pi_pos (-Real.pi) (y - x), by rw [zsmul_eq_mul]; linarith⟩
  have hc' : 1 / 2 < Real.cos v := by rwa [hk, Real.cos_add_int_mul_two_pi] at hc
  have ha : |v| < Real.pi / 3 := by
    by_contra hge
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩ : |v| ≤ Real.pi) (not_lt.mp hge)
    rw [Real.cos_abs, Real.cos_pi_div_three] at this
    linarith
  obtain ⟨a1, a2⟩ := abs_lt.mp ha
  rw [hx, hy, ← AddCircle.coe_sub, e, ← AddCircle.coe_sub, step_coe]
  have fl : ⌊(v - -(Real.pi / 3)) * (3 : ℕ) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    push_cast
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  rw [fl, Int.cast_zero]

/-- One mode, as what is read. -/
abbrev one (p : Nat.Primes) : Fin 1 → Nat.Primes := fun _ => p

variable {p q : Nat.Primes} {ψ : State → ℂ}

/-- **Any fixed lead gives a record.** Wherever one mode leads the other by a fixed amount, to within a step, there is one. So the energy
does not make it. -/
theorem any_lead {N : ℕ} [NeZero N] (hpq : p ≠ q) (s : ModePhase) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (hs : ∀ θ, ψ θ ≠ 0 → step N (θ q - θ p - s) = 0) :
    view N (one p) h = diagonal fun c => (((weights N (one p) ψ h1).prob c : ℝ) : ℂ) :=
  record (injective_of_subsingleton _) (measurableSet_window (one p) (one q) fun _ => s)
    (window_tells (injective_of_subsingleton _) (fun _ _ => hpq) _) h h1 fun θ hθ _ => hs θ hθ

/-- **THEOREM** (each holds the record of the other). Let the whole be in a state that is only where the two modes pay for a bit. Then
the view of either mode is a record: it has the Born weights and no interference. -/
theorem each_holds_the_other (hpq : p ≠ q) (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1)
    (hs : ∀ θ, ψ θ ≠ 0 → θ ∈ Pays p q) :
    (view 2 (one p) h = diagonal fun c => (((weights 2 (one p) ψ h1).prob c : ℝ) : ℂ)) ∧
      view 2 (one q) h = diagonal fun c => (((weights 2 (one q) ψ h1).prob c : ℝ) : ℂ) :=
  ⟨any_lead hpq quarter h h1 fun θ hθ => step_of_pays (hs θ hθ),
    any_lead hpq.symm quarter h h1 fun θ hθ => step_of_pays (pays_symm p q ▸ hs θ hθ)⟩

/-! ## The undisturbed whole -/

theorem continuous_pair (p q : Nat.Primes) : Continuous fun θ : State => collective ![θ p, θ q] := by
  refine (continuous_intensity.div_const _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact continuous_apply p
  · exact continuous_apply q

theorem measurableSet_pays (p q : Nat.Primes) : MeasurableSet (Pays p q) :=
  (isClosed_le continuous_const (continuous_pair p q)).measurableSet

/-- **THEOREM.** In the undisturbed whole there is a part where the two modes pay, and a part where they do not. -/
theorem pays_somewhere (hpq : p ≠ q) : 0 < haar.real (Pays p q) ∧ 0 < haar.real (Pays p q)ᶜ := by
  have pos : ∀ U : Set State, IsOpen U → U.Nonempty → ∀ A, U ⊆ A → 0 < haar.real A := fun U hU hn A hA =>
    ENNReal.toReal_pos ((hU.measure_pos haar hn).trans_le (measure_mono hA)).ne' (measure_ne_top _ _)
  constructor
  · refine pos {θ | 1 + Real.log 2 < collective ![θ p, θ q]} (isOpen_lt continuous_const (continuous_pair p q)) ⟨0, ?_⟩ _
      fun θ hθ => le_of_lt (show 1 + Real.log 2 < collective ![θ p, θ q] from hθ)
    change 1 + Real.log 2 < collective ![((0 : ℝ) : ModePhase), ((0 : ℝ) : ModePhase)]
    rw [pair_energy, sub_self, Real.cos_zero]
    linarith [Real.log_two_lt_d9]
  · refine pos {θ | collective ![θ p, θ q] < 1 + Real.log 2} (isOpen_lt (continuous_pair p q) continuous_const)
      ⟨Pi.single q ((Real.pi : ℝ) : ModePhase), ?_⟩ _ fun θ hθ =>
        not_le.mpr (show collective ![θ p, θ q] < 1 + Real.log 2 from hθ)
    change collective ![(Pi.single q ((Real.pi : ℝ) : ModePhase) : State) p, (Pi.single q ((Real.pi : ℝ) : ModePhase) : State) q] < _
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq]
    change collective ![((0 : ℝ) : ModePhase), ((Real.pi : ℝ) : ModePhase)] < 1 + Real.log 2
    rw [pair_energy, sub_zero, Real.cos_pi]
    linarith [Real.log_pos one_lt_two]

/-- The part of the undisturbed whole where the two modes pay. -/
def there (p q : Nat.Primes) : State → ℂ := (Pays p q).indicator fun _ => (((√(haar.real (Pays p q)))⁻¹ : ℝ) : ℂ)

theorem memLp_there : MemLp (there p q) 2 haar := (memLp_const _).indicator (measurableSet_pays p q).nullMeasurableSet

theorem normSq_there (θ : State) :
    Complex.normSq (there p q θ) = (Pays p q).indicator (fun _ => (haar.real (Pays p q))⁻¹) θ := by
  by_cases h : θ ∈ Pays p q
  · rw [there, Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt measureReal_nonneg]
  · rw [there, Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]

theorem there_unit (hpq : p ≠ q) : ∫ θ, Complex.normSq (there p q θ) ∂haar = 1 := by
  simp only [normSq_there]
  rw [integral_indicator (measurableSet_pays p q), setIntegral_const, smul_eq_mul, mul_inv_cancel₀ (pays_somewhere hpq).1.ne']

/-- Both modes turned by the same number of steps. -/
def together (N : ℕ) [NeZero N] (p q : Nat.Primes) (k : ZMod N) : State := by_ p k + by_ q k

variable {N : ℕ} [NeZero N]

theorem together_pays (hpq : p ≠ q) (k : ZMod N) (θ : State) : together N p q k + θ ∈ Pays p q ↔ θ ∈ Pays p q := by
  obtain ⟨x, hx⟩ := exists_real (θ p)
  obtain ⟨y, hy⟩ := exists_real (θ q)
  obtain ⟨a, ha⟩ := exists_real (turn k)
  have e1 : (together N p q k + θ) p = ((a + x : ℝ) : ModePhase) := by
    rw [together, Pi.add_apply, Pi.add_apply, by_, by_, Pi.single_eq_same, Pi.single_eq_of_ne hpq, add_zero, hx, ha, AddCircle.coe_add]
  have e2 : (together N p q k + θ) q = ((a + y : ℝ) : ModePhase) := by
    rw [together, Pi.add_apply, Pi.add_apply, by_, by_, Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, zero_add, hy, ha,
      AddCircle.coe_add]
  rw [pays_iff e1 e2, pays_iff hx hy, add_sub_add_left_eq_sub]

theorem together_read (hpq : p ≠ q) (k : ZMod N) (θ : State) :
    read N (one p) (together N p q k + θ) = (fun _ => k) + read N (one p) θ := by
  funext X
  change step N ((together N p q k + θ) p) = k + step N (θ p)
  rw [together, Pi.add_apply, Pi.add_apply, by_, by_, Pi.single_eq_same, Pi.single_eq_of_ne hpq, add_zero, step_turn]

/-- Every step of a mode's turn has the same weight there. -/
theorem weights_there (hpq : p ≠ q) (c : Fin 1 → ZMod N) : (weights N (one p) (there p q) (there_unit hpq)).prob c = 1 / N := by
  set P := weights N (one p) (there p q) (there_unit hpq) with hP
  have all : ∀ c, P.prob c = P.prob 0 := fun c => by
    have m := (measurePreserving_add_left haar (together N p q (c 0))).setIntegral_preimage_emb (measurableEmbedding_addLeft _)
      (fun θ => Complex.normSq (there p q θ)) (read N (one p) ⁻¹' {c})
    have hc : (fun _ => c 0) = c := funext fun X => by rw [Subsingleton.elim X 0]
    have e : (fun θ => together N p q (c 0) + θ) ⁻¹' (read N (one p) ⁻¹' {c}) = read N (one p) ⁻¹' {0} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, together_read hpq, hc, add_eq_left]
    have f : ∀ θ, Complex.normSq (there p q (together N p q (c 0) + θ)) = Complex.normSq (there p q θ) := fun θ => by
      rw [normSq_there, normSq_there]
      by_cases h : θ ∈ Pays p q
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((together_pays hpq _ θ).mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (together_pays hpq _ θ).mp h)]
    rw [e] at m
    simp only [f] at m
    exact m.symm
  have s := P.sum_eq_one
  rw [Finset.sum_congr rfl fun c _ => all c, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, pow_one] at s
  rw [all, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N)), mul_comm]
  exact s

/-- If the lead is settled to within a step, that part shows as much as the steps allow. -/
theorem shows_all (hpq : p ≠ q) (s : ModePhase) (hs : ∀ θ ∈ Pays p q, step N (θ q - θ p - s) = 0) :
    Cut.entropy (Cut.seen_posSemidef (wave N (one p) (memLp_there (p := p) (q := q)))).isHermitian = Real.log N := by
  refine (entropy_diagonal _ _ (any_lead hpq s memLp_there (there_unit hpq) fun θ h =>
    hs θ (by_contra fun hn => h (Set.indicator_of_notMem hn _)))).trans ?_
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [shannonEntropy, weights_there hpq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, one_div, Real.log_inv, pow_one]
  field_simp

/-- **THEOREM** (the record is in the part). The undisturbed whole shows no entropy at a mode, however finely it is read. The part of it
where that mode lines up with another shows `log 2` in halves of a turn and `log 3` in thirds. -/
theorem record_in_part (hpq : p ≠ q) :
    (∀ (N : ℕ) [NeZero N], Cut.entropy (Cut.seen_posSemidef (wave N (one p) (memLp_const (1 : ℂ)))).isHermitian = 0) ∧
      Cut.entropy (Cut.seen_posSemidef (wave 2 (one p) (memLp_there (p := p) (q := q)))).isHermitian = Real.log 2 ∧
        Cut.entropy (Cut.seen_posSemidef (wave 3 (one p) (memLp_there (p := p) (q := q)))).isHermitian = Real.log 3 := by
  refine ⟨fun N _ => (view_holds_nothing (injective_of_subsingleton _)).1, ?_, ?_⟩
  · exact_mod_cast shows_all (N := 2) hpq quarter fun θ h => step_of_pays h
  · exact_mod_cast shows_all (N := 3) hpq _ fun θ h => step_three_of_pays h

/-! ## Along the history -/

/-- **THEOREM.** After every label the point that the history has come to is where the two modes pay, and after every label it is where they
do not. This is about that point. It does not say that a record comes and goes. -/
theorem comes_round (hpq : p ≠ q) (a : ℝ) : (∃ t > a, flow t ∈ Pays p q) ∧ ∃ t > a, flow t ∉ Pays p q := by
  have hv : Injective ![p, q] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hpq, hpq.symm]
  have visit : ∀ U : Set (Fin 2 → ModePhase), IsOpen U → U.Nonempty → ∃ t > a, reading ![p, q] t ∈ U := fun U hU hn => by
    obtain ⟨t, ht, -, h⟩ := joint_visit (L := fun _ : Fin 0 => 1) (p := Fin.elim0) (fun i => i.elim0) hv (fun i => i.elim0) hU hn
      (fun i => i.elim0) a
    exact ⟨t, ht, h⟩
  have hc : Continuous (collective (N := 2)) := continuous_intensity.div_const _
  constructor
  · obtain ⟨t, ht, h⟩ := visit {φ | 1 + Real.log 2 < collective φ} (isOpen_lt continuous_const hc)
      ⟨![((0 : ℝ) : ModePhase), ((0 : ℝ) : ModePhase)], by
        change 1 + Real.log 2 < collective ![((0 : ℝ) : ModePhase), ((0 : ℝ) : ModePhase)]
        rw [pair_energy, sub_self, Real.cos_zero]
        linarith [Real.log_two_lt_d9]⟩
    exact ⟨t, ht, (registers_iff p q t).mp (le_of_lt h)⟩
  · obtain ⟨t, ht, h⟩ := visit {φ | collective φ < 1 + Real.log 2} (isOpen_lt hc continuous_const)
      ⟨![((0 : ℝ) : ModePhase), ((Real.pi : ℝ) : ModePhase)], by
        change collective ![((0 : ℝ) : ModePhase), ((Real.pi : ℝ) : ModePhase)] < 1 + Real.log 2
        rw [pair_energy, sub_zero, Real.cos_pi]
        linarith [Real.log_pos one_lt_two]⟩
    exact ⟨t, ht, fun h' => (not_le.mpr h) ((registers_iff p q t).mpr h')⟩

end

end DimensionalUnification.When

#print axioms DimensionalUnification.When.each_holds_the_other
#print axioms DimensionalUnification.When.pays_somewhere
#print axioms DimensionalUnification.When.record_in_part
#print axioms DimensionalUnification.When.comes_round
#print axioms DimensionalUnification.When.less_than_three
