import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Unification.RegistrationSpine.Windows

/-! # Autonomous phase gates under a shared motion parameter

Consolidated from registration-clocks at 8291d60. See docs/REGISTRATION_SPINE.md. -/

/-! A state-dependent reversible oscillator model. The readout is local
to each pair. Finite cutoffs appear only in the analysis of its support. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace BeatClock

abbrev State := ℕ → ℝ

def flow (ω : State) (t : ℝ) (x : State) : State := fun j => x j + ω j*t

theorem flow_add (ω x : State) (s t : ℝ) :
    flow ω t (flow ω s x) = flow ω (s+t) x := by ext; simp [flow]; ring

theorem inverse (ω x : State) (t : ℝ) : flow ω (-t) (flow ω t x) = x := by
  rw [flow_add, add_neg_cancel]
  ext; simp [flow]

def gate (a : ℝ) := (1+cos a)/2

/-- Smooth phases, continuous local response. Full overlap product when
cosine similarity is at most -1/4, idle when it is nonnegative. -/
def response (a b : ℝ) := max (gate a * gate b) (min 1 (1+4*cos (b-a)))

theorem gate_range (a : ℝ) : 0 ≤ gate a ∧ gate a ≤ 1 := by
  unfold gate
  constructor <;> linarith [neg_one_le_cos a, cos_le_one a]

theorem response_range (a b : ℝ) : 0 ≤ response a b ∧ response a b ≤ 1 := by
  unfold response
  exact ⟨(mul_nonneg (gate_range a).1 (gate_range b).1).trans (le_max_left _ _),
    max_le ((mul_le_of_le_one_left (gate_range b).1 (gate_range a).2).trans (gate_range b).2) (min_le_left _ _)⟩

theorem idle {a b : ℝ} (h : 0 ≤ cos (b-a)) : response a b = 1 :=
  le_antisymm (response_range a b).2 ((le_min le_rfl (by linarith)).trans (le_max_right _ _))

theorem full {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b = gate a * gate b := by
  unfold response
  exact max_eq_left ((min_le_right _ _).trans
    ((show 1+4*cos (b-a) ≤ 0 by linarith).trans (mul_nonneg (gate_range a).1 (gate_range b).1)))

theorem suppressed {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b ≤ 3/4 := by
  rw [full h]
  have hc := cos_le_one (b+a)
  rw [cos_add] at hc
  rw [cos_sub] at h
  have hs : (cos a + cos b)^2 ≤ 2 := by
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sq_nonneg (sin a + sin b)]
  have ht : cos a + cos b ≤ 3/2 := by nlinarith
  unfold gate
  nlinarith

def gap (x : State) (i : ℕ) := x (2*i+1) - x (2*i)

structure Band (ω x : State) : Prop where
  initial : ∀ i, |gap x i| ≤ π/8
  lower : ∀ i : ℕ, 9*π ≤ (i+8:ℝ)*gap ω i
  upper : ∀ i : ℕ, (i+8:ℝ)*gap ω i ≤ 10*π

def pair (x : State) (i : ℕ) := response (x (2*i)) (x (2*i+1))
def read (N : ℕ) (x : State) := ∏ i ∈ Finset.range N, pair x i

theorem gap_flow (ω x : State) (t : ℝ) (i : ℕ) :
    gap (flow ω t x) i = gap x i + gap ω i * t := by
  unfold gap flow
  ring

theorem cos_band {y : ℝ} (hl : 5*π/8 ≤ y) (hu : y ≤ 11*π/8) :
    cos y ≤ -1/4 := by
  have h := le_sin_mul (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hz : π/8 ≤ y-π/2 := by linarith
  have hw : π/8 ≤ 3*π/2-y := by linarith
  rw [show π/2*(1/4) = π/8 by ring] at h
  rcases le_total y π with hy|hy
  · have hi := h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hz)
    rw [sin_sub, cos_pi_div_two, sin_pi_div_two] at hi
    linarith
  · have hi := h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hw)
    rw [show 3*π/2-y = π-(y-π/2) by ring, sin_pi_sub, sin_sub, cos_pi_div_two, sin_pi_div_two] at hi
    linarith

variable {ω x : State}

theorem moving_band (h : Band ω x) (i : ℕ) (t : ℝ)
    (lo : 8*t ≤ (i:ℝ)+8) (hi : (i:ℝ)+8 ≤ 12*t) :
    cos (gap (flow ω t x) i) ≤ -1/4 := by
  have ht : 0 ≤ t := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
  have hp : 0 < (i:ℝ)+8 := by positivity
  have hl : 3*π/4 ≤ gap ω i * t := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.lower i) ht, mul_le_mul_of_nonneg_right hi pi_pos.le]
  have hu : gap ω i * t ≤ 5*π/4 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.upper i) ht, mul_le_mul_of_nonneg_right lo pi_pos.le]
  rw [gap_flow]
  exact cos_band (by linarith [(abs_le.mp (h.initial i)).1]) (by linarith [(abs_le.mp (h.initial i)).2])

theorem inactive (h : Band ω x) (i : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hi : 32*t ≤ (i:ℝ)+8) : pair (flow ω t x) i = 1 := by
  have hp : 0 < (i:ℝ)+8 := by positivity
  have hl : 0 ≤ gap ω i := nonneg_of_mul_nonneg_right (by linarith [h.lower i, pi_pos]) hp
  have hu : gap ω i * t ≤ 5*π/16 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right (h.upper i) ht, mul_le_mul_of_nonneg_right hi pi_pos.le]
  apply idle
  change 0 ≤ cos (gap (flow ω t x) i)
  rw [gap_flow]
  exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp (h.initial i)).1, mul_nonneg hl ht, pi_pos],
    by linarith [(abs_le.mp (h.initial i)).2, pi_pos]⟩).le

/-- The rate depends only on the state. No truncation or time-dependent index is an input. -/
def rate (y : State) := ⨅ N : ℕ, read N y

theorem read_nonneg (y : State) (N : ℕ) : 0 ≤ read N y :=
  Finset.prod_nonneg fun _ _ => (response_range _ _).1

theorem rate_le (y : State) (N : ℕ) : rate y ≤ read N y :=
  ciInf_le (show BddBelow (Set.range (fun n => read n y)) from
    ⟨0, by rintro _ ⟨n,rfl⟩; exact read_nonneg y n⟩) N

theorem rate_eq (h : Band ω x) {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hn : 32*t ≤ N) :
    rate (flow ω t x) = read N (flow ω t x) := by
  refine le_antisymm (rate_le _ _) (le_ciInf fun k => ?_)
  unfold read
  rcases le_total N k with hk|hk
  · refine le_of_eq (Finset.prod_subset (Finset.range_mono hk) ?_)
    intro i _ hi
    have hni := Nat.le_of_not_lt (fun hl => hi (Finset.mem_range.mpr hl))
    exact inactive h i ht (by linarith [show (N:ℝ) ≤ i by exact_mod_cast hni])
  · exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hk)
      (fun _ _ => (response_range _ _).1) (fun _ _ _ => (response_range _ _).2)

theorem start (h : Band ω x) : rate x = 1 := by
  have eq := rate_eq h (le_refl (0:ℝ)) (N := 0) (by simp)
  have h0 : flow ω 0 x = x := by ext i; simp [flow]
  rw [h0,read,Finset.range_zero,Finset.prod_empty] at eq
  exact eq

theorem block (h : Band ω x) (m : ℕ) {t : ℝ} (ht : t ∈ Icc ((m:ℝ)+2) (m+3)) :
    rate (flow ω t x) ≤ (3/4:ℝ)^(4*m) := by
  let I := Finset.Ico (8*m+16) (12*m+16)
  have hc : I.card = 4*m := by unfold I; rw [Nat.card_Ico]; omega
  have sub : I ⊆ Finset.range (12*m+16) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine (rate_le _ (12*m+16)).trans ?_
  unfold read
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => (response_range _ _).1)
    (fun _ _ _ => (response_range _ _).2)).trans ?_
  rw [← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (response_range _ _).1) ?_
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
  have l : 8*(m:ℝ)+16 ≤ i := by exact_mod_cast lo
  have u : (i:ℝ) < 12*m+16 := by exact_mod_cast up
  exact suppressed (moving_band h i t (by linarith [ht.2]) (by linarith [ht.1]))

theorem envelope (h : Band ω x) (t : ℝ) :
    rate (flow ω t x) ≤ exp (3-t) := by
  by_cases ht : t < 2
  · have h0 := rate_le (flow ω t x) 0
    simp only [read, Finset.range_zero, Finset.prod_empty] at h0
    exact h0.trans (one_le_exp_iff.mpr (by linarith))
  let n := ⌊t-2⌋₊
  have l : (n:ℝ) ≤ t-2 := Nat.floor_le (by linarith)
  have u : t-2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine (block h n ⟨by linarith,by linarith⟩).trans ?_
  have hq : (3:ℝ)/4 ≤ exp (-1/4) := by linarith [add_one_le_exp (-1/4)]
  refine (pow_le_pow_left₀ (by norm_num) hq (4*n)).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith

end BeatClock
end

/-! Finite agreement and opposite long-time verdicts. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace BeatClock
variable {ω x : State}

theorem continuous_read (ω x : State) (N : ℕ) :
    Continuous fun t => read N (flow ω t x) := by
  unfold read pair response gate flow
  fun_prop

theorem finite_agreement (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) {N : ℕ} (hn : 32*T ≤ N) :
    (∫ t in (0:ℝ)..T, rate (flow ω t x)) = ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t hmem
  exact rate_eq h hmem.1 (by linarith [hmem.2])

theorem budget (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, rate (flow ω t x)) ≤ exp 3 - exp (3-T) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32*T)
  rw [finite_agreement h ht hN.le]
  have hi : Continuous (fun t : ℝ => exp (3-t)) := by fun_prop
  have b := intervalIntegral.integral_mono_on ht
    ((continuous_read ω x N).intervalIntegrable (μ := volume) 0 T)
    (hi.intervalIntegrable 0 T) (fun t hmem => by
      rw [← rate_eq h hmem.1 (by linarith [hmem.2] : 32*t ≤ N)]
      exact envelope h t)
  rw [intervalIntegral.integral_comp_sub_left exp, sub_zero, integral_exp] at b
  exact b

def alwaysOn (ω x : State) (N : ℕ) (t : ℝ) :=
  PrimeWindow.value (fun j => ω j/2) (fun j => (x j + π)/2) (Finset.range (2*N)) t

theorem comparison (ω x : State) (N : ℕ) (t : ℝ) :
    alwaysOn ω x N t ≤ read N (flow ω t x) := by
  unfold alwaysOn PrimeWindow.value read
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    refine mul_le_mul ih ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (read_nonneg _ _)
    rw [PrimeWindow.phase_gate, PrimeWindow.phase_gate]
    unfold pair flow response gate
    rw [add_comm (ω (2*n)*t), add_comm (ω (2*n+1)*t)]
    exact le_max_left _ _

/-- Each fixed truncation advances at least linearly for late horizons. -/
theorem linear_floor (x : State) (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ j, a ≤ ω j / 2) {T : ℝ} (ht : 0 < T) (hs : π/a ≤ T) :
    T * exp (-(2*(2*N:ℝ)*log 4+1)) < ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  have hc : Continuous (alwaysOn ω x N) := by unfold alwaysOn PrimeWindow.value; fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 T
  have cmp := intervalIntegral.integral_mono_on ht.le hi
    ((continuous_read ω x N).intervalIntegrable _ _) (fun t _ => comparison ω x N t)
  apply lt_of_lt_of_le _ cmp
  by_contra! bad
  let U := Finset.range (2*N)
  have mass : (∫ t in (0:ℝ)..0+T, alwaysOn ω x N t) ≤ T * exp (-(2*(2*N:ℝ)*log 4+1)) :=
    by simpa only [zero_add] using bad
  have e := PrimeWindow.recruitment (fun i => ω i/2) (fun i => (x i+π)/2) U ht
    (fun i _ => lt_of_lt_of_le ha (hw i)) (fun _ => U) (s := 0)
    (fun _ _ => Finset.Subset.refl _) (by rw [zero_add]; exact hi) mass
  have z := PrimeWindow.union_bound (fun i => ω i/2) U ha (fun i _ => hw i) e
  unfold U at z
  rw [Finset.card_range] at z
  push_cast at z
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2*N:ℝ)*log 4)]

theorem unbounded (x : State) (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ j, a ≤ ω j / 2) (M : ℝ) :
    ∃ T : ℝ, 0 < T ∧ M < ∫ t in (0:ℝ)..T, read N (flow ω t x) := by
  let c := exp (-(2*(2*N:ℝ)*log 4+1))
  let T := max (π/a) (M/c)
  have ht : π/a ≤ T := le_max_left _ _
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  exact ⟨T, hp, lt_of_le_of_lt ((div_le_iff₀ (show 0 < c from exp_pos _)).mp (le_max_right _ _))
    (linear_floor x N ha hw hp ht)⟩
end BeatClock
end

noncomputable section
open Real Set MeasureTheory
namespace BeatClock
variable {ω x : State}
theorem strong_pair {a b : ℝ} (h : cos (b-a) ≤ -1/4) :
    response a b ≤ 2/3 := by
  rw [full h]
  have hc := cos_le_one (b+a)
  rw [cos_add] at hc
  rw [cos_sub] at h
  have hs : (cos a + cos b)^2 ≤ 3/2 := by
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sq_nonneg (sin a + sin b)]
  have ht : cos a + cos b ≤ 5/4 := by nlinarith
  unfold gate
  nlinarith

theorem count_bound (h : Band ω x) (k d : ℕ) (t : ℝ)
    (band : ∀ i ∈ Finset.Ico k (k+d), 8*t ≤ (i:ℝ)+8 ∧ (i:ℝ)+8 ≤ 12*t) :
    rate (flow ω t x) ≤ (2/3:ℝ)^d := by
  let I := Finset.Ico k (k+d)
  have hc : I.card = d := by unfold I; rw [Nat.card_Ico]; omega
  have sub : I ⊆ Finset.range (k+d) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine (rate_le _ (k+d)).trans ?_
  unfold read
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => (response_range _ _).1)
    (fun _ _ _ => (response_range _ _).2)).trans ?_
  rw [← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (response_range _ _).1) ?_
  intro i hi
  exact strong_pair (moving_band h i t (band i hi).1 (band i hi).2)

def area (ω x : State) (T : ℝ) := ∫ t in (0:ℝ)..T, rate (flow ω t x)

theorem increment (h : Band ω x) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (bound : ∀ t ∈ Icc a b, rate (flow ω t x) ≤ c) :
    area ω x b ≤ area ω x a + (b-a)*c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32*b)
  unfold area
  rw [finite_agreement h (ha.trans hab) hN.le,
    finite_agreement h ha (by linarith : 32*a ≤ N)]
  have hi := (continuous_read ω x N).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  apply add_le_add_right
  have v := intervalIntegral.integral_mono_on hab (hi a b)
    (intervalIntegrable_const (c := c)) (fun t ht => by
      rw [← rate_eq h (ha.trans ht.1) (by linarith [ht.2] : 32*t ≤ N)]
      exact bound t ht)
  simpa using v

theorem early (h : Band ω x) (n : ℕ) (hn : n ≤ 4) :
    area ω x ((8+n:ℝ)/12) ≤ 2/3+1/6*(1-(2/3:ℝ)^n) := by
  induction n with
  | zero =>
    have v := increment h (a := 0) (b := 8/12) (c := 1) le_rfl (by norm_num)
      (fun t _ => by simpa [read] using rate_le (flow ω t x) 0)
    norm_num [area] at v ⊢
    exact v
  | succ n ih =>
    have hn' : (n:ℝ)+1 ≤ 4 := by exact_mod_cast hn
    push_cast
    have v := increment h (a := (8+n:ℝ)/12) (b := (8+(n+1):ℝ)/12)
      (c := (2/3:ℝ)^(n+1)) (by positivity) (by linarith) (fun t ht => by
        apply count_bound h 0 (n+1)
        intro i hi
        have le : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
        constructor
        · linarith [ht.2, Nat.cast_nonneg (α := ℝ) i]
        · linarith [ht.1, show (i:ℝ) ≤ n by exact_mod_cast le])
    rw [pow_succ] at v ⊢
    linarith [ih (by omega)]

theorem late (h : Band ω x) (n : ℕ) :
    area ω x (1+(n:ℝ)/4) ≤ 5/6+4/27*(1-(2/3:ℝ)^n) := by
  induction n with
  | zero =>
    have v := early h 4 le_rfl
    norm_num at v ⊢
    linarith
  | succ n ih =>
    push_cast
    have v := increment h (a := 1+(n:ℝ)/4) (b := 1+(n+1:ℝ)/4)
      (c := (2/3:ℝ)^(n+4)) (by positivity) (by linarith) (fun t ht => by
        have hl : 8 ≤ 8*t := by linarith [ht.1,Nat.cast_nonneg (α := ℝ) n]
        have hf : 8 ≤ ⌊8*t⌋₊ := Nat.le_floor (by norm_num; linarith)
        apply count_bound h (⌊8*t⌋₊-7) (n+4)
        intro i hi
        obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
        have a : ⌊8*t⌋₊+1 ≤ i+8 := by omega
        have b : i+8 ≤ ⌊8*t⌋₊+4+n := by omega
        have al : (⌊8*t⌋₊:ℝ)+1 ≤ (i:ℝ)+8 := by exact_mod_cast a
        have bl : (i:ℝ)+8 ≤ (⌊8*t⌋₊:ℝ)+4+n := by exact_mod_cast b
        constructor
        · linarith [Nat.lt_floor_add_one (8*t)]
        · linarith [ht.1, Nat.floor_le (by linarith : 0 ≤ 8*t)])
    rw [pow_add] at v
    rw [pow_succ]
    linarith

theorem subunit (h : Band ω x) {T : ℝ} (ht : 0 ≤ T) :
    area ω x T ≤ 53/54 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*T)
  let b := 1+(n:ℝ)/4
  have hb : T ≤ b := by unfold b; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (32*b)
  have v : area ω x T ≤ area ω x b := by
    unfold area
    rw [finite_agreement h ht (by linarith : 32*T ≤ N), finite_agreement h (ht.trans hb) hN.le]
    have hi := (continuous_read ω x N).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T b)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hb (fun t _ => read_nonneg _ _))
  exact v.trans ((late h n).trans (by linarith [show 0 ≤ (2/3:ℝ)^n by positivity]))
end BeatClock
end

/-! Phase recurrence and the price of a bounded record. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace BeatClock

abbrev Screen := ℕ → ℝ × ℝ
def showPhase (x : State) : Screen := fun i => (cos (x i), sin (x i))

/-- Arbitrarily late times at which every fixed finite group of phases
is as close as desired to the initial configuration. -/
theorem returns (ω x : State) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ (∀ n, 0 ≤ t n) ∧
      Tendsto (fun n => showPhase (flow ω (t n) x)) atTop (𝓝 (showPhase x)) := by
  let u := fun n : ℕ => showPhase (flow ω (n:ℝ) x)
  let box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hk : IsCompact {y : Screen | ∀ i, y i ∈ box} :=
    isCompact_pi_infinite fun _ => isCompact_Icc.prod isCompact_Icc
  have hx : ∀ n : ℕ, u n ∈ {y : Screen | ∀ i, y i ∈ box} := fun n i =>
    ⟨⟨neg_one_le_cos _, cos_le_one _⟩, ⟨neg_one_le_sin _, sin_le_one _⟩⟩
  obtain ⟨a,_,φ,hφ,hconv⟩ := hk.tendsto_subseq hx
  let j := fun n => n + φ n
  let t := fun n => (φ (j n):ℝ) - φ n
  have lower (n : ℕ) : (n:ℝ) ≤ t n := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show n+φ n ≤ φ (j n) from hφ.id_le (j n))
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n (φ n)) tendsto_id
  refine ⟨t,tendsto_atTop_mono lower tendsto_natCast_atTop_atTop,fun n => (Nat.cast_nonneg n).trans (lower n),
    tendsto_pi_nhds.mpr ?_⟩
  intro i
  let z := fun n => (flow ω (φ n:ℝ) x) i
  have c : Tendsto (fun n => cos (z n)) atTop (𝓝 (a i).1) := continuous_fst.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hconv i)
  have s : Tendsto (fun n => sin (z n)) atTop (𝓝 (a i).2) := continuous_snd.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hconv i)
  have one : (a i).1 * (a i).1 + (a i).2 * (a i).2 = 1 := by
    apply tendsto_nhds_unique ((c.mul c).add (s.mul s))
    simpa only [← sq, cos_sq_add_sin_sq] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  have cc : Tendsto (fun n => cos (z (j n) - z n)) atTop (𝓝 1) := by
    simp only [cos_sub]
    exact one ▸ (((c.comp hj).mul c).add ((s.comp hj).mul s))
  have ss : Tendsto (fun n => sin (z (j n) - z n)) atTop (𝓝 0) := by
    simp only [sin_sub]
    have h := ((s.comp hj).mul c).sub ((c.comp hj).mul s)
    rw [mul_comm (a i).2, sub_self] at h
    exact h
  have eq (n : ℕ) : flow ω (t n) x i = x i + (z (j n) - z n) := by
    simp only [flow,t,z]
    ring
  simp only [showPhase, eq, cos_add, sin_add]
  have cp := (cc.const_mul (cos (x i))).sub (ss.const_mul (sin (x i)))
  have sp := (cc.const_mul (sin (x i))).add (ss.const_mul (cos (x i)))
  simpa using cp.prodMk_nhds sp

/-- On the same orbit, every product-continuous scalar readout incurs
uniform error at least 1/2. The constant 1/2 attains this bound. -/
theorem precision {ω x : State} (h : Band ω x) (F : Screen → ℝ)
    (hc : ContinuousAt F (showPhase x)) {ε : ℝ}
    (ha : ∀ t : ℝ, 0 ≤ t → |F (showPhase (flow ω t x)) - rate (flow ω t x)| ≤ ε) :
    1/2 ≤ ε := by
  obtain ⟨t,ht,hp,hr⟩ := returns ω x
  have lim : Tendsto (fun n => exp (3-t n)) atTop (𝓝 0) := by
    simp only [sub_eq_add_neg, exp_add]
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (exp 3))
  have bound : F (showPhase x) ≤ ε+0 := by
    refine le_of_tendsto_of_tendsto' (hc.tendsto.comp hr) (tendsto_const_nhds.add lim) ?_
    intro n
    change F (showPhase (flow ω (t n) x)) ≤ ε + exp (3-t n)
    linarith [(abs_le.mp (ha (t n) (hp n))).2, envelope h (t n)]
  have hi := ha 0 le_rfl
  have h0 : flow ω 0 x = x := by ext i; simp [flow]
  rw [h0, start h] at hi
  linarith [(abs_le.mp hi).1]

end BeatClock
end

/-! No band, product rule or frequency independence is needed here. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace BeatClock

def rotate (ω : State) (p : Screen × ℝ) : Screen := fun j =>
  ((p.1 j).1*cos (ω j*p.2) - (p.1 j).2*sin (ω j*p.2),
   (p.1 j).2*cos (ω j*p.2) + (p.1 j).1*sin (ω j*p.2))

theorem visits (ω x : State) (F : Screen → ℝ)
    (hc : ContinuousAt F (showPhase x)) (hp : 0 < F (showPhase x)) :
    ∃ d : ℝ, 0 < d ∧ ∀ A : ℝ, ∃ s ≥ A, ∀ t ∈ Icc s (s+d),
      F (showPhase x)/2 ≤ F (showPhase (flow ω t x)) := by
  obtain ⟨u,hu,_,hr⟩ := returns ω x
  have rot : Continuous (rotate ω) := by unfold rotate; fun_prop
  have eq : rotate ω (showPhase x,0) = showPhase x := by ext j <;> simp [rotate]
  have cv : Tendsto (fun p : ℕ × ℝ => (showPhase (flow ω (u p.1) x), p.2))
      (atTop ×ˢ 𝓝 0) (𝓝 (showPhase x, (0:ℝ))) := by
    exact (hr.comp tendsto_fst).prodMk_nhds tendsto_snd
  have rc := (rot.tendsto _).comp cv
  rw [eq] at rc
  have ev := (hc.tendsto.comp rc).eventually (lt_mem_nhds (show F (showPhase x)/2 < F (showPhase x) by linarith))
  obtain ⟨pa,ha,pb,hb,hv⟩ := eventually_prod_iff.mp ev
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r/2,by positivity,fun A => ?_⟩
  obtain ⟨n,an,hn⟩ := (ha.and (hu.eventually (eventually_ge_atTop A))).exists
  refine ⟨u n,hn,fun t ht => ?_⟩
  have bt : pb (t-u n) := by
    apply br
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have v : F (showPhase x)/2 < F (rotate ω (showPhase (flow ω (u n) x), t-u n)) := hv an bt
  have iden : rotate ω (showPhase (flow ω (u n) x), t-u n) = showPhase (flow ω t x) := by
    have idflow : flow ω t x = flow ω (t-u n) (flow ω (u n) x) := by
      rw [flow_add, add_sub_cancel]
    rw [idflow]
    ext j <;> simp [rotate, showPhase, flow, cos_add, sin_add]
  rw [iden] at v
  exact v.le

theorem sensor_unbounded (ω x : State) (F : Screen → ℝ)
    (hc : Continuous F) (hp : 0 < F (showPhase x)) (hf : ∀ y, 0 ≤ F y) (M : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ M < ∫ t in (0:ℝ)..T, F (showPhase (flow ω t x)) := by
  obtain ⟨d,hd,vis⟩ := visits ω x F hc.continuousAt hp
  let f := fun t : ℝ => F (showPhase (flow ω t x))
  let c := F (showPhase x)/2
  have cf : Continuous f := by
    refine hc.comp (f := fun t => showPhase (flow ω t x)) ?_
    unfold showPhase flow
    fun_prop
  have hi := cf.intervalIntegrable (μ := volume)
  have enough (n : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ n*(d*c) ≤ ∫ t in (0:ℝ)..T, f t := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨T,hT,hA⟩ := ih
      obtain ⟨s,hs,vs⟩ := vis T
      have more := intervalIntegral.integral_nonneg (f := f) (μ := volume) hs (fun t _ => hf _)
      have inc := intervalIntegral.integral_mono_on (show s ≤ s+d by linarith)
        (intervalIntegrable_const (μ := volume) (c := c)) (hi s (s+d)) vs
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at inc
      refine ⟨s+d,by linarith,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s+d)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T s)]
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(d*c))
  obtain ⟨T,hT,h⟩ := enough n
  exact ⟨T,hT,lt_of_lt_of_le ((div_lt_iff₀ (show 0 < d*c by unfold c; positivity)).mp hn) h⟩
end BeatClock
end

namespace RelationOnly
open Real

theorem reference_matters :
    BeatClock.response 0 π = 0 ∧ BeatClock.response (π/2) (π+π/2) = 1/4 := by
  norm_num [BeatClock.response, BeatClock.gate, cos_add]

end RelationOnly

#print axioms BeatClock.flow_add
#print axioms BeatClock.inverse
#print axioms BeatClock.gate_range
#print axioms BeatClock.response_range
#print axioms BeatClock.idle
#print axioms BeatClock.full
#print axioms BeatClock.suppressed
#print axioms BeatClock.gap_flow
#print axioms BeatClock.cos_band
#print axioms BeatClock.moving_band
#print axioms BeatClock.inactive
#print axioms BeatClock.read_nonneg
#print axioms BeatClock.rate_le
#print axioms BeatClock.rate_eq
#print axioms BeatClock.start
#print axioms BeatClock.block
#print axioms BeatClock.envelope
#print axioms BeatClock.continuous_read
#print axioms BeatClock.finite_agreement
#print axioms BeatClock.budget
#print axioms BeatClock.comparison
#print axioms BeatClock.linear_floor
#print axioms BeatClock.unbounded
#print axioms BeatClock.strong_pair
#print axioms BeatClock.count_bound
#print axioms BeatClock.increment
#print axioms BeatClock.early
#print axioms BeatClock.late
#print axioms BeatClock.subunit
#print axioms BeatClock.returns
#print axioms BeatClock.precision
#print axioms BeatClock.visits
#print axioms BeatClock.sensor_unbounded
#print axioms RelationOnly.reference_matters
