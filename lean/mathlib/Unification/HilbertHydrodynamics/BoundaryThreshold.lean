import Unification.HilbertHydrodynamics.BoundaryPrecision

/-!
# A jump in a thresholded reading with a continuous underlying record

A path of preparations keeps the total and the initial observed energy
fixed. The entire raw record varies uniformly little near the endpoint.
The reported value one tick later has a jump there.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

theorem gate_continuous {T : Type*} [TopologicalSpace T] {a b : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => lower (a t) (b t)) ∧ Continuous (fun t => upper (a t) (b t)) := by
  have hs : Continuous (fun t => size (a t) (b t) + b t) :=
    ((continuous_const.add (ha.pow 2)).add (hb.pow 2)).sqrt.add hb
  have hn (t : T) : size (a t) (b t) + b t ≠ 0 := (denom_pos _ _).ne'
  exact ⟨ha.div hs hn, hb.add ((ha.pow 2).div hs hn)⟩

theorem continuous_modes (n j : ℕ) :
    Continuous (fun x => aAt x n j) ∧ Continuous (fun x => bAt x n j) := by
  induction n generalizing j with
  | zero =>
    have h : Continuous (fun x : Ladder => x j) := continuous_apply j
    exact ⟨h.fst, h.snd⟩
  | succ n ih =>
    have l (i : ℕ) : Continuous (fun x => loAt x n i) ∧ Continuous (fun x => hiAt x n i) :=
      gate_continuous (ih i).1 (ih i).2
    constructor
    · cases j with
      | zero =>
        simp only [base_step]
        exact (l 0).1
      | succ j =>
        simp only [fun x => (boundary_step x n j).2]
        exact (gate_continuous (l j).2 (l (j+1)).1).2
    · simp only [fun x => (boundary_step x n j).1]
      exact (gate_continuous (l j).2 (l (j+1)).1).1

theorem continuous_reading (n : ℕ) : Continuous (fun x => readEnergy x n) :=
  (continuous_modes n 0).1.pow 2

def bend (s : ℝ) : Ladder := fun j =>
  if j = 0 then (1,s) else if j = 1 then (Real.sqrt (1-s^2),0) else (0,0)

theorem bend_continuous : Continuous bend := by
  apply continuous_pi
  intro j
  by_cases h : j = 0
  · simp only [bend, ite_eq_left h]
    fun_prop
  by_cases k : j = 1
  · simp only [bend, ite_eq_right h, ite_eq_left k]
    fun_prop
  simp only [bend, ite_eq_right h, ite_eq_right k]
  exact continuous_const

theorem bend_ready {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    Energy (bend s) 2 ∧ Aligned (bend s) ∧ readEnergy (bend s) 0 = 1 := by
  have sq : Real.sqrt (1-s^2) ^ 2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have ce : cell (bend s) = fun j =>
        (if j = 0 then 1+s^2 else 0) + (if j = 1 then 1-s^2 else 0) := by
      funext j
      by_cases hz : j = 0
      · subst j; simp [cell, bend]
      by_cases ho : j = 1
      · subst j; simp [cell, bend, sq]
      simp [cell, bend, hz, ho]
    rw [Energy, ce, show (2:ℝ) = (1+s^2)+(1-s^2) by ring]
    exact (hasSum_ite_eq 0 (1+s^2)).add (hasSum_ite_eq 1 (1-s^2))
  · intro j
    unfold bend
    split_ifs <;> simp [hs, Real.sqrt_nonneg]
  · change (bend s 0).1 ^ 2 = 1
    simp [bend]

theorem raw_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n, |readEnergy (bend s) n - readEnergy (bend 0) n| < ε := by
  obtain ⟨he,ha,_⟩ := bend_ready (s := 0) le_rfl zero_le_one
  obtain ⟨hm,ht⟩ := read_falls he ha
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  have lim (n : ℕ) : Tendsto (fun s => readEnergy (bend s) n) (𝓝[>] 0)
      (𝓝 (readEnergy (bend 0) n)) :=
    (((continuous_reading n).comp bend_continuous).tendsto 0).mono_left nhdsWithin_le_nhds
  have early : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n ∈ Set.Iic k,
      |readEnergy (bend s) n - readEnergy (bend 0) n| < ε := by
    refine (eventually_all_finite (Set.finite_Iic k)).2 ?_
    intro n _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (lim n) ε hε)
  filter_upwards [early, (lim k).eventually_lt_const hk, self_mem_nhdsWithin,
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)))] with s hs hsk hpos hsmall n
  by_cases hn : n ≤ k
  · exact hs n hn
  have hp : 0 < s := hpos
  have hu : s < 1 := hsmall
  obtain ⟨es,al,_⟩ := bend_ready hp.le hu.le
  have b := (read_falls es al).1 (lt_of_not_ge hn).le
  have c := hm (lt_of_not_ge hn).le
  have p : 0 ≤ readEnergy (bend s) n := sq_nonneg _
  have q : 0 ≤ readEnergy (bend 0) n := sq_nonneg _
  rw [abs_lt]
  constructor <;> linarith only [b,c,p,q,hk,hsk]

theorem first_raw (s : ℝ) :
    readEnergy (bend s) 1 = 1 / (Real.sqrt (2+s^2) + s)^2 := by
  change lower (bend s 0).1 (bend s 0).2 ^ 2 = _
  change (1 / (Real.sqrt (1+(1:ℝ)^2+s^2)+s))^2 = _
  rw [div_pow, one_pow, one_add_one_eq_two]

theorem threshold_jump :
    detected (1/2) (bend 0) 1 = 1/2 ∧
    ∀ s : ℝ, 0 < s → detected (1/2) (bend s) 1 = 0 := by
  constructor
  · norm_num [detected, first_raw, Real.sq_sqrt]
  · intro s hs
    have h : 2 < (Real.sqrt (2+s^2) + s)^2 := by
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 2+s^2),
        mul_pos (Real.sqrt_pos_of_pos (by positivity : 0 < 2+s^2)) hs, sq_nonneg s]
    unfold detected
    rw [first_raw]
    apply ite_eq_left
    exact (div_lt_div_iff₀ (by linarith : 0 < (Real.sqrt (2+s^2)+s)^2)
      (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.gate_continuous
#print axioms HilbertSpine.Harmonic.continuous_modes
#print axioms HilbertSpine.Harmonic.continuous_reading
#print axioms HilbertSpine.Harmonic.bend_continuous
#print axioms HilbertSpine.Harmonic.bend_ready
#print axioms HilbertSpine.Harmonic.raw_uniform
#print axioms HilbertSpine.Harmonic.first_raw
#print axioms HilbertSpine.Harmonic.threshold_jump
