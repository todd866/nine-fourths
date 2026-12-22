import DimensionalUnification.Hangs.Levels
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The whole has a temperature of its own, and a horizon is at it

`MostHeld` counts the energy that crosses a horizon in units of the horizon's temperature, and finds that this is the unit in which
the whole's energy is `log n`. Why should the two units agree? Because the whole has only one temperature at which it can hold any
amount, and a horizon can take in any amount without its temperature changing.

A thermal state of the whole at inverse temperature `β` gives the level `n` the weight `e^{-β log n} = n^{-β}` (`Levels`), so its
partition function is `ζ(β)`.

* `hot_iff`: the whole has a thermal state exactly when `β > 1`. Nothing is hotter than `β = 1`.
* `energy_unbounded`: as `β` comes down to `1`, the energy it holds grows past every bound. `own_temperature`: and that is the only
  way. If the energy grows past every bound, `β` goes to `1`.
* `holds_its_energy`: the entropy it holds is then its energy, the most there is (`MostHeld`).
* `finite_part_any_heat`: **the infinite whole is needed here too.** Any finite set of primes has a thermal state at every
  temperature, so it has none of its own.
* `anySize_iff`: let heat be `c` times the whole's energy, with `c` unknown. A horizon that can take in any amount, as close as we
  like to one temperature `kT`, has `c = kT`. So the unit is not a choice.
* `Spacetime.einstein_iff_most_any_size`: Einstein's equation as in `MostHeld`, with the unit left free at every point.

`β = 1` is where the whole's phases change (Bost and Connes 1995): the first fold of the programme. So a horizon sits at the first fold.
In string theory a temperature of this kind is called Hagedorn's.

`LeastWaste` reaches the same temperature from Einstein's equation and the presence of matter. It does not take
`AnySize`, but it does take crossings of every size at one horizon, as the local field equations here do.

**What is taken.** That a horizon is a view of the whole in a thermal state, and takes in any amount at one temperature. At `β = 1`
itself there is no such state, only the approach to it. A field has the same trouble at a horizon, where its entropy is infinite.
-/

namespace DimensionalUnification.OwnTemperature

open Filter Topology DimensionalUnification.MostHeld

noncomputable section

/-- The weight of the level `n` at inverse temperature `β`. -/
def weight (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

theorem weight_eq (β : ℝ) {n : ℕ} (hn : 0 < n) : weight β n = Real.exp (-β * Real.log n) := by
  rw [weight, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_comm]

theorem weight_nonneg (β : ℝ) (n : ℕ) : 0 ≤ weight β n := Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem weight_one (β : ℝ) : weight β 1 = 1 := by simp [weight]

/-- **The whole has a thermal state exactly when `β > 1`.** -/
theorem hot_iff {β : ℝ} : Summable (weight β) ↔ 1 < β := by
  unfold weight
  rw [Real.summable_nat_rpow, neg_lt_neg_iff]

/-- The partition function. -/
def partition (β : ℝ) : ℝ := ∑' n, weight β n

/-- The mean energy. -/
def energy (β : ℝ) : ℝ := (∑' n : ℕ, weight β n * Real.log n) / partition β

/-- The entropy. -/
def entropy (β : ℝ) : ℝ := -∑' n : ℕ, weight β n / partition β * Real.log (weight β n / partition β)

variable {β : ℝ}

theorem one_le_partition (h : 1 < β) : 1 ≤ partition β :=
  (weight_one β).symm.le.trans ((hot_iff.2 h).le_tsum 1 fun n _ => weight_nonneg β n)

theorem term_nonneg (β : ℝ) (n : ℕ) : 0 ≤ weight β n * Real.log n :=
  mul_nonneg (weight_nonneg β n) (Real.log_natCast_nonneg n)

theorem summable_energy (h : 1 < β) : Summable fun n : ℕ => weight β n * Real.log n := by
  have he : 0 < (β - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (term_nonneg β) (fun n => ?_)
    ((hot_iff.2 (show 1 < β - (β - 1) / 2 by linarith)).div_const ((β - 1) / 2))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using div_nonneg (weight_nonneg _ _) he.le
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div n.cast_nonneg he) (weight_nonneg β n)).trans_eq ?_
    rw [weight, weight, ← mul_div_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
    congr 2
    ring

theorem energy_nonneg (β : ℝ) : 0 ≤ energy β :=
  div_nonneg (tsum_nonneg (term_nonneg β)) (tsum_nonneg (weight_nonneg β))

/-- The first law, exactly. -/
theorem entropy_eq (h : 1 < β) : entropy β = β * energy β + Real.log (partition β) := by
  have hZ : 0 < partition β := one_pos.trans_le (one_le_partition h)
  have e : ∀ n : ℕ, weight β n / partition β * Real.log (weight β n / partition β) =
      -(β / partition β) * (weight β n * Real.log n) + -(Real.log (partition β) / partition β) * weight β n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : weight β 0 = 0 := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
      simp [this]
    · have hw : 0 < weight β n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      rw [Real.log_div hw.ne' hZ.ne', weight_eq β hn, Real.log_exp]
      ring
  rw [entropy, tsum_congr e, ((summable_energy h).mul_left _).tsum_add ((hot_iff.2 h).mul_left _), tsum_mul_left, tsum_mul_left]
  change -(-(β / partition β) * _ + -(Real.log (partition β) / partition β) * partition β) = _
  rw [energy]
  field_simp
  ring

/-- The levels up to the energy `M` weigh little. -/
theorem low_le (h : 1 < β) {M : ℝ} (hM : 0 ≤ M) : ∑ n ∈ states M, weight β n ≤ 1 + M := by
  have h1 : ∑ n ∈ states M, weight β n ≤ ∑ n ∈ states M, ((n : ℝ))⁻¹ := Finset.sum_le_sum fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_states.1 hn).1
    rw [weight, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 := harmonic_le_one_add_log ⌊Real.exp M⌋₊
  rw [harmonic_eq_sum_Icc] at h2
  push_cast at h2
  have h3 := most_le hM
  rw [most, card_states] at h3
  exact h1.trans (h2.trans (by linarith))

/-- The energy keeps up with the partition function. -/
theorem partition_le (h : 1 < β) : (partition β - 2) / 4 ≤ energy β := by
  have hZ : 0 < partition β := one_pos.trans_le (one_le_partition h)
  rcases le_or_gt (partition β) 2 with h2 | h2
  · linarith [energy_nonneg β]
  set M := partition β / 2 - 1 with hM
  have hM0 : 0 ≤ M := by linarith
  have ind : HasSum (fun n => if n ∈ states M then weight β n else 0) (∑ n ∈ states M, weight β n) := by
    have h0 : HasSum (fun n => if n ∈ states M then weight β n else 0)
        (∑ n ∈ states M, if n ∈ states M then weight β n else 0) := hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
    rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at h0
  have key : M * partition β - M * ∑ n ∈ states M, weight β n ≤ ∑' n : ℕ, weight β n * Real.log n := by
    refine hasSum_le (fun n => ?_) (((hot_iff.2 h).hasSum.mul_left M).sub (ind.mul_left M)) (summable_energy h).hasSum
    by_cases hn : n ∈ states M
    · simpa [hn] using term_nonneg β n
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have : weight β 0 = 0 := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
        simp [this]
      · have : M < Real.log n := not_le.1 fun hle => hn (mem_states.2 ⟨hpos, hle⟩)
        simp only [hn, ite_false, mul_zero, sub_zero]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left this.le (weight_nonneg β n)
  have low := mul_le_mul_of_nonneg_left (low_le h hM0) hM0
  rw [energy, le_div_iff₀ hZ]
  nlinarith

theorem partition_unbounded : Tendsto partition (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, weight 1 n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (weight_nonneg 1)).1 fun h => lt_irrefl _ (hot_iff.1 h)
  obtain ⟨N, hN⟩ := (h1.eventually_gt_atTop B).exists
  have hc : ContinuousAt (fun β => ∑ n ∈ Finset.range N, weight β n) 1 := by
    refine tendsto_finsetSum _ fun n _ => ?_
    exact (Real.continuousAt_const_rpow' (a := (n : ℝ)) (b := -1) (by norm_num)).comp (f := fun β : ℝ => -β) continuousAt_neg
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hN)), self_mem_nhdsWithin] with β hβ h
  exact hβ.le.trans ((hot_iff.2 h).sum_le_tsum _ fun n _ => weight_nonneg β n)

/-- **Close to its own temperature the whole holds any amount.** -/
theorem energy_unbounded : Tendsto energy (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ (eventually_of_mem self_mem_nhdsWithin fun β h => partition_le h) ?_
  exact (tendsto_atTop_add_const_right _ (-2) partition_unbounded).atTop_div_const (by norm_num)

/-- Away from it there is a bound. -/
theorem energy_le {b : ℝ} (hb : 1 < b) (h : b ≤ β) : energy β ≤ ∑' n : ℕ, weight b n * Real.log n := by
  have h1 := hb.trans_le h
  refine (div_le_self (tsum_nonneg (term_nonneg β)) (one_le_partition h1)).trans
    ((summable_energy h1).tsum_le_tsum (fun n => ?_) (summable_energy hb))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
      (Real.log_natCast_nonneg n)

/-- **The whole's own temperature.** If it holds more than any bound, `β` goes to `1`. -/
theorem own_temperature {ι : Type*} {l : Filter ι} {β : ι → ℝ} (h : ∀ᶠ i in l, 1 < β i)
    (hU : Tendsto (fun i => energy (β i)) l atTop) : Tendsto β l (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => h.mono fun i hi => ha.trans hi, fun b hb => ?_⟩
  filter_upwards [hU.eventually_gt_atTop (∑' n : ℕ, weight b n * Real.log n)] with i hi
  exact not_le.1 fun hle => absurd (energy_le hb hle) (not_le.2 hi)

/-- **It then holds its energy as entropy**, which is the most there is. -/
theorem holds_its_energy : Tendsto (fun β => entropy β / energy β) (𝓝[>] 1) (𝓝 1) := by
  have hlog : Tendsto (fun β => 8 * (Real.log (partition β) / partition β)) (𝓝[>] 1) (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp partition_unbounded).const_mul 8
    simpa using this
  have hsmall : Tendsto (fun β => Real.log (partition β) / energy β) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [self_mem_nhdsWithin] with β h
      exact div_nonneg (Real.log_nonneg (one_le_partition h)) (energy_nonneg β)
    · filter_upwards [self_mem_nhdsWithin, partition_unbounded.eventually_ge_atTop 4] with β h h4
      have hU : partition β / 8 ≤ energy β := by linarith [partition_le h]
      rw [show 8 * (Real.log (partition β) / partition β) = Real.log (partition β) / (partition β / 8) by field_simp]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) hU
  have hid : Tendsto (fun β : ℝ => β) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have := hid.add hsmall
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin, energy_unbounded.eventually_gt_atTop 0] with β h hU
  rw [entropy_eq h, add_div, mul_div_cancel_right₀ _ hU.ne']

/-- **A finite part of the whole has no temperature of its own.** It has a thermal state at every one. -/
theorem finite_part_any_heat (S : Finset ℕ) (h : 0 < β) : Summable fun n : Nat.factoredNumbers S => weight β n := by
  let f : ℕ →* ℝ :=
    { toFun := weight β
      map_one' := weight_one β
      map_mul' := fun m n => by simp only [weight, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp => by
    change ‖weight β p‖ < 1
    rw [Real.norm_of_nonneg (weight_nonneg β p)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have key := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f := f) hf S).1
  exact Summable.of_norm key

/-! ## The unit -/

/-- **NAMED ASSUMPTION.** Heat is `c` times the whole's energy. As close as we like to the temperature `kT`, the view is a thermal state
of the whole that holds as much as we like. -/
def AnySize (c kT : ℝ) : Prop :=
  ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 kT) ∧ (∀ j, 1 < c / T j) ∧ Tendsto (fun j => energy (c / T j)) atTop atTop

/-- **The unit is the temperature.** -/
theorem anySize_iff {c kT : ℝ} (hk : 0 < kT) : AnySize c kT ↔ c = kT := by
  constructor
  · rintro ⟨T, hT, h1, hU⟩
    have h := tendsto_nhds_unique (tendsto_const_nhds.div hT hk.ne') (own_temperature (.of_forall h1) hU)
    rwa [div_eq_one_iff_eq hk.ne'] at h
  · rintro rfl
    have hs : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hp : ∀ j : ℕ, 1 < 1 + 1 / ((j : ℝ) + 1) := fun j => lt_add_of_pos_right _ (by positivity)
    have e : ∀ j : ℕ, c / (c / (1 + 1 / ((j : ℝ) + 1))) = 1 + 1 / ((j : ℝ) + 1) := fun j => div_div_cancel₀ hk.ne'
    refine ⟨fun j => c / (1 + 1 / ((j : ℝ) + 1)), ?_, fun j => by rw [e]; exact hp j, ?_⟩
    · have := (tendsto_const_nhds (x := c)).div hs one_ne_zero
      rwa [div_one] at this
    · simp only [e]
      exact energy_unbounded.comp (tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall hp⟩)

end

end DimensionalUnification.OwnTemperature

namespace DimensionalUnification.Geometry.Spacetime

open Filter Topology DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.MostHeld

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **Einstein's equation, with the unit left free.** At each point heat is `c p` times the whole's energy, with `c p` not given. The
horizons there take in any amount at their temperature. Then `η × area` is the most that the whole can hold at the energy that
crosses, exactly when Einstein's equation holds. -/
theorem einstein_iff_most_any_size (hd : 3 ≤ d) (pos : ∀ p k, IsNull k → 0 ≤ S.heatAcross K p k) (c : Vec d → ℝ)
    (any : ∀ p, OwnTemperature.AnySize (c p) (S.bath K p).kT) :
    (∀ p k, IsNull k → Tendsto (fun N : ℕ => most (N * (S.heatAcross K p k / c p)) / N) atTop (𝓝 (S.areaEntropy K p k))) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_most K hd pos]
  simp only [fun p => (OwnTemperature.anySize_iff (S.bath K p).hkT).1 (any p)]

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.OwnTemperature.hot_iff
#print axioms DimensionalUnification.OwnTemperature.own_temperature
#print axioms DimensionalUnification.OwnTemperature.holds_its_energy
#print axioms DimensionalUnification.OwnTemperature.finite_part_any_heat
#print axioms DimensionalUnification.OwnTemperature.anySize_iff
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_most_any_size
