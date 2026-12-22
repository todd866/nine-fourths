import DimensionalUnification.Hangs.Cut

/-!
# The most that the prime whole can hold is its energy

Area limits what a view can hold (`Cut`). Here the limit is worked out for the whole of all the prime modes, and not assumed. A state
of the whole is a whole number, the product of the primes that are excited, and its energy is `log n` (premise 4; the "primon gas" of
Julia 1990 and Spector 1990).

* `mem_states`: the states with energy at most `E` are the whole numbers up to `e^E`.
* `entropy_le_most`, `most_reached`: so the most entropy that the whole can hold with energy at most `E` is `most E = log ⌊e^E⌋`,
  and it is reached.
* `most_log`, `most_log_mul`, `most_mono`: at the whole's own energies it is the energy, exactly. It adds over independent doings and
  never falls when the energy grows. `WholeReadings` assumed both of these of area.
* `tendsto_most`: at any energy `E ≥ 0`, many independent doings hold `E` each.
* `finite_part_holds_none`: **the infinite whole is needed.** Take only finitely many of the primes. The share of the energy that they
  can hold as entropy goes to zero. So no finite part of the whole gives a limit that keeps up with energy.
* `Spacetime.einstein_iff_most`: let the energy that crosses never be negative. Then `η × area` is, at every horizon, the most that the
  prime whole can hold at the energy that crosses, in units of the temperature, **exactly when** Einstein's equation holds.

**What is still taken.** That a horizon's area is this limit, for this whole. That is the premise "spacetime is read from the whole"
made exact, and it is as strong as the equation. Energy is counted in units of the horizon's temperature. In those units the number
of states of the whole grows as `e^E`, which is why the balance has no factor in it. Why the whole's unit and the horizon's
temperature are the same is in `OwnTemperature`. The states here are the whole's levels of excitation. `Levels` finds
them among the waves over its phases, which `WholeCut` cuts.
-/

namespace DimensionalUnification.MostHeld

open Filter Topology DimensionalUnification.S0

noncomputable section

/-! ## The states up to an energy -/

/-- The states of the whole with energy at most `E`. -/
def states (E : ℝ) : Finset ℕ := Finset.Icc 1 ⌊Real.exp E⌋₊

theorem mem_states {E : ℝ} {n : ℕ} : n ∈ states E ↔ 0 < n ∧ Real.log n ≤ E := by
  rw [states, Finset.mem_Icc, Nat.succ_le_iff]
  refine and_congr_right fun hn => ?_
  rw [Nat.le_floor_iff (Real.exp_pos E).le, Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)]

/-- The most entropy that the whole can hold with energy at most `E`. -/
def most (E : ℝ) : ℝ := Real.log (states E).card

theorem card_states (E : ℝ) : (states E).card = ⌊Real.exp E⌋₊ := by simp [states]

/-- Nothing with energy at most `E` holds more. -/
theorem entropy_le_most {E : ℝ} (P : ProbDist (states E)) : shannonEntropy P ≤ most E := by
  have hne : Nonempty (states E) := by
    by_contra h
    have := not_nonempty_iff.mp h
    simpa using P.sum_eq_one
  have hN : (0 : ℝ) < (states E).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp hne))
  have h : ∀ x, -(P.prob x * Real.log (P.prob x)) ≤ P.prob x * most E + (((states E).card : ℝ)⁻¹ - P.prob x) := fun x => by
    rcases (P.nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hN h0))) h0.le
      rw [Real.log_inv, Real.log_mul hN.ne' h0.ne'] at h1
      have h2 : P.prob x * (((states E).card * P.prob x)⁻¹ - 1) = ((states E).card : ℝ)⁻¹ - P.prob x := by
        field_simp
      rw [h2] at h1
      rw [most]
      linarith
  rw [shannonEntropy, ← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_eq_one]
  simp [hN.ne']

/-- And that much is held, when every state is as likely as every other. -/
theorem most_reached {E : ℝ} (hE : 0 ≤ E) : ∃ P : ProbDist (states E), shannonEntropy P = most E := by
  have hN : ((states E).card : ℝ) ≠ 0 := by
    rw [card_states]
    exact Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr (Real.one_le_exp hE)).ne'
  refine ⟨⟨fun _ => ((states E).card : ℝ)⁻¹, fun _ => by positivity, by simp [hN]⟩, ?_⟩
  simp [shannonEntropy, most, hN]

/-- **The most that the whole can hold is its energy.** -/
theorem most_log {n : ℕ} (hn : 0 < n) : most (Real.log n) = Real.log n := by
  rw [most, card_states, Real.exp_log (Nat.cast_pos.mpr hn), Nat.floor_natCast]

/-- It adds over independent doings. -/
theorem most_log_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    most (Real.log (m * n : ℕ)) = most (Real.log m) + most (Real.log n) := by
  rw [most_log (Nat.mul_pos hm hn), most_log hm, most_log hn, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')]

theorem one_le_floor {E : ℝ} (hE : 0 ≤ E) : 1 ≤ ⌊Real.exp E⌋₊ :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hE)

/-- It never falls when the energy grows. -/
theorem most_mono {E F : ℝ} (hE : 0 ≤ E) (h : E ≤ F) : most E ≤ most F := by
  rw [most, most, card_states, card_states]
  exact Real.log_le_log (Nat.cast_pos.mpr (one_le_floor hE)) (Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr h)))

theorem most_le {E : ℝ} (hE : 0 ≤ E) : most E ≤ E := by
  rw [most, card_states, Real.log_le_iff_le_exp (Nat.cast_pos.mpr (one_le_floor hE))]
  exact Nat.floor_le (Real.exp_pos E).le

/-- Between the whole's own energies it falls short by less than `log 2`. -/
theorem le_most {E : ℝ} (hE : 0 ≤ E) : E - Real.log 2 ≤ most E := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp E⌋₊ := by exact_mod_cast one_le_floor hE
  have h2 := Nat.lt_floor_add_one (Real.exp E)
  rw [most, card_states, sub_le_iff_le_add, ← Real.log_mul (by linarith) two_ne_zero, Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- **Many independent doings of energy `E` hold `E` each.** -/
theorem tendsto_most {E : ℝ} (hE : 0 ≤ E) : Tendsto (fun N : ℕ => most (N * E) / N) atTop (𝓝 E) := by
  have low : Tendsto (fun N : ℕ => E - Real.log 2 / N) atTop (𝓝 E) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne', mul_comm E]
    exact le_most (mul_nonneg hN'.le hE)
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hN', mul_comm E]
    exact most_le (mul_nonneg hN'.le hE)

/-! ## A finite part of the whole -/

/-- The states with energy at most `E` in which only primes of `S` are excited. -/
def statesOf (S : Finset ℕ) (E : ℝ) : Finset ℕ := (states E).filter fun n => n.primeFactors ⊆ S

/-- There are few of them: each prime is excited at most `E / log 2` times. -/
theorem card_statesOf_le (S : Finset ℕ) (E : ℝ) : (statesOf S E).card ≤ (⌊E / Real.log 2⌋₊ + 1) ^ S.card := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmaps : ∀ n ∈ statesOf S E, (fun p : S => n.factorization p) ∈
      Fintype.piFinset fun _ : S => Finset.range (⌊E / Real.log 2⌋₊ + 1) := fun n hn => by
    rw [Fintype.mem_piFinset]
    intro p
    obtain ⟨hn1, -⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpos, hE⟩ := mem_states.mp hn1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hp : (p : ℕ).Prime
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ h2]
      have h1 : 2 ^ n.factorization p ≤ n :=
        (Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hpos.ne')
      refine le_trans ?_ hE
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hinj : Set.InjOn (fun n : ℕ => fun p : S => n.factorization p) (statesOf S E) := fun m hm n hn h => by
    obtain ⟨hm1, hmS⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn1, hnS⟩ := Finset.mem_filter.mp hn
    refine Nat.eq_of_factorization_eq (mem_states.mp hm1).1.ne' (mem_states.mp hn1).1.ne' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.mp fun hx => hp (hmS hx), Finsupp.notMem_support_iff.mp fun hx => hp (hnS hx)]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-- **No finite part of the whole will do.** The share of its energy that it can hold as entropy goes to zero. -/
theorem finite_part_holds_none (S : Finset ℕ) :
    Tendsto (fun E : ℝ => Real.log (statesOf S E).card / E) atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have up : Tendsto (fun E : ℝ => S.card * (Real.log (E / Real.log 2 + 1) / E)) atTop (𝓝 0) := by
    have hx : Tendsto (fun E : ℝ => E / Real.log 2 + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const h2)
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) (-Real.log 2) 1 h2.ne').comp hx).const_mul (S.card : ℝ)
    rw [mul_zero] at h
    refine h.congr fun E => ?_
    have e : Real.log 2 * (E / Real.log 2 + 1) + -Real.log 2 = E := by field_simp; ring
    simp only [Function.comp, pow_one, e]
  refine squeeze_zero' ?_ ?_ up <;> filter_upwards [eventually_gt_atTop 0] with E hE
  · exact div_nonneg (Real.log_natCast_nonneg _) hE.le
  · have hq : 0 ≤ E / Real.log 2 := (div_pos hE h2).le
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hE.le
    rcases Nat.eq_zero_or_pos (statesOf S E).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    · rw [← Real.log_pow]
      refine Real.log_le_log (Nat.cast_pos.mpr h0) ((Nat.cast_le.mpr (card_statesOf_le S E)).trans ?_)
      push_cast
      gcongr
      exact Nat.floor_le hq

end

end DimensionalUnification.MostHeld

namespace DimensionalUnification.Geometry.Spacetime

open Filter Topology DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.MostHeld

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **Area is the most that the prime whole can hold at the energy that crosses, exactly when Einstein's equation holds.** The energy
is counted in units of the horizon's temperature, and it is never negative. The limit is over many independent crossings alike. -/
theorem einstein_iff_most (hd : 3 ≤ d) (pos : ∀ p k, IsNull k → 0 ≤ S.heatAcross K p k) :
    (∀ p k, IsNull k → Tendsto (fun N : ℕ => most (N * (S.heatAcross K p k / (S.bath K p).kT)) / N) atTop
        (𝓝 (S.areaEntropy K p k))) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_absorbed K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun hk => ?_
  have hT := (S.bath K p).hkT
  have h := tendsto_most (div_nonneg (pos p k hk) hT.le)
  rw [FirstLaw.absorbed_iff]
  constructor
  · intro h'
    rw [← tendsto_nhds_unique h h', mul_div_cancel₀ _ hT.ne']
  · intro e
    rwa [show S.areaEntropy K p k = S.heatAcross K p k / (S.bath K p).kT by rw [e, mul_div_cancel_left₀ _ hT.ne']]

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.MostHeld.entropy_le_most
#print axioms DimensionalUnification.MostHeld.most_reached
#print axioms DimensionalUnification.MostHeld.most_log
#print axioms DimensionalUnification.MostHeld.tendsto_most
#print axioms DimensionalUnification.MostHeld.finite_part_holds_none
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_most
