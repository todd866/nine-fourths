import DimensionalUnification.Hangs.OwnTemperature
import DimensionalUnification.Hangs.WholeCells

/-!
# The least that is wasted, and why gravity needs the whole's own temperature

The chain ends in: Einstein's equation holds exactly when nothing is wasted. This file asks the whole how little it can waste.

Let the whole be in a thermal state at inverse temperature `β₀`, and let a crossing leave it in any other state. The heat that crossed is
`β₀` times the energy gained, in units of the temperature. What is not gained as entropy is wasted.

* `entropy_le`: no state holds more than `β E + log ζ(β)`, for any `β > 1`. This is the usual bound, for any state of the infinite whole.
* `least_waste`: for large crossings the share that is wasted is at least `1 - 1/β₀`, in the limit, whatever the state after.
  `least_waste_reached`: and that share is reached. So it is a law of the whole, set by its temperature alone.
* `as_little_as_we_like`: near the whole's own temperature `β₀ = 1` the share goes to nothing, for crossings as large as we like.
* `no_matter_away`: **gravity needs the whole's own temperature.** Let a horizon be a view of the whole at some fixed `β₀ > 1`, and let
  area count what is registered, nearly. If Einstein's equation holds, no heat crosses that horizon, whatever its size: no matter is there.

`OwnTemperature` took it that a horizon takes in any amount at one temperature, and found the whole's own. Here the same temperature
comes from Einstein's equation and the presence of matter.

**What is taken.** That what a crossing registers is no more than the entropy that the whole gains, and that crossings come in every size
at one horizon, as in `WholeCells`. **Not shown.** That a horizon near its own temperature does waste the least it can. That is
the premise `MostHeld` makes exact: area is the most that the whole can hold.
-/

namespace DimensionalUnification.LeastWaste

open Filter Topology DimensionalUnification.MostHeld DimensionalUnification.OwnTemperature

noncomputable section

/-- A state of the whole, as weights on its levels, with finite energy. -/
structure Held where
  p : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ p n
  zero : p 0 = 0
  sum_one : HasSum p 1
  finite : Summable fun n : ℕ => p n * Real.log n

namespace Held

/-- Its energy. -/
def energy (σ : Held) : ℝ := ∑' n : ℕ, σ.p n * Real.log n

/-- Its entropy. -/
def entropy (σ : Held) : ℝ := ∑' n : ℕ, -(σ.p n * Real.log (σ.p n))

theorem energy_nonneg (σ : Held) : 0 ≤ σ.energy :=
  tsum_nonneg fun n => mul_nonneg (σ.nonneg n) (Real.log_natCast_nonneg n)

theorem le_one (σ : Held) (n : ℕ) : σ.p n ≤ 1 := le_hasSum σ.sum_one n fun m _ => σ.nonneg m

end Held

variable {β β₀ : ℝ}

/-- **No state holds more than this**, at any `β > 1`. -/
theorem entropy_le (h : 1 < β) (σ : Held) : σ.entropy ≤ β * σ.energy + Real.log (partition β) := by
  have hZ : 0 < partition β := one_pos.trans_le (one_le_partition h)
  set g : ℕ → ℝ := fun n => β * (σ.p n * Real.log n) + Real.log (partition β) * σ.p n + (weight β n / partition β - σ.p n)
  have hg : HasSum g (β * σ.energy + Real.log (partition β) * 1 + (partition β / partition β - 1)) :=
    ((σ.finite.hasSum.mul_left β).add (σ.sum_one.mul_left _)).add (((hot_iff.2 h).hasSum.div_const _).sub σ.sum_one)
  have le : ∀ n, -(σ.p n * Real.log (σ.p n)) ≤ g n := fun n => by
    rcases (σ.nonneg n).eq_or_lt with h0 | h0
    · simp only [g, ← h0]
      simpa using div_nonneg (weight_nonneg β n) hZ.le
    · have hn : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e, σ.zero] at h0; exact lt_irrefl _ h0
      have hw : 0 < weight β n := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (div_pos hw hZ) h0)) h0.le
      rw [Real.log_div (div_pos hw hZ).ne' h0.ne', Real.log_div hw.ne' hZ.ne', weight_eq β hn, Real.log_exp, ← weight_eq β hn,
        show σ.p n * (weight β n / partition β / σ.p n - 1) = weight β n / partition β - σ.p n by field_simp] at h1
      simp only [g]
      linarith
  have hs : Summable fun n => -(σ.p n * Real.log (σ.p n)) :=
    .of_nonneg_of_le (fun n => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (σ.nonneg n)
      (Real.log_nonpos (σ.nonneg n) (σ.le_one n)))) le hg.summable
  have := hasSum_le le hs.hasSum hg
  rwa [div_self hZ.ne', sub_self, add_zero, mul_one] at this

/-- The thermal state as a state. -/
def thermal (h : 1 < β) : Held where
  p n := weight β n / partition β
  nonneg n := div_nonneg (weight_nonneg β n) (zero_le_one.trans (one_le_partition h))
  zero := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
  sum_one := by
    have := (hot_iff.2 h).hasSum.div_const (partition β)
    rwa [← partition, div_self (one_pos.trans_le (one_le_partition h)).ne'] at this
  finite := ((summable_energy h).div_const (partition β)).congr fun n => by ring

theorem thermal_energy (h : 1 < β) : (thermal h).energy = energy β := by
  rw [Held.energy, energy, ← tsum_div_const]
  exact tsum_congr fun n => by simp only [thermal]; ring

theorem thermal_entropy (h : 1 < β) : (thermal h).entropy = entropy β := by
  rw [Held.entropy, entropy, ← tsum_neg]
  rfl

/-! ## The least waste -/

/-- The heat of a crossing, in units of the temperature: what the whole's energy grows by from the thermal state at `β₀`, times `β₀`. -/
def heat (β₀ : ℝ) (σ : Held) : ℝ := β₀ * (σ.energy - energy β₀)

/-- What is not gained as entropy. -/
def waste (β₀ : ℝ) (σ : Held) : ℝ := heat β₀ σ - (σ.entropy - entropy β₀)

/-- For each `β > 1` at least the share `1 - β/β₀` is wasted, up to a constant. -/
theorem waste_ge (h₀ : 0 < β₀) (h : 1 < β) (σ : Held) :
    (1 - β / β₀) * heat β₀ σ - (β * energy β₀ + Real.log (partition β) - entropy β₀) ≤ waste β₀ σ := by
  have h1 := entropy_le h σ
  have e : β / β₀ * heat β₀ σ = β * (σ.energy - energy β₀) := by
    rw [heat]
    field_simp
  rw [waste, sub_mul, one_mul, e]
  linarith

/-- **THEOREM** (the least waste). For large crossings the share wasted is at least `1 - 1/β₀`, whatever the states after. -/
theorem least_waste (h₀ : 1 < β₀) {ι : Type*} {l : Filter ι} (σ : ι → Held) (hQ : Tendsto (fun i => heat β₀ (σ i)) l atTop)
    {a : ℝ} (ha : a < 1 - 1 / β₀) : ∀ᶠ i in l, a < waste β₀ (σ i) / heat β₀ (σ i) := by
  have hp : 0 < β₀ := one_pos.trans h₀
  -- a `β` between `1` and `(1 - a) β₀`
  have h1 : 1 < (1 - a) * β₀ := by
    have : 1 / β₀ < 1 - a := by linarith
    rwa [div_lt_iff₀ hp] at this
  obtain ⟨β, hβ, hβ'⟩ := exists_between h1
  have hs : 0 < 1 - β / β₀ - a := by
    have : β / β₀ < 1 - a := by rwa [div_lt_iff₀ hp]
    linarith
  set c := β * energy β₀ + Real.log (partition β) - entropy β₀
  filter_upwards [hQ.eventually_gt_atTop 0, hQ.eventually_gt_atTop (c / (1 - β / β₀ - a))] with i h0 hi
  rw [lt_div_iff₀ h0]
  rw [div_lt_iff₀ hs] at hi
  have := waste_ge hp hβ (σ i)
  linarith

/-- **THEOREM** (it is reached). Thermal states nearer to the whole's own temperature take in any amount and waste just that share. -/
theorem least_waste_reached (h₀ : 1 < β₀) :
    Tendsto (fun β => β₀ * (energy β - energy β₀)) (𝓝[>] 1) atTop ∧
    Tendsto (fun β => (β₀ * (energy β - energy β₀) - (entropy β - entropy β₀)) / (β₀ * (energy β - energy β₀))) (𝓝[>] 1)
      (𝓝 (1 - 1 / β₀)) := by
  have hp : 0 < β₀ := one_pos.trans h₀
  have hQ : Tendsto (fun β => β₀ * (energy β - energy β₀)) (𝓝[>] 1) atTop :=
    (tendsto_atTop_add_const_right _ (-energy β₀) energy_unbounded).const_mul_atTop hp
  refine ⟨hQ, ?_⟩
  have inv := tendsto_inv_atTop_zero.comp energy_unbounded
  have num := holds_its_energy.sub (inv.const_mul (entropy β₀))
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub (inv.const_mul (energy β₀)) |>.const_mul β₀
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub (num.div den (by simpa using hp.ne'))
  simp only [mul_zero, sub_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [energy_unbounded.eventually_gt_atTop 0, hQ.eventually_gt_atTop 0] with β hU h
  have hd : energy β - energy β₀ ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
  have hd' : 1 - energy β₀ * (energy β)⁻¹ ≠ 0 := fun e => hd (by field_simp at e; linarith)
  simp only [Pi.div_apply, Function.comp]
  field_simp

/-- **THEOREM** (near its own temperature the whole wastes as little as we like), in crossings as large as we like. -/
theorem as_little_as_we_like {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ β₀, 1 < β₀ ∧ ∃ σ : Held, B ≤ heat β₀ σ ∧ 0 < heat β₀ σ ∧ waste β₀ σ / heat β₀ σ < ε := by
  have h₀ : 1 < 1 + ε := by linarith
  have hs : 1 - 1 / (1 + ε) < ε := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hQ, hW⟩ := least_waste_reached h₀
  obtain ⟨β, h1, h2, h3, h4⟩ := ((hQ.eventually_ge_atTop B).and ((hQ.eventually_gt_atTop 0).and
    ((hW.eventually (gt_mem_nhds hs)).and self_mem_nhdsWithin))).exists
  refine ⟨1 + ε, h₀, thermal h4, ?_, ?_, ?_⟩ <;>
    simp only [waste, heat, thermal_energy, thermal_entropy] <;> assumption

/-! ## Gravity needs the whole's own temperature -/

open DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.WholeCells

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d}

/-- **NAMED ASSUMPTION.** The horizon at `x` is a view of the whole at the inverse temperature `β₀ x`. What crosses leaves the whole in some
state. The heat is what its energy grew by, and no more is registered than its entropy grew by. -/
def ViewsAt (R : NearlyRegisters F) (β₀ : M → ℝ) : Prop :=
  ∀ x k (hk : IsNull k), ∃ σ : Held, (F.horizon x).deltaQ k = (F.horizon x).TU * heat (β₀ x) σ ∧
    (R.crossing x k hk).registered ≤ σ.entropy - entropy (β₀ x)

/-- **THEOREM** (gravity needs the whole's own temperature). Where a horizon is a view of the whole at a fixed `β₀ > 1`,
Einstein's equation leaves no heat to cross it. -/
theorem no_matter_away (hd : 3 ≤ d) (R : NearlyRegisters F) {β : M → ℝ} (V : ViewsAt R β)
    (E : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG F.ħ F.η) • F.T x) {x : M} (h₀ : 1 < β x) (k : Fin d → ℝ)
    (hk : IsNull k) : (F.horizon x).deltaQ k = 0 := by
  obtain ⟨β₀, hβ⟩ : ∃ b, b = β x := ⟨_, rfl⟩
  rw [← hβ] at h₀
  have hp : 0 < β₀ := one_pos.trans h₀
  have hT : 0 < (F.horizon x).TU := (horizonBath (F.horizon x)).hkT
  have hW := (R.einstein_iff_waste_vanishes hd).2 E x k hk
  choose σ hσ hr using fun n => V x _ (isNull_smul hk (size_ne n))
  simp only [← hβ] at hσ hr
  have q : ∀ n, heat β₀ (σ n) = size n ^ 2 * ((F.horizon x).deltaQ k / (F.horizon x).TU) := fun n => by
    have := hσ n
    rw [deltaQ_smul x hk (size_ne n)] at this
    field_simp
    linarith
  rcases lt_trichotomy ((F.horizon x).deltaQ k) 0 with hn | h0 | hpos
  · -- the energy of the whole is never negative
    have h1 : Tendsto (fun n => heat β₀ (σ n)) atTop atBot := by
      simp only [q]
      exact size_sq_tendsto.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hn hT)
    obtain ⟨n, hn⟩ := (h1.eventually_lt_atBot (-(β₀ * energy β₀))).exists
    have := mul_nonneg hp.le (σ n).energy_nonneg
    rw [heat] at hn
    linarith
  · exact h0
  · exfalso
    have h1 : Tendsto (fun n => heat β₀ (σ n)) atTop atTop := by
      simp only [q]
      exact size_sq_tendsto.atTop_mul_const (div_pos hpos hT)
    have ha : (1 - 1 / β₀) / 2 < 1 - 1 / β₀ := by
      have : 1 / β₀ < 1 := (div_lt_one hp).2 h₀
      linarith
    have ha0 : 0 < (1 - 1 / β₀) / 2 := by
      have : 1 / β₀ < 1 := (div_lt_one hp).2 h₀
      linarith
    have hev := least_waste h₀ σ h1 ha
    have hlim := hW.eventually (gt_mem_nhds (mul_pos ha0 hpos))
    obtain ⟨n, h2, h3, h4⟩ := (hev.and (hlim.and (h1.eventually_gt_atTop 0))).exists
    have hs : 0 < size n ^ 2 := by have := size_ne n; positivity
    rw [lt_div_iff₀ h4, q n] at h2
    rw [div_lt_iff₀ hs, Crossing.waste, ← R.heat_eq, hσ n] at h3
    change (F.horizon x).TU * heat β₀ (σ n) - (F.horizon x).TU * _ < _ at h3
    have h5 := mul_le_mul_of_nonneg_left (hr n) hT.le
    have h6 := mul_lt_mul_of_pos_left h2 hT
    have h7 : (F.horizon x).TU * ((1 - 1 / β₀) / 2 * (size n ^ 2 * ((F.horizon x).deltaQ k / (F.horizon x).TU))) =
        (1 - 1 / β₀) / 2 * (F.horizon x).deltaQ k * size n ^ 2 := by field_simp
    rw [h7, waste, mul_sub] at h6
    linarith

end

end DimensionalUnification.LeastWaste

#print axioms DimensionalUnification.LeastWaste.entropy_le
#print axioms DimensionalUnification.LeastWaste.least_waste
#print axioms DimensionalUnification.LeastWaste.least_waste_reached
#print axioms DimensionalUnification.LeastWaste.as_little_as_we_like
#print axioms DimensionalUnification.LeastWaste.no_matter_away
