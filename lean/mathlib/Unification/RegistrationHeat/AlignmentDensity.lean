import Unification.RegistrationHeat.AlignmentThreshold
import Unification.AlignmentRare
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# How rare the payable labels are: moments of the coherent energy

`AlignmentThreshold` bounds the count's rate by the density of the alignment set
`{t | r ≤ |Z(t)|²}`, `Z(t) = Σ a_i e^{iθ_i(t)}`. This module bounds that density.

**Words.** `power M k` is the family of words `u` of `k` modes, with amplitude `Π a_{u_j}`,
frequency `Σ ω_{u_j}` and phase `Σ φ_{u_j}`. `power_amplitude` (THEOREM): its coherent sum is
`Z(t)^k`, so its coherent energy is `|Z(t)|^{2k}` (`power_coherent`) and its incoherent total is
`(Σ a_i²)^k` (`power_incoherent`). `tendsto_timeAvg_coherent_pow` (THEOREM): the mean of
`|Z|^{2k}` over labels `[0, T]` converges, to the sum over pairs of words of equal total frequency.
COMPARISON: the Bohr mean of an almost-periodic function.

**Resonances.** `PermResonant ω`: two words have equal total frequency only when one is a
rearrangement of the other. `permResonant_of_intIndependent` (THEOREM): integer independence of the
frequencies implies it. `moment_limit_le` (THEOREM): then the limit of the mean of `|Z|^{2k}` is at
most `k! (Σ a_i²)^k`.

**Rarity.** `alignDensity_mul_pow_le` (THEOREM, Markov on `[0, T]`), `alignDensity_eventually_le`,
`alignDensity_limsup_le` (THEOREMS): when resonances are rearrangements,
`limsup_{T→∞}` density of `{r ≤ |Z|²}` `≤ k! (Σ a_i² / r)^k` for every `k` and `r > 0`.
`alignDensity_limsup_le_exp`: if `e k Σ a_i² ≤ r`, the bound is `exp (−k)`.
`CoherentSupply.rate_eventually_le` (THEOREM): with `AlignmentThreshold.rate_le_alignDensity`, the
bits per unit label are eventually at most the budget times `k! (4 κ Σ a_i² / k_B T ln 2)^k + ε`.

**The prime clocks** (`primeModes P a`: one mode per prime `p ≤ P`, amplitude `a`, frequency
`log p`, phase `0`). `primeModes_intIndependent` (THEOREM, from unique factorisation via
`TimeLineHull.primeCombination_ne_zero`). `primeModes_energies`: incoherent `π(P) a²`, ceiling
`π(P)² a²`, aligned at label `0`. `primeModes_re`: `Re Z = a S_P(t)`, `S_P` of `AlignmentRare`, so the
event `S_P ≥ c π(P)` bounded there lies inside the alignment set at `c² π(P)² a²`.
`prime_alignment_exponential` (THEOREM): the upper density of the labels where the coherent
energy reaches the fraction `c²` of the ceiling is at most `exp (−⌊c² π(P) / e⌋)`.
`prime_alignment_at_multiple` (THEOREM): at a threshold `λ π(P) a²`, a fixed multiple of the
incoherent energy, the upper density is at most `k! / λ^k` for every `k`, a bound free of `π(P)`.
COMPARISON (not proved here): for large `n` with equal amplitudes, `|Z|² / (n a²)` is
asymptotically exponentially distributed (central limit theorem in the plane), so the density at
`λ n a²` tends to `e^{−λ}`; the proved bound at `k = ⌊λ⌋` is within a factor of order `√λ` of it.

**The infinite family.** `primeModesInv_energy_peak` (THEOREM): with amplitude `1/p` on the prime
clock `p`, the incoherent total stays at most `2` for every cutoff while the coherent energy at the
alignment at label `0`, `(Σ_{p ≤ P} 1/p)²`, tends to infinity: finite energy, a peak that grows
without bound as more modes add in phase (premise 12). For the whole, total alignment of all the
prime clocks occurs at exactly one label (`Folds.primeFlow_eq_zero_iff`); every finite cut's
alignment recurs after every label (`AlignmentThreshold.CoherentSupply.payable_recurs_of_aligned`,
`Folds.finite_fold_recurs`).

**NOT SHOWN.** A lower bound on the alignment density; a coherent energy for the infinite family
itself (with amplitude `1/p` its ceiling is infinite, so `CoherentSupply` is not defined there).
-/

namespace Unification.RegistrationCore.AlignmentThreshold

open Unification.RegistrationCore Unification.TimeLineHull Filter MeasureTheory
open scoped BigOperators Nat

noncomputable section

open Classical

/-! ## Words of modes: the `k`-th power of the coherent sum is a coherent sum -/

/-- **DEFINITION**. Mode words resonate only as rearrangements: whenever two words `u, v` of length
`k` have equal total frequency, `v` is `u` with its letters permuted. -/
def PermResonant {ι : Type*} (ω : ι → ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → ι), ∑ j, ω (u j) = ∑ j, ω (v j) →
    ∃ σ : Equiv.Perm (Fin k), v = u ∘ σ

/-- **DEFINITION**. The frequencies are independent over the integers: no nontrivial integer
combination `Σ c_i ω_i` vanishes. -/
def IntIndependent {ι : Type*} [Fintype ι] (ω : ι → ℝ) : Prop :=
  ∀ c : ι → ℤ, ∑ i, (c i : ℝ) * ω i = 0 → ∀ i, c i = 0

/-- **THEOREM**. Integer independence makes every resonance a rearrangement. -/
theorem permResonant_of_intIndependent {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (h : IntIndependent ω) : PermResonant ω := by
  intro k u v huv
  have hsum : ∀ w : Fin k → ι, ∑ j, ω (w j) =
      ∑ i, ((Finset.univ.filter (fun j => w j = i)).card : ℝ) * ω i := by
    intro w
    rw [← Finset.sum_fiberwise Finset.univ w (fun j => ω (w j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hc := h (fun i => ((Finset.univ.filter (fun j => u j = i)).card : ℤ) -
    (Finset.univ.filter (fun j => v j = i)).card) (by
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hsum u, ← hsum v, huv, sub_self])
  have hcard : ∀ i, Fintype.card {j // v j = i} = Fintype.card {j // u j = i} := by
    intro i
    have := hc i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  refine ⟨Equiv.ofFiberEquiv (f := v) (g := u) (fun i => Fintype.equivOfCardEq (hcard i)), ?_⟩
  funext j
  exact (Equiv.ofFiberEquiv_map _ j).symm

namespace Modes

variable {ι : Type*} [Fintype ι] (M : Modes ι)

/-- **DEFINITION**. The modes of the `k`-th power: one mode for each word `u` of `k` modes, with
amplitude `Π a_{u_j}`, frequency `Σ ω_{u_j}` and phase `Σ φ_{u_j}`. -/
def power (k : ℕ) : Modes (Fin k → ι) where
  amp u := ∏ j, M.amp (u j)
  freq u := ∑ j, M.freq (u j)
  phase u := ∑ j, M.phase (u j)

omit [Fintype ι] in
lemma power_term (k : ℕ) (u : Fin k → ι) (t : ℝ) :
    (M.power k).term u t = ∏ j, M.term (u j) t := by
  simp only [term, power, angle]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod]
  congr 2
  push_cast
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_mul]

/-- **THEOREM**. The coherent sum of the words is the `k`-th power of the coherent sum. -/
theorem power_amplitude (k : ℕ) (t : ℝ) : (M.power k).amplitude t = M.amplitude t ^ k := by
  rw [amplitude, amplitude, ← Fin.prod_const, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => M.power_term k u t

theorem power_coherent (k : ℕ) (t : ℝ) : (M.power k).coherent t = M.coherent t ^ k := by
  rw [coherent, coherent, power_amplitude, norm_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem power_incoherent (k : ℕ) : (M.power k).incoherent = M.incoherent ^ k := by
  rw [incoherent, incoherent, ← Fin.prod_const, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  show (∏ j, M.amp (u j)) ^ 2 = _
  rw [Finset.prod_pow]

/-- **THEOREM** (every moment of the coherent energy has a long-label mean). The mean over labels
`[0, T]` of `|Σ a_i e^{iθ_i}|^{2k}` tends to the sum over pairs of words of equal total frequency
of `Π a_u Π a_v cos (Σ φ_u − Σ φ_v)`. COMPARISON: the Bohr mean of an almost-periodic function. -/
theorem tendsto_timeAvg_coherent_pow (k : ℕ) :
    Tendsto (fun T => timeAvg (fun t => M.coherent t ^ k) T) atTop
      (nhds (∑ u, ∑ v, if (M.power k).freq u = (M.power k).freq v then
        (M.power k).amp u * (M.power k).amp v *
          Real.cos ((M.power k).phase u - (M.power k).phase v) else 0)) := by
  have h := (M.power k).tendsto_timeAvg_coherent
  have e : (M.power k).coherent = fun t => M.coherent t ^ k := funext (M.power_coherent k)
  rw [e] at h
  exact h

/-- **THEOREM**. When resonances are rearrangements, the limit of the `k`-th moment is at most
`k! (Σ a_i²)^k`. -/
theorem moment_limit_le (h : PermResonant M.freq) (k : ℕ) :
    (∑ u, ∑ v, if (M.power k).freq u = (M.power k).freq v then
        (M.power k).amp u * (M.power k).amp v *
          Real.cos ((M.power k).phase u - (M.power k).phase v) else 0) ≤
      (k ! : ℝ) * M.incoherent ^ k := by
  rw [← M.power_incoherent k, incoherent, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  -- the resonant partners of `u` are its rearrangements
  set Res := Finset.univ.filter (fun v : Fin k → ι => (M.power k).freq u = (M.power k).freq v)
  have hres : ∀ v ∈ Res, ∃ σ : Equiv.Perm (Fin k), v = u ∘ σ := fun v hv =>
    h k u v (Finset.mem_filter.mp hv).2
  have hcard : Res.card ≤ k ! := by
    have hsub : Res ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin k) => u ∘ σ) := by
      intro v hv
      obtain ⟨σ, rfl⟩ := hres v hv
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    calc Res.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) => u ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k ! := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Finset.sum_filter]
  have hterm : ∀ v ∈ Res, (M.power k).amp u * (M.power k).amp v *
      Real.cos ((M.power k).phase u - (M.power k).phase v) ≤ (M.power k).amp u ^ 2 := by
    intro v hv
    obtain ⟨σ, rfl⟩ := hres v hv
    have hamp : (M.power k).amp (u ∘ σ) = (M.power k).amp u := by
      simp only [power, Function.comp]
      exact Equiv.prod_comp σ (fun j => M.amp (u j))
    rw [hamp, ← sq]
    calc (M.power k).amp u ^ 2 * Real.cos ((M.power k).phase u - (M.power k).phase (u ∘ σ))
        ≤ (M.power k).amp u ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (sq_nonneg _)
      _ = _ := mul_one _
  calc ∑ v ∈ Res, (M.power k).amp u * (M.power k).amp v *
        Real.cos ((M.power k).phase u - (M.power k).phase v)
      ≤ ∑ _v ∈ Res, (M.power k).amp u ^ 2 := Finset.sum_le_sum hterm
    _ = Res.card * (M.power k).amp u ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k ! : ℝ) * (M.power k).amp u ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-! ## Markov's inequality on the label line -/

lemma alignDensity_nonneg (r : ℝ) {T : ℝ} (hT : 0 < T) : 0 ≤ M.alignDensity r T :=
  div_nonneg measureReal_nonneg hT.le

/-- **THEOREM** (Markov). For `r ≥ 0` and `T > 0`, the density of `{r ≤ |Σ a_i e^{iθ_i}|²}` on
`[0, T]`, times `r^k`, is at most the mean of `|Σ a_i e^{iθ_i}|^{2k}` over `[0, T]`. -/
theorem alignDensity_mul_pow_le (k : ℕ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) :
    M.alignDensity r T * r ^ k ≤ timeAvg (fun t => M.coherent t ^ k) T := by
  set A : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 T ∧ r ≤ M.coherent t} with hA
  set g : ℝ → ℝ := fun t => M.coherent t ^ k with hg
  have hcont : Continuous g := M.continuous_coherent.pow k
  have hmeas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_le measurable_const M.continuous_coherent.measurable)
  have hsub : A ⊆ Set.Icc 0 T := fun x hx => hx.1
  have hfin : volume A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn g (Set.Icc 0 T) volume := hcont.integrableOn_Icc
  have h1 : volume.real A • r ^ k ≤ ∫ x in A, g x :=
    setIntegral_ge_of_const_le hmeas hfin
      (fun x hx => pow_le_pow_left₀ hr hx.2 k) (hint.mono_set hsub)
  have h2 : (∫ x in A, g x) ≤ ∫ x in Set.Icc 0 T, g x :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => pow_nonneg (M.coherent_nonneg x) k)
      (Eventually.of_forall hsub)
  have h3 : (∫ x in Set.Icc 0 T, g x) = T * timeAvg g T := by
    rw [integral_Icc_eq_integral_Ioc, timeAvg, intervalIntegral.integral_of_le hT.le, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [alignDensity, div_mul_eq_mul_div, div_le_iff₀ hT]
  calc volume.real A * r ^ k = volume.real A • r ^ k := by rw [smul_eq_mul]
    _ ≤ ∫ x in Set.Icc 0 T, g x := h1.trans h2
    _ = T * timeAvg g T := h3
    _ = timeAvg g T * T := mul_comm _ _

/-- **THEOREM** (the alignment set is rare, eventual form). When resonances are rearrangements,
for every `k`, `r > 0` and `ε > 0`, the density of `{r ≤ |Σ a_i e^{iθ_i}|²}` on `[0, T]` is
eventually at most `k! (Σ a_i² / r)^k + ε`. -/
theorem alignDensity_eventually_le (h : PermResonant M.freq) (k : ℕ) {r : ℝ} (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, M.alignDensity r T ≤ (k ! : ℝ) * (M.incoherent / r) ^ k + ε := by
  have hrk : 0 < r ^ k := pow_pos hr k
  have hlim := M.tendsto_timeAvg_coherent_pow k
  have hev := (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hε hrk))))
  filter_upwards [hev, eventually_gt_atTop 0] with T hT hT0
  have hm := M.alignDensity_mul_pow_le k hr.le hT0
  have hL := M.moment_limit_le h k
  calc M.alignDensity r T ≤ timeAvg (fun t => M.coherent t ^ k) T / r ^ k :=
        (le_div_iff₀ hrk).mpr hm
    _ ≤ ((k ! : ℝ) * M.incoherent ^ k + ε * r ^ k) / r ^ k :=
        div_le_div_of_nonneg_right (by linarith) hrk.le
    _ = (k ! : ℝ) * (M.incoherent / r) ^ k + ε := by
        rw [div_pow]; field_simp

/-- **THEOREM** (the alignment set is rare). When resonances are rearrangements, for every `k`
and `r > 0`, `limsup_{T→∞}` of the density of `{r ≤ |Σ a_i e^{iθ_i}|²}` on `[0, T]` is at most
`k! (Σ a_i² / r)^k`. -/
theorem alignDensity_limsup_le (h : PermResonant M.freq) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    limsup (fun T => M.alignDensity r T) atTop ≤ (k ! : ℝ) * (M.incoherent / r) ^ k :=
  AlignmentRare.limsup_le_of_forall
    ((eventually_gt_atTop 0).mono fun _ hT => M.alignDensity_nonneg r hT)
    fun _ hε => M.alignDensity_eventually_le h k hr hε

/-- `k! x^k ≤ exp (−k)` when `e k x ≤ 1`, `x ≥ 0`. -/
lemma factorial_mul_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : Real.exp 1 * k * x ≤ 1) :
    (k ! : ℝ) * x ^ k ≤ Real.exp (-k) := by
  have h1 : (k ! : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h2 : (k : ℝ) * x ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  calc (k ! : ℝ) * x ^ k ≤ (k : ℝ) ^ k * x ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((k : ℝ) * x) ^ k := (mul_pow _ _ _).symm
    _ ≤ Real.exp (-1) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ = Real.exp (-k) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **THEOREM** (exponential rarity). When resonances are rearrangements and
`e · k · Σ a_i² ≤ r`, the upper density of `{r ≤ |Σ a_i e^{iθ_i}|²}` is at most `exp (−k)`. -/
theorem alignDensity_limsup_le_exp (h : PermResonant M.freq) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hk : Real.exp 1 * k * M.incoherent ≤ r) :
    limsup (fun T => M.alignDensity r T) atTop ≤ Real.exp (-k) := by
  refine (M.alignDensity_limsup_le h k hr).trans (factorial_mul_pow_le_exp
    (div_nonneg M.incoherent_nonneg hr.le) k ?_)
  rw [← mul_div_assoc, div_le_one hr]
  exact hk

end Modes

/-! ## The count's rate, eventually -/

namespace CoherentSupply

variable {ι : Type*} [Fintype ι] {M : Modes ι} {R : RegistrationHeat ℝ} (S : CoherentSupply M R)

/-- **THEOREM** (the count's rate is bounded by the rarity of alignment). With whole bits, when
resonances are rearrangements, for `ρ` as in `rate_le_alignDensity`, every `k` and `ε > 0`, the
bits per unit label over `[0, N τ]` are eventually at most
`κ (Σ |a_i|)² / (k_B T ln 2 · ρ) · (k! (4 κ Σ a_i² / (k_B T ln 2))^k + ε)`. -/
theorem rate_eventually_le (hW : WholeBits R) (h : PermResonant M.freq) {ρ : ℝ} (hρ : 0 < ρ)
    (hρτ : ρ ≤ S.τ / 2) (hρs : M.speed * ρ ≤ Real.sqrt (R.bitCost / S.κ) / 2) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, R.count.elapsed 0 (N * S.τ) / (N * S.τ) ≤
      S.κ * M.ceiling / R.bitCost / ρ *
        ((k ! : ℝ) * (M.incoherent / (R.bitCost / S.κ / 4)) ^ k + ε) := by
  have hr : 0 < R.bitCost / S.κ / 4 := by
    have := R.bitCost_pos; have := S.κ_pos; positivity
  have hT : Tendsto (fun N : ℕ => (N : ℝ) * S.τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const S.τ_pos
  have hev := hT.eventually (M.alignDensity_eventually_le h k hr hε)
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  refine (S.rate_le_alignDensity hW hN0 hρ hρτ hρs).trans ?_
  refine mul_le_mul_of_nonneg_left hN (div_nonneg (div_nonneg
    (mul_nonneg S.κ_pos.le M.ceiling_nonneg) R.bitCost_pos.le) hρ.le)

end CoherentSupply

/-! ## The prime clocks -/

/-- **DEFINITION**. The prime clocks up to `P` as modes at the cut: one mode for each prime
`p ≤ P`, amplitude `a`, frequency `log p`, phase `0`. -/
def primeModes (P : ℕ) (a : ℝ) : Modes ↥(TimeLineHull.primeClocks P) where
  amp _ := a
  freq p := Real.log (p : ℕ)
  phase _ := 0

/-- **THEOREM**. The prime frequencies `log p` are independent over the integers. -/
theorem primeModes_intIndependent (P : ℕ) (a : ℝ) : IntIndependent (primeModes P a).freq := by
  intro c hc i
  by_contra hi
  have hprime : ∀ x ∈ (Finset.univ : Finset ↥(TimeLineHull.primeClocks P)), ((x : ℕ)).Prime :=
    fun x _ => (Finset.mem_filter.mp x.2).2
  exact TimeLineHull.primeCombination_ne_zero (fun x : ↥(TimeLineHull.primeClocks P) => (x : ℕ))
    Subtype.val_injective Finset.univ hprime c ⟨i, Finset.mem_univ _, hi⟩ hc

theorem primeModes_permResonant (P : ℕ) (a : ℝ) : PermResonant (primeModes P a).freq :=
  permResonant_of_intIndependent (primeModes_intIndependent P a)

/-- **THEOREM**. For the prime clocks with amplitude `a`, the incoherent total is `π(P) a²`, the
ceiling is `π(P)² a²`, and the clocks are aligned at label `0` when `a ≥ 0`. -/
theorem primeModes_energies (P : ℕ) (a : ℝ) :
    (primeModes P a).incoherent = Nat.primeCounting P * a ^ 2 ∧
      (primeModes P a).ceiling = (Nat.primeCounting P : ℝ) ^ 2 * a ^ 2 ∧
      (0 ≤ a → (primeModes P a).Aligned 0) := by
  have hcard : (Fintype.card ↥(TimeLineHull.primeClocks P) : ℝ) = Nat.primeCounting P := by
    rw [Fintype.card_coe, TimeLineHull.primeClocks_card]
  obtain ⟨hc, hi, _⟩ := (primeModes P a).equal_amplitudes (a := a) fun _ => rfl
  refine ⟨by rw [hi, hcard], by rw [hc, hcard], fun ha => ?_⟩
  refine (primeModes P a).aligned_of_common_angle (θ := 0) (fun _ => ha) fun i => ⟨0, ?_⟩
  simp [Modes.angle, primeModes]

/-- **THEOREM** (the in-phase reading sits inside the alignment set). The real part of the
coherent sum of the prime clocks is `a · S_P(t)`, `S_P(t) = Σ_{p ≤ P} cos (t log p)` of
`AlignmentRare`. So for `a ≥ 0` and `x ≥ 0`, `S_P(t) ≥ x` implies `|Σ a e^{it log p}|² ≥ a² x²`:
the event bounded in `AlignmentRare.alignment_tail` is contained in the alignment set. -/
theorem primeModes_re (P : ℕ) (a t : ℝ) :
    ((primeModes P a).amplitude t).re = a * TimeLineHull.primeReading P t ∧
      ∀ x : ℝ, 0 ≤ a → 0 ≤ x → x ≤ TimeLineHull.primeReading P t →
        a ^ 2 * x ^ 2 ≤ (primeModes P a).coherent t := by
  have hre : ((primeModes P a).amplitude t).re = a * TimeLineHull.primeReading P t := by
    rw [Modes.amplitude, Complex.re_sum, TimeLineHull.primeReading, Finset.mul_sum,
      ← Finset.sum_coe_sort (TimeLineHull.primeClocks P)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Modes.term_re]
    simp [primeModes, Modes.angle, mul_comm]
  refine ⟨hre, fun x ha hx hxS => ?_⟩
  have h1 : a * x ≤ ‖(primeModes P a).amplitude t‖ :=
    (mul_le_mul_of_nonneg_left hxS ha).trans (hre ▸ Complex.re_le_norm _)
  have h2 := pow_le_pow_left₀ (mul_nonneg ha hx) h1 2
  rw [mul_pow] at h2
  exact h2

/-- **THEOREM** (alignment of the prime clocks is exponentially rare). For `n = π(P) > 0`,
amplitude `a ≠ 0` and `c > 0`, the upper density of the labels at which the coherent energy of
the prime clocks reaches the fraction `c²` of the ceiling, `|Σ_{p ≤ P} a e^{it log p}|² ≥ c² n² a²`,
is at most `exp (−⌊c² n / e⌋)`. -/
theorem prime_alignment_exponential (P : ℕ) {a c : ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (hn : 0 < Nat.primeCounting P) :
    limsup (fun T => (primeModes P a).alignDensity
        (c ^ 2 * (Nat.primeCounting P : ℝ) ^ 2 * a ^ 2) T) atTop ≤
      Real.exp (-(⌊c ^ 2 * Nat.primeCounting P / Real.exp 1⌋₊ : ℕ)) := by
  have hn' : (0 : ℝ) < Nat.primeCounting P := by exact_mod_cast hn
  set n : ℝ := (Nat.primeCounting P : ℝ)
  have ha2 : 0 < a ^ 2 := by positivity
  set k := ⌊c ^ 2 * n / Real.exp 1⌋₊
  refine (primeModes P a).alignDensity_limsup_le_exp (primeModes_permResonant P a) k
    (by positivity) ?_
  rw [(primeModes_energies P a).1]
  have hk : (k : ℝ) ≤ c ^ 2 * n / Real.exp 1 := Nat.floor_le (by positivity)
  rw [le_div_iff₀ (Real.exp_pos 1)] at hk
  have : Real.exp 1 * k * (n * a ^ 2) = (k * Real.exp 1) * (n * a ^ 2) := by ring
  rw [this]
  calc (k * Real.exp 1) * (n * a ^ 2) ≤ (c ^ 2 * n) * (n * a ^ 2) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = c ^ 2 * n ^ 2 * a ^ 2 := by ring

/-- **THEOREM** (at a fixed multiple of the incoherent energy the bound does not fall with `n`).
For the prime clocks, at the threshold `λ π(P) a²` with `λ > 0` and `a ≠ 0`, `n = π(P) > 0`, the
upper density of the alignment set is at most `k! / λ^k` for every `k`: a bound that does not
depend on `n`. -/
theorem prime_alignment_at_multiple (P : ℕ) {a lam : ℝ} (ha : a ≠ 0) (hlam : 0 < lam)
    (hn : 0 < Nat.primeCounting P) (k : ℕ) :
    limsup (fun T => (primeModes P a).alignDensity
        (lam * (Nat.primeCounting P * a ^ 2)) T) atTop ≤ (k ! : ℝ) / lam ^ k := by
  have hn' : (0 : ℝ) < Nat.primeCounting P := by exact_mod_cast hn
  have hpos : 0 < (Nat.primeCounting P : ℝ) * a ^ 2 := by positivity
  refine ((primeModes P a).alignDensity_limsup_le (primeModes_permResonant P a) k
    (by positivity)).trans (le_of_eq ?_)
  rw [(primeModes_energies P a).1, div_mul_cancel_right₀ hpos.ne', inv_pow,
    div_eq_mul_inv]


/-! ## The infinite family: finite incoherent energy, unbounded aligned peak -/

/-- **DEFINITION**. The prime clocks up to `P` with amplitude `1 / p`, frequency `log p`, phase `0`. -/
def primeModesInv (P : ℕ) : Modes ↥(TimeLineHull.primeClocks P) where
  amp p := 1 / ((p : ℕ) : ℝ)
  freq p := Real.log (p : ℕ)
  phase _ := 0

/-- **THEOREM** (finite energy, unbounded peak; premise 12). With amplitude `1 / p` on the prime
clock `p`, the incoherent total `Σ_{p ≤ P} 1/p²` stays at most `2` for every `P`, the clocks are
aligned at label `0` for every `P`, and the ceiling `(Σ_{p ≤ P} 1/p)²`, the coherent energy at
that alignment, tends to infinity with `P` (divergence of the prime reciprocals). -/
theorem primeModesInv_energy_peak :
    (∀ P, (primeModesInv P).incoherent ≤ 2) ∧ (∀ P, (primeModesInv P).Aligned 0) ∧
      Tendsto (fun P => (primeModesInv P).ceiling) atTop atTop := by
  have hprime : ∀ P, ∀ p ∈ TimeLineHull.primeClocks P, p.Prime ∧ p < P + 1 := fun P p hp =>
    ⟨(Finset.mem_filter.mp hp).2, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩
  refine ⟨fun P => ?_, fun P => ?_, ?_⟩
  · have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (P + 1)
    simp only [Nat.cast_zero, zero_add, div_one] at h
    refine le_trans ?_ h
    show ∑ x : ↥(TimeLineHull.primeClocks P), (1 / ((x : ℕ) : ℝ)) ^ 2 ≤ _
    rw [Finset.sum_coe_sort (TimeLineHull.primeClocks P) (fun p : ℕ => (1 / (p : ℝ)) ^ 2)]
    simp only [one_div, inv_pow]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
    obtain ⟨hp1, hp2⟩ := hprime P p hp
    exact Finset.mem_Ioo.mpr ⟨hp1.pos, hp2⟩
  · refine (primeModesInv P).aligned_of_common_angle (θ := 0) (fun _ => by
      simp only [primeModesInv]; positivity) fun i => ⟨0, ?_⟩
    simp [Modes.angle, primeModesInv]
  · set f : ℕ → ℝ := {p | Nat.Prime p}.indicator fun n => 1 / (n : ℝ) with hf
    have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
    have hdiv := ((not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp
      not_summable_one_div_on_primes).comp (tendsto_add_atTop_nat 1)
    have hsum : ∀ P, (∑ i ∈ Finset.range (P + 1), f i) = ∑ i : ↥(TimeLineHull.primeClocks P),
        |(primeModesInv P).amp i| := by
      intro P
      simp only [primeModesInv]
      rw [Finset.sum_coe_sort (TimeLineHull.primeClocks P) (fun p : ℕ => |1 / (p : ℝ)|),
        TimeLineHull.primeClocks, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n.Prime <;> simp [hf, hn]
    have hF : Tendsto (fun P => ∑ i : ↥(TimeLineHull.primeClocks P),
        |(primeModesInv P).amp i|) atTop atTop := by
      refine hdiv.congr fun P => ?_
      exact hsum P
    simp only [Modes.ceiling, sq]
    exact hF.atTop_mul_atTop₀ hF

end

end Unification.RegistrationCore.AlignmentThreshold

#print axioms Unification.RegistrationCore.AlignmentThreshold.Modes.alignDensity_limsup_le
#print axioms Unification.RegistrationCore.AlignmentThreshold.CoherentSupply.rate_eventually_le
#print axioms Unification.RegistrationCore.AlignmentThreshold.prime_alignment_exponential
#print axioms Unification.RegistrationCore.AlignmentThreshold.primeModesInv_energy_peak
