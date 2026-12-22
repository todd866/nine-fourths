import Mathlib

/-!
# The whole: the reversible flow of all the prime modes (premises 0, 4, 5, 17, 18, 20, 25, 34)

Distilled from `todd866/nine-fourths` (`Unification/TimeInfiniteD.lean`, `Folds.lean`,
`NestedTorus.lean`, `MutualTicks.lean`). Mathlib only.

**The object.** The whole is one history on the torus of all the prime modes: at label `t` mode
`p` stands at phase `t · log p` on its own circle (`flow`). The label `t` is the whole's history,
not a clock: only its order is used, and nothing here has a position, a metric or a light cone.
A finite record reads finitely many of its modes (`reading`). The registration side (`Hangs/`)
takes its combinations from this object, not from assumptions about records.

**What the whole does.**
* `log_independent`: the `log p` are independent over `ℚ` (unique factorisation). So no nonzero
  integer combination of the modes has zero frequency (`frequency_ne_zero`).
* `flow_eq_zero_iff`, `flow_injective` (premise 5): every mode is in phase at exactly one label,
  the fold `t = 0`; the history never repeats a state. It is reversible (`flow_neg`): the label
  runs both ways and the state at `-t` is the mirror of the state at `t`.
* `dense_flow_tail` (Kronecker for the infinite torus): after any label the history comes
  arbitrarily close to every state of the whole. Proof (Weyl): finite-support characters of the
  torus span a dense subalgebra (Stone–Weierstrass); the time average of a nonconstant character
  along the flow tends to `0` because its frequency is not `0` (independence); so time averages of
  every continuous reading tend, uniformly in the start, to the Haar average
  (`flow_uniform_haar`); a bump at a state the tail misses would have average `0` and positive
  Haar integral.
* `dense_reading`: so every finite reading, by distinct primes, is dense after every label.
* `visits_after`, `passes`, `axis_passes`: a record whose direction `X` reads the window
  (`1/L X` of a turn) that mode `p X` is in sees every combination of windows after every label,
  passes from any combination to any other, and in particular to its neighbour one tick along any
  one direction. One label `t` for the whole; no slot has its own label.
* `not_locked`: distinct primes are never locked; `same_prime_locked`: one prime read twice is.
* `realised_closure`: the steps the history makes between windows generate every combination.
* `finite_fold_recurs`: every finite reading comes back to the fold after every label, though
  the whole is folded once.

**What is NOT derived.** A visit is not a registration. That the whole passes through a window
says nothing about a record writing it. What turns a visit into a registration is alignment with
enough energy (premise 20); that step is open and is named where it is used
(`BeatTicks.VisitRegisters`).

Numerals: `2π` (one turn of a mode), `2`, `3` (two primes, for the fold), `2 ≤ L` (two windows).
-/

namespace DimensionalUnification.Whole

open MeasureTheory Filter Set
open scoped BigOperators Topology

noncomputable section

/-! ## 1. The whole -/

/-- The phase circle of one mode. -/
abbrev ModePhase := AddCircle (2 * Real.pi)

/-- A state of the whole: one phase for every prime mode. -/
abbrev State := Nat.Primes → ModePhase

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **The whole's history.** At label `t`, mode `p` stands at phase `t · log p`. -/
def flow (t : ℝ) : State := fun p => ↑(t * Real.log (p.val : ℝ))

theorem continuous_flow : Continuous flow :=
  continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)

theorem flow_add (a b : ℝ) : flow (a + b) = flow a + flow b := by
  ext p
  simp only [flow, add_mul, AddCircle.coe_add, Pi.add_apply]

theorem flow_zero : flow 0 = 0 := by
  ext p
  simp [flow]

/-- The history is reversible: the state at `-t` is the mirror of the state at `t`. -/
theorem flow_neg (t : ℝ) : flow (-t) = -flow t := by
  ext p
  simp [flow, neg_mul]

theorem flow_sub (a b : ℝ) : flow (a - b) = flow a - flow b := by
  rw [sub_eq_add_neg, flow_add, flow_neg, ← sub_eq_add_neg]

/-! ## 2. Independence of the frequencies -/

/-- **THEOREM** (independence, unique factorisation). The frequencies `log p` of the prime modes
are linearly independent over `ℚ`. -/
theorem log_independent : LinearIndependent ℚ (fun p : Nat.Primes => Real.log (p.val : ℝ)) := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s g hg i hi
  let pos (p : Nat.Primes) := (g p).toNat
  let neg (p : Nat.Primes) := (-g p).toNat
  let P (e : Nat.Primes → ℕ) : ℕ := ∏ p ∈ s, (p.val) ^ e p
  have hP0 (e : Nat.Primes → ℕ) : P e ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.2.ne_zero
  have hlog (e : Nat.Primes → ℕ) :
      Real.log (P e : ℝ) = ∑ p ∈ s, (e p : ℝ) * Real.log (p.val : ℝ) := by
    simp only [P, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast p.2.ne_zero))]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have split (p : Nat.Primes) : (g p : ℝ) = (pos p : ℝ) - (neg p : ℝ) := by
    have h : g p = (pos p : ℤ) - (neg p : ℤ) := by dsimp [pos, neg]; omega
    exact_mod_cast h
  have same : Real.log (P pos : ℝ) = Real.log (P neg : ℝ) := by
    rw [hlog, hlog, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [zsmul_eq_mul, split, sub_mul] using hg
  have hPP : P pos = P neg := by
    have hp : (0 : ℝ) < P pos := by exact_mod_cast Nat.pos_of_ne_zero (hP0 pos)
    have hn : (0 : ℝ) < P neg := by exact_mod_cast Nat.pos_of_ne_zero (hP0 neg)
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 hp) (Set.mem_Ioi.2 hn) same
  have fact (e : Nat.Primes → ℕ) : (P e).factorization i.val = e i := by
    simp only [P]
    rw [Nat.factorization_prod fun p _ => pow_ne_zero _ p.2.ne_zero, Finset.sum_apply',
      Finset.sum_eq_single i]
    · rw [Nat.factorization_pow, i.2.factorization]; simp
    · intro b _ hb
      rw [Nat.factorization_pow, b.2.factorization]
      have hb' : (b : ℕ) ≠ i := fun h => hb (Subtype.ext h)
      simp [hb']
    · intro h; exact absurd hi h
  have := congrArg (fun n => n.factorization i.val) hPP
  simp only [fact] at this
  dsimp [pos, neg] at this
  omega

/-- The frequency of an integer combination of the modes. -/
def frequency (k : Nat.Primes →₀ ℤ) : ℝ := k.sum fun p z => (z : ℝ) * Real.log (p.val : ℝ)

/-- **THEOREM**. A nonzero integer combination of the modes has nonzero frequency. -/
theorem frequency_ne_zero {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) : frequency k ≠ 0 := by
  intro h
  apply hk
  have hli : LinearIndependent ℤ (fun p : Nat.Primes => Real.log (p.val : ℝ)) :=
    LinearIndependent.restrict_scalars' (R := ℤ) log_independent
  rw [linearIndependent_iff] at hli
  apply hli
  rw [Finsupp.linearCombination_apply, ← h, frequency]
  exact Finsupp.sum_congr fun p _ => by rw [zsmul_eq_mul]

/-! ## 3. Once folded, never repeating (premise 5) -/

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩
private def three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- **THEOREM** (the fold happens once). Every mode is in phase at label `t` iff `t = 0`. -/
theorem flow_eq_zero_iff (t : ℝ) : flow t = 0 ↔ t = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ flow_zero⟩
  have h2 : ((t * Real.log 2 : ℝ) : ModePhase) = 0 := by simpa [flow, two] using congrFun h two
  have h3 : ((t * Real.log 3 : ℝ) : ModePhase) = 0 := by
    simpa [flow, three] using congrFun h three
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h2
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h3
  rw [zsmul_eq_mul] at ha hb
  have h23 : two ≠ three := by decide
  let k : Nat.Primes →₀ ℤ := Finsupp.single two b - Finsupp.single three a
  have hk : frequency k = 0 := by
    have e : frequency k = b * Real.log 2 - a * Real.log 3 := by
      simp only [k, frequency]
      rw [Finsupp.sum_sub_index (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [two, three]
    rw [e]
    have : (b * Real.log 2 - a * Real.log 3) * (2 * Real.pi) = 0 := by
      linear_combination Real.log 2 * hb - Real.log 3 * ha
    exact (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
  have hk0 : k = 0 := by_contra fun hne => frequency_ne_zero hne hk
  have ha0 : a = 0 := by
    have := congrArg (fun f => f three) hk0
    simpa [k, Finsupp.single_apply, h23] using this
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : t * Real.log 2 = 0 := by rw [← ha, ha0]; simp
  exact (mul_eq_zero.1 this).resolve_right hlog.ne'

/-- **THEOREM** (the history never repeats). Distinct labels give distinct states of the whole. -/
theorem flow_injective : Function.Injective flow := by
  intro a b h
  have : flow (a - b) = 0 := by rw [flow_sub, h, sub_self]
  linarith [(flow_eq_zero_iff _).mp this]

/-! ## 4. Density of the history (Kronecker, by Weyl's averages) -/

/-- The mean of a reading `f` over the labels from `0` to `T`. -/
def timeAvg (f : ℝ → ℂ) (T : ℝ) : ℂ := T⁻¹ • ∫ t in (0:ℝ)..T, f t

private theorem timeAvg_const {T : ℝ} (hT : 0 < T) (c : ℂ) : timeAvg (fun _ => c) T = c := by
  rw [timeAvg, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT.ne',
    one_smul]

private theorem timeAvg_add (f g : ℝ → ℂ) (T : ℝ)
    (hf : IntervalIntegrable f volume (0:ℝ) T) (hg : IntervalIntegrable g volume (0:ℝ) T) :
    timeAvg (f + g) T = timeAvg f T + timeAvg g T := by
  simp only [timeAvg, Pi.add_apply]
  rw [intervalIntegral.integral_add hf hg, smul_add]

private theorem timeAvg_const_mul (c : ℂ) (f : ℝ → ℂ) (T : ℝ) :
    timeAvg (fun t => c * f t) T = c * timeAvg f T := by
  simp only [timeAvg]
  rw [intervalIntegral.integral_const_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]
  ring

/-- The mean of `exp(i w t)` tends to `0` for `w ≠ 0`. -/
private theorem tendsto_timeAvg_exp {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun T => timeAvg (fun t => Complex.exp (Complex.I * (w * t))) T) atTop (𝓝 0) := by
  have hwI : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hw)
  have havg : ∀ T ≠ 0, timeAvg (fun t : ℝ => Complex.exp (Complex.I * (w * t))) T =
      T⁻¹ • ((Complex.exp (Complex.I * w * T) - 1) / (Complex.I * w)) := by
    intro T _
    have he : (fun t : ℝ => Complex.exp (Complex.I * (w * t))) =
        fun t : ℝ => Complex.exp (Complex.I * w * t) := by funext t; ring_nf
    simp only [timeAvg, he, integral_exp_mul_complex hwI]
    simp
  have hnorm : ∀ T : ℝ, ‖Complex.exp (Complex.I * w * T)‖ = 1 := fun T => by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hB : Tendsto (fun T : ℝ => (2 / |w|) * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / |w|)).mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
  rw [havg T hT0.ne']
  have hwabs : ‖(w : ℂ)‖ = |w| := by simp
  simp only [norm_smul, norm_div, Complex.norm_mul, Complex.norm_I, one_mul, hwabs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
  calc
    T⁻¹ * (‖Complex.exp (Complex.I * w * T) - 1‖ / |w|) ≤
        T⁻¹ * ((‖Complex.exp (Complex.I * w * T)‖ + ‖(1:ℂ)‖) / |w|) := by
      gcongr
      exact norm_sub_le _ _
    _ = (2 / |w|) * T⁻¹ := by rw [hnorm T, show ‖(1:ℂ)‖ = 1 by simp]; ring

/-- A finite-support character of the torus. -/
private def character (k : Nat.Primes →₀ ℤ) : C(State, ℂ) where
  toFun x := k.prod fun p z => ((AddCircle.toCircle (x p) : Circle) : ℂ) ^ z
  continuous_toFun := continuous_finsetProd _ fun p _ =>
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply p))).zpow₀
      (k p) (fun _ => Or.inl (Circle.coe_ne_zero _))

private theorem character_add (k l : Nat.Primes →₀ ℤ) :
    character (k + l) = character k * character l := by
  ext x
  exact Finsupp.prod_add_index' (by simp) (fun p a b => zpow_add₀ (Circle.coe_ne_zero _) a b)

private theorem character_translate (k : Nat.Primes →₀ ℤ) (x y : State) :
    character k (x + y) = character k x * character k y := by
  simp [character, Finsupp.prod, AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib]

private theorem character_norm (k : Nat.Primes →₀ ℤ) (x : State) : ‖character k x‖ = 1 := by
  simp [character, Finsupp.prod, norm_prod, norm_zpow, Circle.norm_coe]

private theorem character_flow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    character k (flow t) = Complex.exp (Complex.I * (frequency k * t)) := by
  change (∏ p ∈ k.support, _ ^ k p) = _
  simp_rw [flow, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    div_self Real.two_pi_pos.ne', one_mul, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  simp only [frequency, Finsupp.sum, Finset.sum_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Stone–Weierstrass: the characters span a dense subspace of the continuous readings. -/
private theorem span_characters :
    (Submodule.span ℂ (range character)).topologicalClosure = ⊤ := by
  classical
  let A : StarSubalgebra ℂ C(State, ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ (range character)
    star_mem' := by
      change Algebra.adjoin ℂ (range character) ≤ star (Algebra.adjoin ℂ (range character))
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      refine Algebra.subset_adjoin ⟨-k, ?_⟩
      ext x
      simp only [character, ContinuousMap.coe_mk, Finsupp.prod, Finsupp.support_neg,
        Finsupp.coe_neg, Pi.neg_apply, ContinuousMap.star_apply, star_prod, star_zpow₀]
      exact Finset.prod_congr rfl fun p _ => by
        have hinv : star ((AddCircle.toCircle (x p) : Circle) : ℂ) =
            ((AddCircle.toCircle (x p) : Circle) : ℂ)⁻¹ :=
          (Complex.inv_eq_conj (Circle.norm_coe _)).symm
        rw [hinv, inv_zpow, zpow_neg] }
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range character) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_)
      Submodule.subset_span
    · ext x
      simp [character]
    · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, character_add k l⟩
  rw [← hspan]
  apply congr_arg (fun B : StarSubalgebra ℂ C(State, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_)
  intro x y hxy
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy
  let k := Finsupp.single p (1 : ℤ)
  refine ⟨_, ⟨character k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  intro he
  apply hp
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Circle.coe_inj.mp
  simpa [k, character, Finsupp.prod_single_index] using he

/-- Haar measure on the torus of the whole, normalised. -/
def haar : Measure State := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure haar := ⟨Measure.addHaarMeasure_self⟩
instance : Measure.IsAddHaarMeasure haar :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure _))

private theorem integral_character {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) :
    ∫ x, character k x ∂haar = 0 := by
  let a := flow (Real.pi / frequency k)
  have ha : character k a = -1 := by
    rw [show a = _ from rfl, character_flow, ← Complex.ofReal_mul,
      show frequency k * (Real.pi / frequency k) = Real.pi by
        field_simp [frequency_ne_zero hk], mul_comm]
    exact Complex.exp_pi_mul_I
  have hp := measurePreserving_add_left haar a
  have h : (∫ x, character k (a + x) ∂haar) = ∫ x, character k x ∂haar := by
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (character k).continuous.aestronglyMeasurable).symm
  simp_rw [character_translate, ha, integral_const_mul] at h
  linear_combination -(1/2 : ℂ) * h

private def avg (f : C(State, ℂ)) (T : ℝ) (x : State) := timeAvg (fun t => f (x + flow t)) T

private theorem interval_int (f : C(State, ℂ)) (T : ℝ) (x : State) :
    IntervalIntegrable (fun t => f (x + flow t)) volume 0 T :=
  (f.continuous.comp (continuous_const.add continuous_flow)).intervalIntegrable _ _

private theorem haar_int (f : C(State, ℂ)) : Integrable f haar :=
  ⟨f.continuous.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ f.norm_coe_le_norm)⟩

private abbrev timeFilter := comap (Prod.fst : ℝ × State → ℝ) atTop

private theorem weyl_span {f : C(State, ℂ)} (hf : f ∈ Submodule.span ℂ (range character)) :
    Tendsto (fun z : ℝ × State => avg f z.1 z.2) timeFilter (𝓝 (∫ x, f x ∂haar)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    by_cases hk : k = 0
    · subst k
      simp only [character, Finsupp.prod_zero_index, ContinuousMap.coe_mk, integral_const,
        probReal_univ, one_smul]
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
      exact (timeAvg_const hz _).symm
    · rw [integral_character hk, tendsto_zero_iff_norm_tendsto_zero]
      have h := tendsto_timeAvg_exp (frequency_ne_zero hk)
      refine ((tendsto_zero_iff_norm_tendsto_zero.mp h).comp tendsto_comap).congr ?_
      intro z
      simp only [avg, character_translate, character_flow, timeAvg_const_mul,
        norm_mul, character_norm, one_mul, Function.comp_apply]
  | zero => simp [avg, timeAvg]
  | add f g _ _ hf hg =>
    have hadd (z : ℝ × State) : avg (f + g) z.1 z.2 = avg f z.1 z.2 + avg g z.1 z.2 :=
      timeAvg_add _ _ _ (interval_int f _ _) (interval_int g _ _)
    simpa only [hadd, ContinuousMap.add_apply, integral_add (haar_int f) (haar_int g)] using
      hf.add hg
  | smul c f _ hf =>
    simpa only [avg, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
      timeAvg_const_mul] using (tendsto_const_nhds (x := c)).mul hf

private theorem avg_dist_le (f g : C(State, ℂ)) {T : ℝ} (hT : 0 < T) (x : State) :
    dist (avg f T x) (avg g T x) ≤ dist f g := by
  rw [dist_eq_norm, avg, avg, timeAvg, timeAvg, ← smul_sub,
    ← intervalIntegral.integral_sub (interval_int f _ _) (interval_int g _ _), norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => f (x + flow t) - g (x + flow t))
    (C := dist f g) (fun t _ => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  rw [sub_zero, abs_of_pos hT] at h
  calc _ ≤ T⁻¹ * (dist f g * T) := by gcongr
       _ = _ := by field_simp

private theorem integral_dist_le (f g : C(State, ℂ)) :
    dist (∫ y, f y ∂haar) (∫ y, g y ∂haar) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub (haar_int f) (haar_int g)]
  have h := norm_integral_le_of_norm_le_const (μ := haar) (f := fun y => f y - g y)
    (C := dist f g)
    (ae_of_all _ fun y => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  simpa only [probReal_univ, mul_one] using h

/-- **THEOREM** (Weyl). Time averages of every continuous reading of the whole along its history
tend to the Haar average, uniformly in the starting state. -/
theorem flow_uniform_haar (f : C(State, ℂ)) :
    TendstoUniformly (fun T x => timeAvg (fun t => f (x + flow t)) T)
      (fun _ => ∫ y, f y ∂haar) atTop := by
  classical
  have hd : f ∈ closure (Submodule.span ℂ (range character) : Set C(State, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_characters]
    trivial
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  have hi := integral_dist_le f g
  have hclose : ∀ᶠ T : ℝ in atTop, ∀ x, dist (∫ y, g y ∂haar) (avg g T x) < ε / 3 := by
    filter_upwards [eventually_comap.mp
      (Metric.tendsto_nhds.mp (weyl_span hg) (ε / 3) (by positivity))] with T hT x
    exact (dist_comm _ _).trans_lt (hT (T, x) rfl)
  filter_upwards [hclose, eventually_gt_atTop (0 : ℝ)] with T hm hT x
  change dist (∫ y, f y ∂haar) (avg f T x) < ε
  calc
    _ ≤ dist (∫ y, f y ∂haar) (∫ y, g y ∂haar) +
        dist (∫ y, g y ∂haar) (avg g T x) + dist (avg g T x) (avg f T x) :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
      exact add_lt_add (add_lt_add (hi.trans_lt hfg) (hm x))
        ((avg_dist_le g f hT x).trans_lt ((dist_comm g f).trans_lt hfg))
    _ = ε := by ring

/-- **THEOREM** (Kronecker for the whole). After any label the history is dense in the states of
the whole. -/
theorem dense_flow_tail (a : ℝ) : Dense (flow '' Ici a) := by
  intro y
  by_contra hy
  obtain ⟨g, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure (isClosed_singleton (x := y)) (Set.disjoint_singleton_right.mpr hy)
  let f : C(State, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have h := (flow_uniform_haar f).tendsto_at (flow a)
  have he : ∀ᶠ T : ℝ in atTop, timeAvg (fun t => f (flow a + flow t)) T = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [timeAvg, intervalIntegral.integral_of_le hT]
    have hz : ∀ t ∈ Ioc (0 : ℝ) T, f (flow a + flow t) = 0 := by
      intro t ht
      have := hzero (subset_closure (mem_image_of_mem flow (show a + t ∈ Ici a from
        le_add_of_nonneg_right ht.1.le)))
      simpa [f, ← flow_add] using congrArg Complex.ofReal this
    rw [setIntegral_congr_fun measurableSet_Ioc hz]
    simp
  have hi := tendsto_nhds_unique h (tendsto_const_nhds.congr' (he.mono fun _ ht => ht.symm))
  have hreal : (∫ x, g x ∂haar) = 0 := by
    change (∫ x, ((g x : ℝ) : ℂ) ∂haar) = 0 at hi
    rw [integral_complex_ofReal (μ := haar) (f := g)] at hi
    exact_mod_cast hi
  exact (integral_pos_of_integrable_nonneg_ne_zero g.continuous
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (hb x).1) (show g y ≠ 0 by simp [hone (mem_singleton y)])).ne' hreal

/-! ## 5. Finite readings: windows, visits, passes -/

/-- Window combinations of a finite reading: along direction `X`, one of `L X` windows. -/
abbrev Phase {d : ℕ} (L : Fin d → ℕ) := (X : Fin d) → ZMod (L X)

/-- What a record reading the modes `p X` (one per direction) sees of the whole at label `t`. -/
def reading {d : ℕ} (p : Fin d → Nat.Primes) (t : ℝ) : Fin d → ModePhase := fun X => flow t (p X)

/-- **THEOREM**. For distinct primes, every finite reading is dense after every label. -/
theorem dense_reading {d : ℕ} {p : Fin d → Nat.Primes} (hp : Function.Injective p) (a : ℝ) :
    Dense (reading p '' Ici a) := by
  let proj : State → (Fin d → ModePhase) := fun θ X => θ (p X)
  have hc : Continuous proj := continuous_pi fun X => continuous_apply (p X)
  have hs : Function.Surjective proj := fun y =>
    ⟨Function.extend p y 0, funext fun X => hp.extend_apply y 0 X⟩
  have := hs.denseRange.dense_image hc (dense_flow_tail a)
  rwa [image_image] at this

/-- **THEOREM** (every finite reading comes back to the fold). To any tolerance `U` about the fold,
a finite reading by distinct primes is folded again after every label, though the whole is folded
only at `t = 0` (`flow_eq_zero_iff`). -/
theorem finite_fold_recurs {d : ℕ} {p : Fin d → Nat.Primes} (hp : Function.Injective p)
    {U : Set (Fin d → ModePhase)} (hU : U ∈ 𝓝 0) (a : ℝ) : ∃ t, a ≤ t ∧ reading p t ∈ U := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ := (dense_reading hp a).exists_mem_open isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.mpr hU⟩
  exact ⟨t, ht, interior_subset hw⟩

/-- The `k`-th of `L` equal windows on a mode's circle. -/
def arc (L : ℕ) (k : ZMod L) : Set ModePhase :=
  (fun x : ℝ => (x : ModePhase)) ''
    Ioo (2 * Real.pi * (k.val : ℝ) / L) (2 * Real.pi * ((k.val : ℝ) + 1) / L)

/-- The window of a combination: along every direction `X`, window `c X` of mode `p X`'s circle. -/
def window {d : ℕ} (L : Fin d → ℕ) (c : Phase L) : Set (Fin d → ModePhase) :=
  univ.pi fun X => arc (L X) (c X)

/-- At label `t` the whole is in the window of the combination `c`. One label for the whole
reading. -/
def Visits {d : ℕ} {L : Fin d → ℕ} (p : Fin d → Nat.Primes) (c : Phase L) (t : ℝ) : Prop :=
  reading p t ∈ window L c

theorem isOpen_arc (L : ℕ) (k : ZMod L) : IsOpen (arc L k) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem arc_nonempty {L : ℕ} [NeZero L] (k : ZMod L) : (arc L k).Nonempty := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine (nonempty_Ioo.2 ?_).image _
  apply div_lt_div_of_pos_right _ hL
  nlinarith [Real.pi_pos]

/-- **THEOREM** (visits). Any finite family of distinct primes, a resolution per mode, any window
combination: the whole's history visits it after any label. -/
theorem visits_after {d : ℕ} (p : Fin d → Nat.Primes) (hp : Function.Injective p)
    (L : Fin d → ℕ) [∀ X, NeZero (L X)] (c : Phase L) (a : ℝ) :
    ∃ t > a, reading p t ∈ window L c := by
  have hopen : IsOpen (window L c) := isOpen_set_pi finite_univ fun _ _ => isOpen_arc _ _
  have hne : (window L c).Nonempty := univ_pi_nonempty_iff.2 fun X => arc_nonempty (c X)
  obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ := (dense_reading hp (a + 1)).exists_mem_open hopen hne
  exact ⟨t, by simp only [mem_Ici] at ht; linarith, hw⟩

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)]

/-- **THEOREM** (passes). For distinct primes, after every label the history passes from any
combination of windows to any other. -/
theorem passes {p : Fin d → Nat.Primes} (hp : Function.Injective p) (c c' : Phase L) (a : ℝ) :
    ∃ t > a, Visits p c t ∧ ∃ t' > t, Visits p c' t' := by
  obtain ⟨t, ht, hv⟩ := visits_after p hp L c a
  obtain ⟨t', ht', hv'⟩ := visits_after p hp L c' t
  exact ⟨t, ht, hv, t', ht', hv'⟩

/-- **THEOREM** (the whole makes the axis ticks). For distinct primes, after every label the
history passes from every combination to its neighbour one tick along `X` alone. -/
theorem axis_passes {p : Fin d → Nat.Primes} (hp : Function.Injective p) (c : Phase L)
    (X : Fin d) (a : ℝ) :
    ∃ t > a, Visits p c t ∧ ∃ t' > t, Visits p (c + Pi.single X 1) t' :=
  passes hp c _ a

/-- **THEOREM** (distinct primes are not locked). For distinct primes, `X ≠ Y` and `L Y ≥ 2`,
the window along `Y` is not a function of the window along `X` on the whole's history. -/
theorem not_locked {p : Fin d → Nat.Primes} (hp : Function.Injective p) {X Y : Fin d}
    (hXY : X ≠ Y) (hL : 2 ≤ L Y) :
    ¬ ∃ g : ZMod (L X) → ZMod (L Y), ∀ (c : Phase L) t, Visits p c t → c Y = g (c X) := by
  rintro ⟨g, hg⟩
  obtain ⟨t₀, -, h₀⟩ := visits_after p hp L 0 0
  obtain ⟨t₁, -, h₁⟩ := visits_after p hp L (Pi.single Y 1) 0
  have e₀ := hg _ _ h₀
  have e₁ := hg _ _ h₁
  simp only [Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hXY] at e₀ e₁
  have : Fact (1 < L Y) := ⟨by omega⟩
  exact one_ne_zero (e₁.trans e₀.symm)

theorem arc_inj {L : ℕ} [NeZero L] {k k' : ZMod L} {θ : ModePhase}
    (h : θ ∈ arc L k) (h' : θ ∈ arc L k') : k = k' := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpi := Real.pi_pos
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := h
  obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := h'
  have hk : (k.val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt k
  have hk' : (k'.val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt k'
  have bound : ∀ j : ℝ, 0 ≤ j → j + 1 ≤ L → ∀ z : ℝ,
      2 * Real.pi * j / L < z → z < 2 * Real.pi * (j + 1) / L → z ∈ Ico 0 (0 + 2 * Real.pi) := by
    intro j hj hjL z h1 h2
    refine ⟨le_of_lt (lt_of_le_of_lt (by positivity) h1), ?_⟩
    rw [zero_add]
    refine lt_of_lt_of_le h2 ?_
    rw [div_le_iff₀ hL]; nlinarith
  have hyx : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (bound _ (by positivity) hk' y hy1 hy2) (bound _ (by positivity) hk x hx1 hx2)).1 hxy
  subst hyx
  have a1 : (k.val : ℝ) < k'.val + 1 := by
    have := hx1.trans hy2
    rwa [div_lt_div_iff_of_pos_right hL, mul_lt_mul_iff_of_pos_left (by positivity)] at this
  have a2 : (k'.val : ℝ) < k.val + 1 := by
    have := hy1.trans hx2
    rwa [div_lt_div_iff_of_pos_right hL, mul_lt_mul_iff_of_pos_left (by positivity)] at this
  have : k.val = k'.val := by
    have := (show (k.val : ℤ) < k'.val + 1 by exact_mod_cast a1)
    have := (show (k'.val : ℤ) < k.val + 1 by exact_mod_cast a2)
    omega
  exact ZMod.val_injective L this

omit [∀ X, NeZero (L X)] in
/-- **THEOREM** (one prime, locked). Two directions of equal extent read from the same mode are in
the same window at every label. -/
theorem same_prime_locked {N : ℕ} [NeZero N] {p : Fin d → Nat.Primes} {X Y : Fin d}
    (hXY : p X = p Y) {c : Phase (fun _ : Fin d => N)} {t : ℝ} (h : Visits p c t) :
    c X = c Y := by
  have hX := h X (mem_univ _)
  have hY := h Y (mem_univ _)
  simp only [reading, hXY] at hX
  exact arc_inj hX hY

/-- The steps the whole's history makes between windows after every label. -/
def realisedSteps (p : Fin d → Nat.Primes) (L : Fin d → ℕ) : Set (Phase L) :=
  {v | ∀ c a, ∃ t > a, Visits p c t ∧ ∃ t' > t, Visits p (c + v) t'}

/-- **THEOREM**. For distinct primes, the whole's realised steps generate every combination: they
contain the one-direction ticks, which generate. -/
theorem realised_closure {p : Fin d → Nat.Primes} (hp : Function.Injective p) :
    AddSubgroup.closure (realisedSteps p L) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hsum : g = ∑ X, (g X).val • (Pi.single X 1 : Phase L) := by
    ext1 Y
    rw [Finset.sum_apply, Finset.sum_eq_single Y
      (fun X _ hXY => by simp [Pi.single_eq_of_ne' hXY]) (by simp), Pi.smul_apply,
      Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
  rw [hsum]
  exact AddSubgroup.sum_mem _ fun X _ => AddSubgroup.nsmul_mem _
    (AddSubgroup.subset_closure fun c a => axis_passes hp c X a) _

end

end DimensionalUnification.Whole

#print axioms DimensionalUnification.Whole.log_independent
#print axioms DimensionalUnification.Whole.frequency_ne_zero
#print axioms DimensionalUnification.Whole.flow_eq_zero_iff
#print axioms DimensionalUnification.Whole.flow_injective
#print axioms DimensionalUnification.Whole.flow_uniform_haar
#print axioms DimensionalUnification.Whole.dense_flow_tail
#print axioms DimensionalUnification.Whole.dense_reading
#print axioms DimensionalUnification.Whole.finite_fold_recurs
#print axioms DimensionalUnification.Whole.visits_after
#print axioms DimensionalUnification.Whole.passes
#print axioms DimensionalUnification.Whole.axis_passes
#print axioms DimensionalUnification.Whole.not_locked
#print axioms DimensionalUnification.Whole.same_prime_locked
#print axioms DimensionalUnification.Whole.realised_closure
