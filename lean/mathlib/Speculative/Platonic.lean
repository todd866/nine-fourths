import Unification.Quantum.Records
import Unification.CodeShadow
import Unification.CodeTiming
import Unification.Registration

/-!
# Clock-invariant patterns and their registration

This is a model of parts of Michael Levin's *Ingressing Minds* (2026,
doi:10.3390/philosophies11050161), and gives no proof of its metaphysics.

A pattern here is a complex polynomial function of labelled pair data, invariant under
independent changes of clock origins. Closed-loop monomials give its algebraic form.
Metatime indexes the history of pair data, so a representative can vary while its pattern
values stay fixed. Ingression means sending those values through a separate code and
record register. Threshold timing describes writes driven by the whole's change. The
model supplies a thermal bound and a distinction between static values and active
registration. Agency, minds, and their causal powers lie outside these definitions.
-/

namespace Speculative.Platonic

open Unification

open Clocks MvPolynomial
open scoped BigOperators

noncomputable section

/-- Pair data indexed by a label, a source vertex, and a target vertex. -/
abbrev PairData (L V : Type*) := Quantum.Entry L V → ℂ

/-- The clock action of `Clocks` applied to every label with the same clock origins. -/
def shiftPair {L V : Type*} (u : ClockShift V ℂ) (x : PairData L V) : PairData L V :=
  fun e => shiftAction u (fun i j => x (e.1, i, j)) e.2.1 e.2.2

/-- The subalgebra of polynomial functions invariant under every invertible diagonal
clock shift. The scalar, addition, and multiplication laws are pointwise after evaluation. -/
def patternAlgebra (L V : Type*) : Subalgebra ℂ (MvPolynomial (Quantum.Entry L V) ℂ) where
  carrier := {p | ∀ (u : ClockShift V ℂ) (x : PairData L V),
    eval (shiftPair u x) p = eval x p}
  algebraMap_mem' c := by
    intro u x
    simp [MvPolynomial.algebraMap_eq]
  add_mem' {p q} hp hq := by
    intro u x
    simp only [map_add, hp u x, hq u x]
  mul_mem' {p q} hp hq := by
    intro u x
    simp only [map_mul, hp u x, hq u x]
  zero_mem' := by
    intro u x
    simp
  one_mem' := by
    intro u x
    simp

/-- A polynomial pair-data function together with its clock invariance. The inherited
subalgebra operations make sums and products of these functions patterns. -/
abbrev Pattern (L V : Type*) := ↥(patternAlgebra L V)

/-- Evaluate a pattern at a representative of the pair data. -/
def Pattern.value {L V : Type*} (p : Pattern L V) (x : PairData L V) : ℂ :=
  eval x p.val

/-- Pattern values agree at any two representatives of the same clock orbit. -/
theorem Pattern.value_eq_of_sameOrbit {L V : Type*} (p : Pattern L V) {x y : PairData L V}
    (h : ∃ u : ClockShift V ℂ, shiftPair u x = y) : p.value x = p.value y := by
  obtain ⟨u, rfl⟩ := h
  exact (p.property u x).symm

/-- A monomial whose occurrences pair into closed loops loses all its clock factors.
The loop successor permutes the sources onto the targets. This calculation works for
arbitrary complex units, extending the circle action used in `Quantum.Records`. -/
private theorem loopProduct_eval_shift {L V : Type*} [Fintype L] [Fintype V]
    {d : Quantum.Entry L V →₀ ℕ} (hd : Quantum.ClosedLoops d)
    (u : ClockShift V ℂ) (x : PairData L V) :
    (∏ e, shiftPair u x e ^ d e) = ∏ e, x e ^ d e := by
  classical
  obtain ⟨next, hnext⟩ := hd
  have hprod (y : PairData L V) :
      (∏ a : Quantum.Occurrences d, y a.1) = ∏ e, y e ^ d e := by
    simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcancel :
      (∏ a : Quantum.Occurrences d, (u a.1.2.1 : ℂ)) *
        (∏ a : Quantum.Occurrences d, (u a.1.2.2 : ℂ)⁻¹) = 1 := by
    have hperm : (∏ a : Quantum.Occurrences d, (u a.1.2.2 : ℂ)) =
        ∏ a : Quantum.Occurrences d, (u a.1.2.1 : ℂ) :=
      Fintype.prod_equiv next _ _ (fun a => congrArg (fun i => (u i : ℂ)) (hnext a).symm)
    rw [Finset.prod_inv_distrib, hperm, mul_inv_cancel₀]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _
  rw [← hprod, ← hprod]
  simp only [shiftPair, shiftAction, Finset.prod_mul_distrib]
  rw [mul_right_comm, hcancel, one_mul]

/-- The pattern algebra consists exactly of sums of closed-loop monomials, permitting
products of several loops in a single monomial and the empty product for constants.
The support characterization comes from `Quantum.clockRecord_iff_closedLoops`. -/
theorem mem_patternAlgebra_iff_loop_sum {L V : Type*} [Fintype L] [Fintype V]
    (p : MvPolynomial (Quantum.Entry L V) ℂ) :
    p ∈ patternAlgebra L V ↔ ∀ d ∈ p.support, Quantum.ClosedLoops d := by
  classical
  constructor
  · intro hp
    apply (Quantum.clockRecord_iff_closedLoops p).mp
    intro u x
    have hshift : shiftPair (fun i => (u i).toUnits) x = Quantum.shiftEntries u x := by
      funext e
      simp [shiftPair, shiftAction, Quantum.shiftEntries, div_eq_mul_inv, mul_right_comm]
    rw [← hshift]
    exact hp _ _
  · intro hp u x
    rw [eval_eq', eval_eq']
    exact Finset.sum_congr rfl fun d hd =>
      congrArg (fun z => p.coeff d * z) (loopProduct_eval_shift (hp d hd) u x)

/-- With one label and nonzero entries, pattern values separate clock orbits. The
cycle monomials are patterns, so the reverse direction uses `Clocks.sameOrbit_iff_cycles`.
The hypothesis on entries is the domain of that orbit theorem. -/
theorem patterns_separate_orbits {V : Type*}
    (x y : NonzeroPairData V ℂ) :
    (∀ p : Pattern Unit V, p.value (fun e => x.val e.2.1 e.2.2) =
      p.value (fun e => y.val e.2.1 e.2.2)) ↔ SameOrbit x.val y.val := by
  classical
  constructor
  · intro h
    apply (sameOrbit_iff_cycles x y).mpr
    intro m c
    let p : MvPolynomial (Quantum.Entry Unit V) ℂ :=
      ∏ r : Fin (m + 1), X ((), c r, c (cycleNext r))
    have hp (z : PairData Unit V) :
        eval z p = cycleProd (fun i j => z ((), i, j)) c := by
      simp [p, cycleProd, map_prod]
    have hinv : p ∈ patternAlgebra Unit V := by
      intro u z
      simpa only [hp, shiftPair] using
        cycleProd_shiftAction u (fun i j => z ((), i, j)) c
    simpa only [Pattern.value, hp] using h ⟨p, hinv⟩
  · rintro ⟨u, hu⟩ p
    apply p.value_eq_of_sameOrbit
    refine ⟨u, ?_⟩
    funext e
    exact congrFun (congrFun hu e.2.1) e.2.2

/-- An off-diagonal nonzero entry gives an injective continuous path of representatives
in one clock orbit. All patterns are constant in metatime along the path. The variation
is in pair data and represents no change in the invariant orbit. -/
theorem continuous_orbit_with_constant_patterns {L V : Type*}
    (x : PairData L V) (label : L) {i j : V} (hij : i ≠ j) (hx : x (label, i, j) ≠ 0) :
    ∃ γ : ℝ → PairData L V, γ 0 = x ∧ Continuous γ ∧ Function.Injective γ ∧
      (∀ t, ∃ u : ClockShift V ℂ, shiftPair u x = γ t) ∧
      ∀ t (p : Pattern L V), p.value (γ t) = p.value x := by
  classical
  let a (v : V) : ℝ := if v = i then 1 else 0
  let f (v : V) (t : ℝ) : ℂ := (Real.exp (a v * t) : ℂ)
  have hf (v : V) : Continuous (f v) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hne (v : V) (t : ℝ) : f v t ≠ 0 := by simp [f]
  let u (t : ℝ) : ClockShift V ℂ := fun v => Units.mk0 (f v t) (hne v t)
  let γ (t : ℝ) : PairData L V := shiftPair (u t) x
  have hγ (t : ℝ) (e : Quantum.Entry L V) :
      γ t e = f e.2.1 t * x e * (f e.2.2 t)⁻¹ := by
    simp [γ, shiftPair, shiftAction, u]
  refine ⟨γ, ?_, ?_, ?_, fun t => ⟨u t, rfl⟩, fun t p => (p.property (u t) x)⟩
  · funext e
    simp [hγ, f]
  · apply continuous_pi
    intro e
    simp only [hγ]
    exact ((hf _).mul continuous_const).mul ((hf _).inv₀ (hne _))
  · intro s t hst
    have he := congrFun hst (label, i, j)
    have hi : a i = 1 := by simp [a]
    have hj : a j = 0 := by simp [a, hij.symm]
    simp only [hγ, f, hi, hj, one_mul, zero_mul, Real.exp_zero,
      Complex.ofReal_one, inv_one, mul_one] at he
    exact Real.exp_injective (Complex.ofReal_injective ((mul_right_cancel₀ hx) he))

section Ingression

variable {L V J ι Shadow Record : Type*} {k : ℕ}
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]

/-- Ingression of selected loop sums into the record register. The H2 code reads their
values, and the linear writer adds the resulting increment to the existing record. -/
def ingress (p : J → Pattern L V) (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k)
    (write : Shadow →ₗ[ℝ] Record) (x : PairData L V) :
    CodeShadow.SliceTriple ι ℝ × Record → CodeShadow.SliceTriple ι ℝ × Record :=
  CodeShadow.shadowRegisterStep layer (fun y r => r + write y) (fun j => (p j).value x)

/-- Two clock representatives yield the same ingression update. This is an invariance
of the record payload, independent of any rule for when a write takes place. -/
theorem ingress_eq_of_sameOrbit (p : J → Pattern L V)
    (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k) (write : Shadow →ₗ[ℝ] Record)
    {x y : PairData L V} (h : ∃ u : ClockShift V ℂ, shiftPair u x = y) :
    ingress (ι := ι) p layer write x = ingress p layer write y := by
  apply CodeShadow.shadowRegisterStep_factors_through_code
  exact congrArg layer.code (funext fun j => (p j).value_eq_of_sameOrbit h)

/-- The linear update channel in `ingress) writes at most `k` independent cells.
Its minimum Landauer heat budget is at most `k k_B T ln 2` at the registrar's
temperature (Landauer 1961). A bound on the minimum budget gives no upper bound
on actual heat. The cells count independent update directions in the code model. -/
theorem ingress_cells_and_minHeat_le {Cell : Type*}
    (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k) (write : Shadow →ₗ[ℝ] Record)
    (reg : Registration.Registrar Cell) :
    CodeShadow.cellsWritten (write.comp layer.code) ≤ k ∧
    reg.minHeat (CodeShadow.cellsWritten (write.comp layer.code) : ℝ) ≤
      (k : ℝ) * (reg.kT * Real.log 2) := by
  have hcells := CodeShadow.shadow_cells_le layer write
  exact ⟨hcells, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcells) reg.landauerBit_pos.le⟩

/-- The H1 separating test is unchanged by ingression. In particular a triangle-bearing
law remains triangle-bearing, because the shadow registration updates the record leg. -/
theorem ingress_preserves_triangle [Fintype ι] [DecidableEq ι]
    (p : J → Pattern L V) (layer : CodeShadow.CodeLayer (J → ℂ) Shadow k)
    (write : Shadow →ₗ[ℝ] Record) (x : PairData L V) (W : CodeShadow.SliceTriple ι ℝ)
    (r : Record) (hW : CodeShadow.HasTriangleContent W) :
    CodeShadow.triangleObstruction (ingress p layer write x (W, r)).1 =
      CodeShadow.triangleObstruction W ∧
    CodeShadow.HasTriangleContent (ingress p layer write x (W, r)).1 :=
  ⟨rfl, CodeShadow.whole_survives_shadow_step layer (fun y r => r + write y)
    (fun j => (p j).value x) W r hW⟩

end Ingression

/-- The whole-product scaling premise fixes a heat floor for any registrar at its
bath temperature (Landauer 1961), given enough cells to register the separated
products. The floor is independent of how the substrate implements those cells.
The exponent comes from the input premise, with its stated prefactor and onset. -/
theorem whole_registration_heat_ge {Cell : Type*} (scaling : Registration.WholeProductScaling)
    (reg : Registration.Registrar Cell) {n : ℕ} (hn : scaling.N0 ≤ n)
    (record : Finset Cell) (hsize : scaling.r n ≤ (record.card : ℝ)) :
    scaling.C * (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) ≤
      reg.recordHeat record :=
  reg.recordHeat_ge_of_le_card record ((scaling.lower_bound n hn).trans hsize)

/-- A whole-product count with prefactor at least one gives the coefficient-one
heat floor at any registrar's temperature (Landauer 1961). The H1 Reynolds ladder
in `Hinge` supplies this normalization from Kolmogorov 1941. -/
theorem normalized_registration_heat_ge {Cell : Type*}
    (scaling : Registration.WholeProductScaling) (hC : 1 ≤ scaling.C)
    (reg : Registration.Registrar Cell) {n : ℕ} (hn : scaling.N0 ≤ n)
    (record : Finset Cell) (hsize : scaling.r n ≤ (record.card : ℝ)) :
    (n : ℝ) ^ ((9 : ℝ) / 4) * (reg.kT * Real.log 2) ≤ reg.recordHeat record := by
  have hpow : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ scaling.C * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg n) ((9 : ℝ) / 4))
  exact (mul_le_mul_of_nonneg_right hpow reg.landauerBit_pos.le).trans
    (whole_registration_heat_ge scaling reg hn record hsize)

section Threshold

open MeasureTheory Set
open CodeTiming

/-- Zero change of the whole on an interval gives zero registered time and zero
completed writes. This is a timing result. Constancy of loop values by itself
does not entail zero change of the whole, as the orbit theorem illustrates. -/
theorem zero_change_no_ingression (layer : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hzero : ∀ t ∈ Icc a b, v t = 0) :
    layer.registeredTime v a b = 0 ∧ layer.recordsWritten v a b = 0 := by
  obtain ⟨_, _, htime, hwrites, _⟩ := static_interval_no_consciousness_no_record layer hab hzero
  exact ⟨htime, hwrites⟩

/-- A stationary history of pair data gives constant pattern values and no completed
writes when metric speed drives the threshold registrar. This relates the mathematical
form to a static instance of the registration model. -/
theorem stationary_patterns_write_nothing {L V : Type*} [Fintype L] [Fintype V]
    (layer : CodeLayer) {x : ℝ → PairData L V} {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hspeed : ∀ t, HasMetricSpeed x (v t) t)
    (hstatic : ∀ t ∈ Icc a b, x t = x a) :
    (∀ t ∈ Icc a b, ∀ p : Pattern L V, p.value (x t) = p.value (x a)) ∧
    layer.registeredTime v a b = 0 ∧ layer.recordsWritten v a b = 0 := by
  obtain ⟨_, _, htime, hwrites⟩ :=
    static_trajectory_no_consciousness_no_record layer hab hspeed hstatic
  exact ⟨fun t ht p => congrArg p.value (hstatic t ht), htime, hwrites⟩

/-- Positive registered time is equivalent to positive accumulated change. The rates
have the same nonzero support on the interval. This is about continuum time, before
rounding to completed writes. -/
theorem registeredTime_pos_iff_accumulatedChange_pos (layer : CodeLayer)
    {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ v t) :
    0 < layer.registeredTime v a b ↔ 0 < CodeLayer.accumulatedChange v a b := by
  have hnn : ∀ t ∈ uIcc a b, 0 ≤ v t := by simpa [uIcc_of_le hab] using hnonneg
  have hvae : 0 ≤ᵐ[volume.restrict (uIoc a b)] v := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hnn t (uIoc_subset_uIcc ht)
  let rate := fun t => layer.registeredRate (v t)
  have hrae : 0 ≤ᵐ[volume.restrict (uIoc a b)] rate :=
    hvae.mono fun _ ht => layer.registeredRate_nonneg ht
  have hsupp : Function.support rate ∩ Ioc a b = Function.support v ∩ Ioc a b := by
    ext t
    constructor
    · rintro ⟨ht, htmem⟩
      exact ⟨fun hz => ht (by simp [rate, hz, layer.registeredRate_zero]), htmem⟩
    · rintro ⟨ht, htmem⟩
      have hpos : 0 < v t :=
        lt_of_le_of_ne (hnonneg t (Ioc_subset_Icc_self htmem)) (Ne.symm ht)
      exact ⟨((layer.registeredRate_pos_iff _).2 hpos).ne', htmem⟩
  unfold CodeLayer.registeredTime CodeLayer.accumulatedChange
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hrae
      (layer.registeredRate_intervalIntegrable hv hnn),
    intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hvae hv, hsupp]

/-- Reaching the accumulated threshold gives positive registered time and a positive
write rate somewhere. The threshold is on accumulated change over the interval. -/
theorem accumulated_threshold_ingression (layer : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hv : IntervalIntegrable v volume a b)
    (hthreshold : layer.threshold ≤ CodeLayer.accumulatedChange v a b) :
    0 < layer.registeredTime v a b ∧ ∃ t ∈ Icc a b, 0 < layer.registeredRate (v t) := by
  have htime := (registeredTime_pos_iff_accumulatedChange_pos layer hab hv hnonneg).2
    (layer.threshold_pos.trans_le hthreshold)
  obtain ⟨t, ht, hchange⟩ := exists_conscious_of_registeredTime_pos layer hab hnonneg htime
  exact ⟨htime, t, ht, (layer.registeredRate_pos_iff _).2 hchange⟩

/-- Sustained change sufficient to reach the accumulated threshold gives positive
write rate throughout the interval and positive registered time. A window long
enough for one bandwidth cycle also gives a completed write. This models active
registration, leaving the payload and any interpretation as agency separate. -/
theorem threshold_change_drives_ingression (layer : CodeLayer) {v : ℝ → ℝ} {a len c : ℝ}
    (hc : 0 < c) (hlen : 0 < len) (hthreshold : layer.threshold ≤ c * len)
    (hv : IntervalIntegrable v volume a (a + len))
    (hge : ∀ t ∈ Icc a (a + len), c ≤ v t) :
    (∀ t ∈ Icc a (a + len), 0 < layer.registeredRate (v t)) ∧
    0 < layer.registeredTime v a (a + len) ∧
    (1 ≤ layer.bandwidth * len → 1 ≤ layer.recordsWritten v a (a + len)) := by
  refine ⟨fun t ht => (layer.registeredRate_pos_iff _).mpr (hc.trans_le (hge t ht)), ?_, ?_⟩
  · exact (push_accumulates_threshold layer hc hlen hthreshold hv hge).2.2.2
  · intro hbandwidth
    exact (push_writes_record_of_bandwidth_window layer hc hlen hthreshold hbandwidth hv hge).2

end Threshold

end

end Speculative.Platonic

#print axioms Speculative.Platonic.Pattern.value_eq_of_sameOrbit
#print axioms Speculative.Platonic.loopProduct_eval_shift
#print axioms Speculative.Platonic.mem_patternAlgebra_iff_loop_sum
#print axioms Speculative.Platonic.patterns_separate_orbits
#print axioms Speculative.Platonic.continuous_orbit_with_constant_patterns
#print axioms Speculative.Platonic.ingress_eq_of_sameOrbit
#print axioms Speculative.Platonic.ingress_cells_and_minHeat_le
#print axioms Speculative.Platonic.ingress_preserves_triangle
#print axioms Speculative.Platonic.whole_registration_heat_ge
#print axioms Speculative.Platonic.normalized_registration_heat_ge
#print axioms Speculative.Platonic.zero_change_no_ingression
#print axioms Speculative.Platonic.stationary_patterns_write_nothing
#print axioms Speculative.Platonic.registeredTime_pos_iff_accumulatedChange_pos
#print axioms Speculative.Platonic.accumulated_threshold_ingression
#print axioms Speculative.Platonic.threshold_change_drives_ingression
