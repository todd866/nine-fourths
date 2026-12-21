import Unification.RegistrationHeat.PairBalance

/-!
# Quantum horizon response of a spent probe

Use the last bit leaving the reversible contact word. Contact depth
diverges while drive strength tends to zero, with no relative rate
constraint. Oscillator frequencies, drive rows, the probe preparation
and the spacetime field are inputs.
-/

namespace Unification.RegistrationCore.ThermalDigits.ContactField

open Filter Topology Landauer MeasurementAsErasure Unification.Unruh InfiniteLadder
open HorizonPencil Jacobson Matrix PairBalance Supply Response
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState classical_entropy)

noncomputable section

variable (P : LadderState ℕ) {q : ℝ}

/-- The probability of an excited output in contact n+1. -/
def fraction (hq : 0 < q) (n : ℕ) := (1 - (ladder P hq n).p 0) / (1+q)

theorem outgoing (hq : 0 < q) (n : ℕ) :
    HasSum (fun j => ∑ w : Bits n, (output P hq (n+1)).p (j,Fin.cons true w))
      (fraction P hq n) := by
  have shift : HasSum (fun j => (ladder P hq n).p (j+1)) (1 - (ladder P hq n).p 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (ladder P hq n).hasSum
  simp only [marginal,incoming,contact,Bool.false_eq_true,↓reduceIte,mul_one]
  exact shift.div_const _

def last (hq : 0 < q) (n : ℕ) :=
  ∑' j, ∑ w : Bits n, (output P hq (n+1)).p (j,Fin.cons true w)

theorem last_eq (hq : 0 < q) (n : ℕ) : last P hq n = fraction P hq n :=
  (outgoing P hq n).tsum_eq

theorem prepared (hq : 0 < q) (lt : q < 1) :
    Tendsto (last P hq) atTop (𝓝 (excited q)) := by
  rw [show last P hq = fraction P hq from funext (last_eq P hq)]
  have e := converges hq lt (realizes P hq) 0
  have z : (geom q hq.le lt).p 0 = 1-q := by
    change (1-q)*q^0 = _
    simp
  rw [z] at e
  simpa only [sub_sub_cancel] using! ((e.const_sub 1).div_const (1+q))

def pair (hq : 0 < q) (n : ℕ) : ProbDist (Fin 2) where
  prob i := if i = 1 then last P hq n else 1 - last P hq n
  nonneg i := by
    have a := (ladder P hq n).nonneg 0
    have b := (ladder P hq n).le_one 0
    rw [last_eq]
    unfold fraction
    split
    · exact div_nonneg (by linarith) (by positivity)
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  sum_eq_one := by simp [Fin.sum_univ_two]

def probe (hq : 0 < q) (n : ℕ) (x : ℝ) : QuantumHistory (Fin 2) (Fin 2) where
  ρ₀ := classicalState (pair P hq n)
  U _ := rotate x
  unitary _ := Response.unitary x
  blk _ := id

def pop (p x : ℝ) := p + (1 - 2*p) * Real.sin x ^ 2

def observed (hq : 0 < q) (n : ℕ) (x : ℝ) := diagDist ((probe P hq n x).state 1)

theorem born (hq : 0 < q) (n : ℕ) (x : ℝ) :
    (observed P hq n x).prob 1 = pop (last P hq n) x := by
  rw [observed,QuantumHistory.state_succ]
  simp only [diagDist,pinchDensity_mat,pinch_apply,ite_true]
  change (unitaryConj (rotate x) (classicalState (pair P hq n)).mat 1 1).re = _
  simp [unitaryConj,rotate,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
    vecMul,dotProduct,classicalState,pair,pop,
    -Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div,-one_div]
  linear_combination last P hq n * (Real.sin_sq_add_cos_sq x)

def gain (hq : 0 < q) (n : ℕ) (x : ℝ) :=
  vonNeumannEntropy ((probe P hq n x).state 1) - vonNeumannEntropy ((probe P hq n x).state 0)

theorem gain_eq (hq : 0 < q) (n : ℕ) (x : ℝ) :
    gain P hq n x = Real.binEntropy (pop (last P hq n) x) - Real.binEntropy (last P hq n) := by
  have e : pinchDensity (fun i => i) ((probe P hq n x).state 1) = (probe P hq n x).state 1 := by
    apply DensityMatrix.ext
    rw [QuantumHistory.state_succ]
    ext i j
    by_cases h : i = j <;> simp [pinchDensity_mat,pinch_apply,probe,h]
  have b := vonNeumann_pinch_id ((probe P hq n x).state 1)
  rw [e] at b
  rw [gain,b]
  change shannonEntropy (observed P hq n x) - vonNeumannEntropy (classicalState (pair P hq n)) = _
  rw [binary,born,classical_entropy,binary]
  simp [pair]

/-- A divided difference that remains continuous as both populations move. -/
def slopeTerm (x y : ℝ) := -Real.log x - (y/x) * dslope Real.log 1 (y/x)

theorem term_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x) * slopeTerm x y = Real.negMulLog y - Real.negMulLog x := by
  have e := sub_smul_dslope Real.log 1 (y/x)
  rw [smul_eq_mul,Real.log_one,sub_zero,Real.log_div hy.ne' hx.ne'] at e
  unfold slopeTerm Real.negMulLog
  have f : (y-x)*(y/x) = y*(y/x-1) := by field_simp
  rw [mul_sub,← mul_assoc,f,mul_assoc,e]
  ring

theorem term_limit {x y : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto x (𝓝[≠] 0) (𝓝 a)) (hy : Tendsto y (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun t => slopeTerm (x t) (y t)) (𝓝[≠] 0) (𝓝 (-Real.log a - 1)) := by
  have r := hy.div hx ha.ne'
  rw [div_self ha.ne'] at r
  have s : ContinuousAt (dslope Real.log 1) 1 :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  have e := (hx.log ha.ne').neg.sub (r.mul (s.tendsto.comp r))
  rw [dslope_same,Real.deriv_log',inv_one,one_mul] at e
  exact e

variable {depth : ℝ → ℕ}

theorem weak_pop (hq : 0 < q) (lt : q < 1)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (a : ℝ) :
    Tendsto (fun t => (pop (last P hq (depth t)) (t*a) - last P hq (depth t)) / t^2)
      (𝓝[≠] 0) (𝓝 (Response.contrast q * a^2)) := by
  have h := (prepared P hq lt).comp deep
  have s := Response.response 0 a
  simp only [Response.after,Response.contrast,excited,zero_div,mul_zero,sub_zero,one_mul,zero_add] at s
  simpa only [pop,add_sub_cancel_left,mul_div_assoc,Function.comp_apply,Response.contrast]
    using ((h.const_mul 2).const_sub 1).mul s

theorem weak_gain (hq : 0 < q) (lt : q < 1)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (a : ℝ) :
    Tendsto (fun t => gain P hq (depth t) (t*a) / t^2) (𝓝[≠] 0)
      (𝓝 (Response.contrast q * a^2 * (-Real.log q))) := by
  let x := fun t => last P hq (depth t)
  let y := fun t => pop (x t) (t*a)
  have hx : Tendsto x (𝓝[≠] 0) (𝓝 (excited q)) := (prepared P hq lt).comp deep
  have hy : Tendsto y (𝓝[≠] 0) (𝓝 (excited q)) := by
    have t : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [y,pop] using hx.add (((hx.const_mul 2).const_sub 1).mul ((Real.continuous_sin.continuousAt.tendsto.comp (t.mul_const a)).pow 2))
  have p : 0 < excited q := by unfold excited; positivity
  have b : 0 < 1 - excited q := by
    unfold excited
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have sx := hx.const_sub 1
  have sy := hy.const_sub 1
  have e := (weak_pop P hq lt deep a).mul
    ((term_limit p hx hy).sub (term_limit b sx sy))
  have log : -Real.log (excited q) - 1 - (-Real.log (1-excited q) - 1) = -Real.log q := by
    rw [show 1-excited q = 1/(1+q) by unfold excited; field_simp; ring]
    unfold excited
    rw [Real.log_div hq.ne' (by positivity),Real.log_div one_ne_zero (by positivity),Real.log_one]
    ring
  rw [log] at e
  apply e.congr'
  filter_upwards [hx.eventually (lt_mem_nhds p),hy.eventually (lt_mem_nhds p),
    sx.eventually (lt_mem_nhds b),sy.eventually (lt_mem_nhds b)] with t h₁ h₂ h₃ h₄
  rw [gain_eq,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change (y t - x t) / t^2 * _ = (Real.negMulLog (y t) + Real.negMulLog (1-y t) -
    (Real.negMulLog (x t) + Real.negMulLog (1-x t))) / t^2
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination term_eq h₁ h₂ + term_eq h₃ h₄

open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum

variable {d n : ℕ} (D : ArrayData d n) (start : Fin n → LadderState ℕ)

def heat (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    (((observed (start i) (D.valid i).1 (depth t) (t * (D.row i ⬝ᵥ k))).prob 1 -
      last (start i) (D.valid i).1 (depth t)) / t^2)

theorem energy_limit (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Fin d → ℝ) :
    Tendsto (heat D start depth k) (𝓝[≠] 0) (𝓝 (k ⬝ᵥ (D.form D.energyWeight *ᵥ k))) := by
  rw [ArrayData.quadratic]
  unfold heat
  apply tendsto_finsetSum
  intro i _
  simp only [born,ArrayData.energyWeight,mul_assoc (D.ħ * D.ω i)]
  exact (weak_pop (start i) (D.valid i).1 (D.valid i).2 deep _).const_mul _

variable {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 0 < m) (L : Law T) (law : Represents m L)

def entropy (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, let H := probe (start i) (D.valid i).1 (depth t) (t * (D.row i ⬝ᵥ k))
       (vonNeumannEntropy (Shared.state hm L law H 1) -
         vonNeumannEntropy (Shared.state hm L law H 0)) / t^2

theorem entropy_limit (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Fin d → ℝ) :
    Tendsto (entropy D start hm L law depth k) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k))) := by
  rw [ArrayData.quadratic]
  unfold entropy
  apply tendsto_finsetSum
  intro i _
  simp only [Shared.state_eq,ArrayData.entropyWeight]
  rw [mul_right_comm]
  exact weak_gain (start i) (D.valid i).1 (D.valid i).2 deep _

theorem first_law (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Fin d → ℝ) :
    Tendsto (fun t => heat D start depth k t - D.temperature *
      entropy D start hm L law depth k t) (𝓝[≠] 0) (𝓝 0) := by
  have e := (energy_limit D start deep k).sub
    ((entropy_limit D start hm L law deep k).const_mul D.temperature)
  rw [ArrayData.first_law,sub_self] at e
  exact e

/-- Temperature and limiting excitation flux are identified on a supplied
spacetime horizon field. These identifications are independent hypotheses. -/
theorem field_test {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (temp : ∀ x, (modes x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (heat (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (entropy (modes x) (initial x) hm L law depth k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have matched : ∀ x k, IsNull k → Tendsto ((modes x).energySignal k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k)) := by
    intro x k hk
    rw [tendsto_nhds_unique (flux x k hk) (energy_limit _ _ deep k)]
    exact (modes x).energy_limit k
  rw [← ArrayData.field_test hd F modes temp matched]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have a := entropy_limit (modes x) (initial x) hm L law deep k
  have b := (modes x).entropy_limit k
  exact ⟨fun h => tendsto_nhds_unique a h ▸ b,fun h => tendsto_nhds_unique b h ▸ a⟩

open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint

/-- Center the incoming bit. Its variance is q. -/
def centered (q : ℝ) (b : Bool) := if b then 1 else -q

/-- Lag j compares the newest and oldest inputs in a word of length j+1. -/
def lag (hq : 0 < q) (j : ℕ) :=
  (∑ w : Bits (j+1), (source hq (j+1)).p w *
    (centered q (w 0) * centered q (w (Fin.last j)))) / q

theorem white (hq : 0 < q) (j : ℕ) :
    lag hq j = if j = 0 then 1 else 0 := by
  unfold lag
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,extend,Fin.cons_zero]
  cases j with
  | zero =>
    simp [Fin.last,source,Supply.bit,centered]
    field_simp
  | succ j =>
    have e (w : Bits (j+1)) (b : Bool) :
        (Fin.cons b w : Bits (j+2)) (Fin.last (j+1)) = w (Fin.last j) := by
      change (Fin.cons b w : Bits (j+2)) (Fin.last j).succ = _
      simp
    simp only [e]
    rw [Finset.sum_eq_zero,zero_div,ite_eq_right (Nat.succ_ne_zero _)]
    intro w _
    cases w (Fin.last j) <;> simp [Supply.bit,centered] <;> ring

/-- Represent the normalized correlations of the incoming probes by
Fourier moments. The spectral prescription is an explicit assumption. -/
def ReadsSupply (hq : 0 < q) (A : Law T) : Prop :=
  ∀ k : ℤ, A (fourier k) = (lag hq k.natAbs : ℂ)

omit [Fact (0 < T)] in
theorem spectrum (hq : 0 < q) (A : Law T) :
    ReadsSupply hq A ↔ Represents 1 A := by
  unfold ReadsSupply Spectrum.Represents
  apply forall_congr'
  intro k
  rw [white,moments 1 (by decide)]
  split_ifs <;> simp

theorem unique (hq : 0 < q) (A : Law T) :
    ReadsSupply hq A ↔ A = Spectrum.uniform := by
  rw [spectrum,determined 1 (by decide)]

theorem readout (hq : 0 < q) (A : Law T) (reads : ReadsSupply hq A)
    (n : ℕ) (x : ℝ) (k : ℕ) :
    Shared.reduced A (probe P hq n x) k = ((probe P hq n x).state k).mat :=
  Shared.from_spectrum (by decide : 0 < 1) A ((spectrum hq A).mp reads) _ _

/-- A single law fits every positive supply bias, including every row of
the array. Thus this constraint cannot select the physical frequencies. -/
theorem common (T : ℝ) [Fact (0 < T)] :
    ∃! A : Law T, ∀ {r : ℝ} (hr : 0 < r), ReadsSupply hr A := by
  refine ⟨Spectrum.uniform,fun hr => (unique hr _).mpr rfl,?_⟩
  intro A h
  exact (unique (by norm_num : (0:ℝ) < 1) A).mp (h (by norm_num : (0:ℝ) < 1))

/-- Read the spectrum from one incoming row at one point. No external
choice of phase law is needed once the spectral prescription is fixed. -/
theorem supply_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (x₀ : M) (i₀ : Fin n) (A : Law T)
    (reads : ReadsSupply ((modes x₀).valid i₀).1 A)
    (temp : ∀ x, (modes x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (heat (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (entropy (modes x) (initial x) (by decide : 0 < 1)
      A ((spectrum _ A).mp reads) depth k) (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x :=
  field_test (by decide : 0 < 1) A ((spectrum _ A).mp reads) hd F modes initial deep temp flux

#print axioms outgoing
#print axioms last_eq
#print axioms prepared
#print axioms born
#print axioms gain_eq
#print axioms term_eq
#print axioms term_limit
#print axioms weak_pop
#print axioms weak_gain
#print axioms energy_limit
#print axioms entropy_limit
#print axioms first_law
#print axioms field_test
#print axioms white
#print axioms spectrum
#print axioms unique
#print axioms readout
#print axioms common
#print axioms supply_field
end
end Unification.RegistrationCore.ThermalDigits.ContactField
