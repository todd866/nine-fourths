import Mathlib.Analysis.SpecialFunctions.Sigmoid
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


open scoped Kronecker ComplexConjugate
open Supply.Counter.Update (words)

abbrev Aux (k : ℕ) := Bits k × Bits k

def reservoir (hq : 0 < q) (k : ℕ) := (words hq k).prod (words hq k)

def collision (q : ℝ) := ∑ b : Bool, Supply.bit q b ^ 2

theorem collision_bounds (hq : 0 < q) : 0 ≤ collision q ∧ collision q < 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [collision,Fintype.sum_bool]
  simp [Supply.bit]
  field_simp
  nlinarith

theorem finite_depth (hq : 0 < q) : ∃ k : ℕ, collision q ^ k ≤ 1/2 := by
  have b := collision_bounds hq
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one b.1 b.2).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists

theorem ties (hq : 0 < q) (k : ℕ) :
    (∑ w : Bits k, (reservoir hq k).prob (w,w)) = collision q ^ k := by
  simp only [reservoir,ProbDist.prod,words,source,← Finset.prod_mul_distrib,← sq]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => Supply.bit q b ^ 2)]
  simp [collision]

def angle (q : ℝ) (k : ℕ) := Real.arccos (-(collision q ^ k)/(1-collision q ^ k))

theorem tune (hq : 0 < q) {k : ℕ} (size : collision q ^ k ≤ 1/2) :
    collision q ^ k + (1-collision q ^ k) * Real.cos (angle q k) = 0 := by
  have pos := pow_nonneg (collision_bounds hq).1 k
  have d : 0 < 1-collision q ^ k := by linarith
  rw [angle,Real.cos_arccos ((le_div_iff₀ d).mpr (by linarith))
    ((div_le_iff₀ d).mpr (by linarith)),mul_div_cancel₀ _ d.ne']
  ring

def phasor (a : ℝ) : ℂ := Real.cos a + Real.sin a * Complex.I

def tag {k : ℕ} (a : ℝ) (z : Aux k) : ℂ :=
  if z.1 = z.2 then 1
  else if Fintype.equivFin _ z.1 < Fintype.equivFin _ z.2 then phasor a else conj (phasor a)

theorem modulus (a : ℝ) {k : ℕ} (z : Aux k) : tag a z * conj (tag a z) = 1 := by
  have e : phasor a * conj (phasor a) = 1 := by
    have s : (Real.sin a : ℂ)^2 + (Real.cos a : ℂ)^2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq a
    simp only [phasor,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    linear_combination s - (Real.sin a : ℂ)^2 * Complex.I_sq
  unfold tag
  split_ifs <;> simp [e,mul_comm _ (phasor a)]

theorem reflected (a : ℝ) {k : ℕ} (z : Aux k) :
    tag a z + tag a z.swap =
      2 * ((Real.cos a : ℂ) + if z.1 = z.2 then (1 - (Real.cos a : ℂ)) else 0) := by
  obtain ⟨v,w⟩ := z
  by_cases h : v = w
  · subst w; simp [tag]; ring
  have ne := (Fintype.equivFin (Bits k)).injective.ne h
  rcases ne.lt_or_gt with l|l
  · simp [tag,h,Ne.symm h,l,not_lt.mpr l.le,phasor,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring
  · simp [tag,h,Ne.symm h,l,not_lt.mpr l.le,phasor,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring

theorem cancelled (hq : 0 < q) {k : ℕ} (size : collision q ^ k ≤ 1/2) :
    ∑ z : Aux k, (reservoir hq k).prob z * tag (angle q k) z = 0 := by
  let a := angle q k
  let p := fun z : Aux k => ((reservoir hq k).prob z : ℂ)
  have total : ∑ z, p z = 1 := by
    unfold p
    rw [← Complex.ofReal_sum,ProbDist.sum_eq_one,Complex.ofReal_one]
  have flip : (∑ z, p z * tag a z.swap) = ∑ z, p z * tag a z := by
    rw [← (Equiv.prodComm (Bits k) (Bits k)).sum_comp (fun z => p z * tag a z)]
    apply Finset.sum_congr rfl
    intro z _
    simp [p,reservoir,ProbDist.prod,mul_comm]
  have diagonal : (∑ z, p z * (if z.1 = z.2 then 1 - (Real.cos a : ℂ) else 0)) =
      (collision q ^ k : ℝ) * (1 - (Real.cos a : ℂ)) := by
    rw [Fintype.sum_prod_type,← ties hq k,Complex.ofReal_sum,Finset.sum_mul]
    simp [p,mul_ite]
  have e : (∑ z, p z * tag a z) + (∑ z, p z * tag a z.swap) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add,reflected,← mul_assoc,mul_comm _ (2:ℂ)]
    have u : (collision q ^ k : ℝ) +
        (1 - ((collision q ^ k : ℝ) : ℂ)) * (Real.cos a : ℂ) = 0 := by
      exact_mod_cast tune hq size
    simp only [mul_assoc,← Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    rw [diagonal,← Finset.sum_mul,total]
    linear_combination 2 * u
  rw [flip] at e
  exact (add_self_eq_zero.mp e)

abbrev Qubit := Fin 2
abbrev Joint (k : ℕ) := Qubit × Aux k

def phase {k : ℕ} (a : ℝ) (s : Joint k) := if s.1 = 0 then 1 else tag a s.2

def gate (k : ℕ) (a : ℝ) : Matrix (Joint k) (Joint k) ℂ := Matrix.diagonal (phase a)

theorem unit (k : ℕ) (a : ℝ) : (gate k a)ᴴ * gate k a = 1 := by
  rw [gate,diagonal_conjTranspose,diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst j
    rw [diagonal_apply_eq,one_apply_eq]
    change conj (phase a i) * phase a i = 1
    rw [mul_comm]
    unfold phase
    split <;> simp [modulus]
  · simp [diagonal_apply_ne _ e,one_apply_ne e]

theorem entry {k : ℕ} (a : ℝ) (ρ : Matrix (Joint k) (Joint k) ℂ) (i j : Joint k) :
    unitaryConj (gate k a) ρ i j = phase a i * ρ i j * conj (phase a j) := by
  rw [unitaryConj,gate,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  rfl

theorem unchanged {k : ℕ} (a : ℝ) (ρ : Matrix (Joint k) (Joint k) ℂ) (i : Joint k) :
    unitaryConj (gate k a) ρ i i = ρ i i := by
  rw [entry,mul_comm (phase a i),mul_assoc]
  unfold phase
  split <;> simp [modulus]

def mixture (hq : 0 < q) (k : ℕ) : Matrix (Aux k) (Aux k) ℂ :=
  Matrix.diagonal fun z => ((reservoir hq k).prob z : ℂ)

theorem dephase (hq : 0 < q) {k : ℕ} (size : collision q ^ k ≤ 1/2)
    (ρ : Matrix Qubit Qubit ℂ) :
    trMem (unitaryConj (gate k (angle q k)) (ρ ⊗ₖ mixture hq k)) = pinch id ρ := by
  ext i j
  by_cases same : i = j
  · subst j
    simp only [trMem,unchanged,Matrix.kroneckerMap_apply,mixture,diagonal_apply_eq,
      ← Finset.mul_sum,← Complex.ofReal_sum,ProbDist.sum_eq_one,Complex.ofReal_one,
      mul_one,pinch_apply,ite_true]
  have e := cancelled hq size
  have ec := congrArg (conj : ℂ → ℂ) e
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at ec
  fin_cases i <;> fin_cases j <;> try contradiction
  · simp [trMem,entry,phase,mixture,Matrix.kroneckerMap_apply,pinch_apply,mul_assoc,
      ← Finset.mul_sum,ec]
  · simp [trMem,entry,phase,mixture,Matrix.kroneckerMap_apply,pinch_apply,
      mul_comm (tag _ _),mul_assoc,← Finset.mul_sum,e]

theorem undo (k : ℕ) (a : ℝ) (ρ : Matrix (Joint k) (Joint k) ℂ) :
    unitaryConj (gate k a)ᴴ (unitaryConj (gate k a) ρ) = ρ := by
  have u := unit k a
  unfold unitaryConj
  rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,u,
    Matrix.one_mul,Matrix.mul_assoc,u,Matrix.mul_one]

def blockSize (hq : 0 < q) := (finite_depth hq).choose

def reduced (hq : 0 < q) (ρ : Matrix Qubit Qubit ℂ) :=
  trMem (unitaryConj (gate (blockSize hq) (angle q (blockSize hq)))
    (ρ ⊗ₖ mixture hq (blockSize hq)))

theorem realized (hq : 0 < q) (l : ℕ) (x : ℝ) :
    reduced hq (unitaryConj (rotate x) (classicalState (pair P hq l)).mat) =
      ((probe P hq l x).state 1).mat := by
  rw [reduced,blockSize,dephase hq (finite_depth hq).choose_spec,QuantumHistory.state_succ,
    pinchDensity_mat]
  rfl

def finalState (hq : 0 < q) (l : ℕ) (x : ℝ) : DensityMatrix Qubit where
  mat := reduced hq (unitaryConj (rotate x) (classicalState (pair P hq l)).mat)
  posSemidef := by rw [realized]; exact ((probe P hq l x).state 1).posSemidef
  trace_eq_one := by rw [realized]; exact ((probe P hq l x).state 1).trace_eq_one

theorem final_eq (hq : 0 < q) (l : ℕ) (x : ℝ) :
    finalState P hq l x = (probe P hq l x).state 1 :=
  DensityMatrix.ext (realized P hq l x)

def directEntropy (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, (vonNeumannEntropy (finalState (start i) (D.valid i).1 (depth t)
      (t * (D.row i ⬝ᵥ k))) -
    vonNeumannEntropy (classicalState (pair (start i) (D.valid i).1 (depth t)))) / t^2

def directEnergy (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    (((diagDist (finalState (start i) (D.valid i).1 (depth t)
      (t * (D.row i ⬝ᵥ k)))).prob 1 - last (start i) (D.valid i).1 (depth t)) / t^2)

theorem direct_limit (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Fin d → ℝ) :
    Tendsto (directEntropy D start depth k) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ (D.form D.entropyWeight *ᵥ k))) := by
  rw [ArrayData.quadratic]
  unfold directEntropy
  apply tendsto_finsetSum
  intro i _
  simp only [final_eq,ArrayData.entropyWeight]
  rw [mul_right_comm]
  exact weak_gain (start i) (D.valid i).1 (D.valid i).2 deep _

theorem direct_energy (depth : ℝ → ℕ) (k : Fin d → ℝ) :
    directEnergy D start depth k = heat D start depth k := by
  funext t
  simp only [directEnergy,final_eq,heat,observed]

/-- A finite diagonal interaction suffices for the one-step entropy test.
The geometry, flux and temperature hypotheses are unchanged. -/
theorem direct_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (temp : ∀ x, (modes x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (directEnergy (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (directEntropy (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [direct_energy] at flux
  have matched : ∀ x k, IsNull k → Tendsto ((modes x).energySignal k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k)) := by
    intro x k hk
    rw [tendsto_nhds_unique (flux x k hk) (energy_limit _ _ deep k)]
    exact (modes x).energy_limit k
  rw [← ArrayData.field_test hd F modes temp matched]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have a := direct_limit (modes x) (initial x) deep k
  have b := (modes x).entropy_limit k
  exact ⟨fun h => tendsto_nhds_unique a h ▸ b,fun h => tendsto_nhds_unique b h ▸ a⟩

open CutStationarity

def joint (hq : 0 < q) (l : ℕ) (x : ℝ) :=
  unitaryConjDensity (unit (blockSize hq) (angle q (blockSize hq)))
    (kronDensity (unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l)))
      (classicalState (reservoir hq (blockSize hq))))

theorem system (hq : 0 < q) (l : ℕ) (x : ℝ) :
    margL (joint P hq l x) = finalState P hq l x := by
  apply DensityMatrix.ext
  rfl

theorem fixed_aux {k : ℕ} (a : ℝ) (hq : 0 < q) (ρ : DensityMatrix Qubit) :
    trSys (unitaryConj (gate k a) (ρ.mat ⊗ₖ mixture hq k)) = mixture hq k := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [trSys,unchanged,Matrix.kroneckerMap_apply,← Finset.sum_mul]
    change ρ.mat.trace * _ = _
    rw [ρ.trace_eq_one,one_mul]
  · simp [trSys,entry,Matrix.kroneckerMap_apply,mixture,diagonal_apply_ne _ e]

theorem auxiliary (hq : 0 < q) (l : ℕ) (x : ℝ) :
    margM (joint P hq l x) = classicalState (reservoir hq (blockSize hq)) := by
  apply DensityMatrix.ext
  exact fixed_aux (angle q (blockSize hq)) hq
    (unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l)))

theorem information (hq : 0 < q) (l : ℕ) (x : ℝ) :
    CutStationarity.mutualInfo (joint P hq l x) =
      vonNeumannEntropy (finalState P hq l x) - vonNeumannEntropy (classicalState (pair P hq l)) := by
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  have e : vonNeumannEntropy (joint P hq l x) =
      vonNeumannEntropy (kronDensity R (classicalState (reservoir hq (blockSize hq)))) :=
    entropy_conj (unit (blockSize hq) (angle q (blockSize hq))) rfl
  have r : vonNeumannEntropy R = vonNeumannEntropy (classicalState (pair P hq l)) :=
    entropy_conj (Response.unitary x) rfl
  rw [CutStationarity.mutualInfo,system,auxiliary,e,entropy_kron,r]
  ring

def correlations (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, CutStationarity.mutualInfo (joint (start i) (D.valid i).1 (depth t)
    (t * (D.row i ⬝ᵥ k))) / t^2

theorem correlation_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (temp : ∀ x, (modes x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (directEnergy (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (correlations (modes x) (initial x) depth k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  rw [← direct_field hd F modes initial deep temp flux]
  have e (x : M) (k : Fin d → ℝ) : correlations (modes x) (initial x) depth k =
      directEntropy (modes x) (initial x) depth k := by
    funext t
    simp only [correlations,information,directEntropy]
  simp only [e]


/-! ## A fixed sign interaction and discrete frequency selection -/

/-- No analog phase parameter. An unequal pair changes the excited
component's sign, and an equal pair does nothing. -/
theorem sign_action {k : ℕ} (z : Aux k) :
    tag Real.pi z = if z.1 = z.2 then 1 else -1 := by
  simp [tag,phasor,-Complex.ofReal_sin,-Complex.ofReal_cos]

theorem sign_mean (hq : 0 < q) (k : ℕ) :
    ∑ z : Aux k, (reservoir hq k).prob z * tag Real.pi z =
      2 * ((collision q ^ k : ℝ) : ℂ) - 1 := by
  have e (z : Aux k) :
      ((reservoir hq k).prob z : ℂ) * tag Real.pi z =
        2 * (if z.1 = z.2 then ((reservoir hq k).prob z : ℂ) else 0) -
          (reservoir hq k).prob z := by
    rw [sign_action]
    split <;> ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,
    ProbDist.sum_eq_one,Complex.ofReal_one]
  rw [Fintype.sum_prod_type,← ties hq k,Complex.ofReal_sum]
  simp

def signOutput (hq : 0 < q) (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) :=
  trMem (unitaryConj (gate k Real.pi) (ρ ⊗ₖ mixture hq k))

theorem coherence (hq : 0 < q) (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) :
    signOutput hq k ρ 1 0 = ρ 1 0 * (2 * ((collision q ^ k : ℝ) : ℂ) - 1) := by
  simp [signOutput,trMem,entry,phase,mixture,Matrix.kroneckerMap_apply,
    mul_comm (tag _ _),mul_assoc,← Finset.mul_sum,sign_mean]

def ExactSign (hq : 0 < q) (k : ℕ) :=
  ∀ ρ : Matrix Qubit Qubit ℂ, signOutput hq k ρ = pinch id ρ

theorem sign_iff (hq : 0 < q) (k : ℕ) :
    ExactSign hq k ↔ collision q ^ k = 1/2 := by
  constructor
  · intro h
    have e := coherence hq k (Matrix.of fun _ _ => 1)
    rw [h] at e
    simp [pinch_apply] at e
    have a : (0:ℝ) = 2 * collision q ^ k - 1 := by exact_mod_cast e
    linarith
  · intro h ρ
    have a : angle q k = Real.pi := by
      rw [angle,h,show -(1/2 : ℝ)/(1-1/2) = -1 by norm_num,Real.arccos_neg_one]
    rw [signOutput,← a]
    exact dephase hq h.le ρ

theorem collision_eq (x : ℝ) : collision x = (1+x^2)/(1+x)^2 := by
  rw [collision,Fintype.sum_bool]
  simp [Supply.bit,div_pow]
  ring

theorem declining {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    collision y < collision x := by
  have pos := hx.trans_lt hxy
  rw [collision_eq,collision_eq,div_lt_div_iff₀ (by positivity) (by positivity)]
  have a : 0 < 1-x*y := by nlinarith
  linarith only [show (1+x^2)*(1+y)^2 - (1+y^2)*(1+x)^2 = 2*(y-x)*(1-x*y) by ring,
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hxy)) a]

theorem collision_low {x : ℝ} (hx : 0 < x) (lt : x < 1) : 1/2 < collision x := by
  have h := declining hx.le lt le_rfl
  rw [collision_eq 1] at h
  norm_num at h
  linarith

theorem depth_needed (hq : 0 < q) (lt : q < 1) {k : ℕ} (h : ExactSign hq k) : 2 ≤ k := by
  rw [sign_iff] at h
  by_contra! e
  interval_cases k
  · norm_num at h
  · rw [pow_one] at h; exact (collision_low hq lt).ne h.symm

theorem unique_bias (k : ℕ) :
    ∃! q : ℝ, (0 < q ∧ q < 1) ∧ collision q ^ (k+2) = 1/2 := by
  have cont : ContinuousOn (fun x => collision x ^ (k+2)) (Set.Icc (0:ℝ) 1) := by
    simp only [collision_eq]
    have num : ContinuousOn (fun x : ℝ => 1+x^2) (Set.Icc (0:ℝ) 1) := by fun_prop
    have den : ContinuousOn (fun x : ℝ => (1+x)^2) (Set.Icc (0:ℝ) 1) := by fun_prop
    have div := num.div den (fun x hx => by have := hx.1; positivity)
    exact div.pow (k+2)
  have top : collision 1 ^ (k+2) < 1/2 := by
    rw [show collision 1 = 1/2 by rw [collision_eq]; norm_num,pow_add]
    have e : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have bottom : 1/2 < collision 0 ^ (k+2) := by simp [collision_eq]; norm_num
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) cont
    (show (1/2:ℝ) ∈ Set.Icc _ _ from ⟨top.le,bottom.le⟩)
  change collision x ^ (k+2) = 1/2 at e
  have strict {u v : ℝ} (hu : 0 ≤ u) (l : u < v) (hv : v ≤ 1) :
      collision v ^ (k+2) < collision u ^ (k+2) :=
    pow_lt_pow_left₀ (declining hu l hv) (collision_bounds (hu.trans_lt l)).1 (by omega)
  refine ⟨x,⟨⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,e⟩,?_⟩
  · rintro rfl; exact bottom.ne e.symm
  · rintro rfl; exact top.ne e
  · rintro y ⟨⟨p,l⟩,a⟩
    rcases lt_trichotomy y x with h|h|h
    · exact False.elim ((strict p.le h hx.2).ne (e.trans a.symm))
    · exact h
    · exact False.elim ((strict hx.1 h l.le).ne (a.trans e.symm))

/-- The parameter k is the number of bits beyond the minimum two. -/
def bias (k : ℕ) := (unique_bias k).exists.choose

theorem selected (k : ℕ) :
    (0 < bias k ∧ bias k < 1) ∧ collision (bias k) ^ (k+2) = 1/2 :=
  (unique_bias k).exists.choose_spec

theorem bias_iff (hq : 0 < q) (lt : q < 1) (k : ℕ) :
    ExactSign hq (k+2) ↔ q = bias k := by
  rw [sign_iff]
  exact ⟨fun h => (unique_bias k).unique ⟨⟨hq,lt⟩,h⟩ (selected k),
    fun e => e.symm ▸ (selected k).2⟩

theorem bias_decreases : StrictAnti bias := by
  apply strictAnti_nat_of_succ_lt
  intro k
  have x := selected k
  have y := selected (k+1)
  have e : collision (bias k) ^ (k+1+2) < 1/2 := by
    rw [show k+1+2 = k+2+1 by omega,pow_succ,x.2]
    linarith [(collision_bounds x.1.1).2]
  by_contra! h
  have le : collision (bias (k+1)) ≤ collision (bias k) := by
    rcases h.eq_or_lt with a|a
    · rw [a]
    · exact (declining x.1.1.le a y.1.2.le).le
  exact e.not_ge (y.2 ▸ pow_le_pow_left₀ (collision_bounds y.1.1).1 le (k+1+2))

def ratio (k : ℕ) := -Real.log (bias k) / (2 * Real.pi)

theorem ratio_pos (k : ℕ) : 0 < ratio k :=
  div_pos (neg_pos.mpr (Real.log_neg (selected k).1.1 (selected k).1.2)) (by positivity)

theorem ratio_increases : StrictMono ratio := by
  intro k l h
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (selected l).1.1
    (bias_decreases h))) (by positivity)

theorem frequency_iff (i : Fin n) (k : ℕ) :
    ExactSign (D.valid i).1 (k+2) ↔ D.ω i = D.κ * ratio k := by
  rw [bias_iff _ (D.valid i).2,ArrayData.base,rindlerBase,ratio]
  have e : ∀ x : ℝ, Real.exp x = bias k ↔ x = Real.log (bias k) := by
    intro x
    exact ⟨fun a => by rw [← a,Real.log_exp],fun a => by rw [a,Real.exp_log (selected k).1.1]⟩
  rw [e]
  have := D.kp
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Only the integer word lengths, the common scales and the linear
couplings are supplied. Every row uses the same fixed sign rule. -/
def bank {ħ κ : ℝ} (hp : 0 < ħ) (kp : 0 < κ) (length : Fin n → ℕ)
    (rows : Fin n → Fin d → ℝ) : ArrayData d n where
  ħ := ħ
  κ := κ
  hp := hp
  kp := kp
  ω i := κ * ratio (length i)
  wp _ := mul_pos kp (ratio_pos _)
  row := rows

theorem bank_exact {ħ κ : ℝ} (hp : 0 < ħ) (kp : 0 < κ) (length : Fin n → ℕ)
    (rows : Fin n → Fin d → ℝ) (i : Fin n) :
    ExactSign ((bank hp kp length rows).valid i).1 (length i + 2) :=
  (frequency_iff _ i _).mpr rfl

/-- The gate acts by the same sign rule at every bias and depth. -/
def signJoint (hq : 0 < q) (k l : ℕ) (x : ℝ) :=
  unitaryConjDensity (unit k Real.pi)
    (kronDensity (unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l)))
      (classicalState (reservoir hq k)))

theorem sign_system (hq : 0 < q) {k : ℕ} (exactGate : ExactSign hq k) (l : ℕ) (x : ℝ) :
    margL (signJoint P hq k l x) = finalState P hq l x := by
  apply DensityMatrix.ext
  change signOutput hq k (unitaryConj (rotate x) (classicalState (pair P hq l)).mat) =
    reduced hq _
  rw [exactGate,reduced,blockSize,dephase hq (finite_depth hq).choose_spec]

theorem sign_information (hq : 0 < q) {k : ℕ} (exactGate : ExactSign hq k)
    (l : ℕ) (x : ℝ) :
    CutStationarity.mutualInfo (signJoint P hq k l x) =
      vonNeumannEntropy (finalState P hq l x) - vonNeumannEntropy (classicalState (pair P hq l)) := by
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  have a : margM (signJoint P hq k l x) = classicalState (reservoir hq k) :=
    DensityMatrix.ext (fixed_aux Real.pi hq R)
  have e : vonNeumannEntropy (signJoint P hq k l x) =
      vonNeumannEntropy (kronDensity R (classicalState (reservoir hq k))) :=
    entropy_conj (unit k Real.pi) rfl
  have r : vonNeumannEntropy R = vonNeumannEntropy (classicalState (pair P hq l)) :=
    entropy_conj (Response.unitary x) rfl
  rw [CutStationarity.mutualInfo,sign_system P hq exactGate,a,e,entropy_kron,r]
  ring

structure Design (d n : ℕ) where
  ħ : ℝ
  κ : ℝ
  hp : 0 < ħ
  kp : 0 < κ
  extra : Fin n → ℕ
  row : Fin n → Fin d → ℝ

def modes (C : Design d n) := bank C.hp C.kp C.extra C.row

def signSignal (C : Design d n) (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, CutStationarity.mutualInfo
    (signJoint (start i) ((modes C).valid i).1 (C.extra i+2) (depth t)
      (t * (C.row i ⬝ᵥ k))) / t^2

def signFlux (C : Design d n) (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, C.ħ * (modes C).ω i *
    (((diagDist (margL (signJoint (start i) ((modes C).valid i).1 (C.extra i+2)
      (depth t) (t * (C.row i ⬝ᵥ k))))).prob 1 -
      last (start i) ((modes C).valid i).1 (depth t)) / t^2)

theorem responses (C : Design d n) (depth : ℝ → ℕ) (k : Fin d → ℝ) :
    signSignal start C depth k = directEntropy (modes C) start depth k ∧
    signFlux start C depth k = directEnergy (modes C) start depth k := by
  have h (i : Fin n) : ExactSign ((modes C).valid i).1 (C.extra i+2) :=
    bank_exact C.hp C.kp C.extra C.row i
  constructor
  · funext t
    unfold signSignal directEntropy
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_information _ _ (h i)]
    rfl
  · funext t
    unfold signFlux directEnergy
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_system _ _ (h i)]
    rfl

/-- No real-valued frequency array or bias-dependent angle appears
among the inputs. The lengths and scale still belong to the design. -/
theorem sign_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (C : M → Design d n) (initial : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (temp : ∀ x, (modes (C x)).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (signFlux (initial x) (C x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (signSignal (initial x) (C x) depth k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have e (x : M) (k : Fin d → ℝ) := responses (initial x) (C x) depth k
  simp only [fun x k => (e x k).2] at flux
  simp only [fun x k => (e x k).1]
  exact direct_field hd F (fun x => modes (C x)) initial deep temp flux


/-! ## Implicit feedback on the residual coherence

The drive uses the exact signed coherence multiplier, with no supplied
target frequency. One controller coordinate spans all biases in (0,1).
-/

def residual (k : ℕ) (u : ℝ) := 2 * collision (Real.sigmoid u) ^ (k+2) - 1

theorem signal (k : ℕ) (u : ℝ) (ρ : Matrix Qubit Qubit ℂ) :
    signOutput (Real.sigmoid_pos u) (k+2) ρ 1 0 = ρ 1 0 * (residual k u : ℂ) := by
  rw [coherence]
  simp [residual]

theorem residual_anti (k : ℕ) : StrictAnti (residual k) := by
  intro u v h
  have e := declining (Real.sigmoid_pos u).le (Real.sigmoid_lt h) (Real.sigmoid_le_one v)
  unfold residual
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ e (collision_bounds (Real.sigmoid_pos v)).1 (by omega : k+2 ≠ 0))
    (by norm_num : (0:ℝ) < 2)) _

theorem residual_cont (k : ℕ) : Continuous (residual k) := by
  have a : Continuous (fun x : ℝ => 1 + Real.sigmoid x ^ 2) := by fun_prop
  have b : Continuous (fun x : ℝ => (1 + Real.sigmoid x) ^ 2) := by fun_prop
  have c := a.div b (fun x => by have := Real.sigmoid_pos x; positivity)
  unfold residual
  simp only [collision_eq]
  exact ((continuous_const (y := (2:ℝ))).mul (c.pow (k+2))).sub (continuous_const (y := (1:ℝ)))

theorem residual_bound (k : ℕ) (u : ℝ) : -1 ≤ residual k u ∧ residual k u ≤ 1 := by
  have a := collision_bounds (Real.sigmoid_pos u)
  have b : collision (Real.sigmoid u) ^ (k+2) ≤ 1 := pow_le_one₀ a.1 a.2.le
  unfold residual
  constructor <;> linarith [pow_nonneg a.1 (k+2)]

def backward (k : ℕ) (u : ℝ) := u - residual k u

theorem backward_strict (k : ℕ) : StrictMono (backward k) :=
  fun _ _ h => sub_lt_sub h (residual_anti k h)

theorem onto (k : ℕ) : Function.Surjective (backward k) := by
  intro u
  have b : u ∈ Set.Icc (backward k (u-1)) (backward k (u+1)) := by
    unfold backward
    constructor <;> linarith [residual_bound k (u-1),residual_bound k (u+1)]
  have c : Continuous (backward k) := continuous_id.sub (residual_cont k)
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (show u-1 ≤ u+1 by linarith) c.continuousOn b
  exact ⟨x,e⟩

def feedback (k : ℕ) : Equiv.Perm ℝ :=
  (Equiv.ofBijective (backward k) ⟨(backward_strict k).injective,onto k⟩).symm

theorem adjustment (k : ℕ) (u : ℝ) : feedback k u - u = residual k (feedback k u) := by
  have e : backward k (feedback k u) = u := (feedback k).symm_apply_apply u
  unfold backward at e
  linarith

theorem feedback_strict (k : ℕ) : StrictMono (feedback k) := by
  intro x y h
  apply (backward_strict k).lt_iff_lt.mp
  change (feedback k).symm (feedback k x) < (feedback k).symm (feedback k y)
  simpa using h

theorem rest (k : ℕ) (u : ℝ) :
    residual k u = 0 ↔ Real.sigmoid u = bias k := by
  rw [← bias_iff (Real.sigmoid_pos u) (Real.sigmoid_lt_one u),sign_iff,residual]
  constructor <;> intro h <;> linarith

def target (k : ℕ) := (show bias k ∈ Set.range Real.sigmoid by
  rw [Real.range_sigmoid]
  exact (selected k).1).choose

theorem target_eq (k : ℕ) : Real.sigmoid (target k) = bias k :=
  (show bias k ∈ Set.range Real.sigmoid by
    rw [Real.range_sigmoid]
    exact (selected k).1).choose_spec

theorem fixed (k : ℕ) : feedback k (target k) = target k := by
  apply (feedback k).symm.injective
  rw [Equiv.symm_apply_apply]
  change target k = backward k (target k)
  rw [backward,(rest k _).mpr (target_eq k),sub_zero]

theorem inward (k : ℕ) (u : ℝ) :
    (u < target k → u < feedback k u ∧ feedback k u < target k) ∧
    (target k < u → target k < feedback k u ∧ feedback k u < u) := by
  have z := (rest k _).mpr (target_eq k)
  constructor
  · intro h
    have e := feedback_strict k h
    rw [fixed] at e
    exact ⟨by linarith [adjustment k u,residual_anti k e],e⟩
  · intro h
    have e := feedback_strict k h
    rw [fixed] at e
    exact ⟨e,by linarith [adjustment k u,residual_anti k e]⟩

def orbit (k : ℕ) (u : ℝ) (j : ℕ) := (feedback k)^[j] u

theorem recurrence (k : ℕ) (u : ℝ) (j : ℕ) :
    orbit k u (j+1) = feedback k (orbit k u j) := Function.iterate_succ_apply' _ _ _

theorem no_capture (k : ℕ) (u : ℝ) (j : ℕ) :
    ExactSign (Real.sigmoid_pos (orbit k u j)) (k+2) ↔ u = target k := by
  rw [bias_iff _ (Real.sigmoid_lt_one _),← target_eq,Real.sigmoid_inj]
  have e : orbit k (target k) j = target k := Function.iterate_fixed (fixed k) j
  exact ⟨fun h => ((feedback k).injective.iterate j) (h.trans e.symm),fun h => h.symm ▸ e⟩

theorem convergent (k : ℕ) (u : ℝ) :
    Tendsto (orbit k u) atTop (𝓝 (target k)) := by
  have finish (x : ℝ) (h : Tendsto (orbit k u) atTop (𝓝 x)) :
      Tendsto (orbit k u) atTop (𝓝 (target k)) := by
    have next := h.comp (tendsto_add_atTop_nat 1)
    have e := (residual_cont k).continuousAt.tendsto.comp next
    have diff := next.sub h
    rw [sub_self] at diff
    have z : residual k x = 0 := by
      apply tendsto_nhds_unique e
      apply diff.congr'
      filter_upwards with j
      simp only [Function.comp_apply,recurrence,adjustment]
    have eq := Real.sigmoid_injective (((rest k x).mp z).trans (target_eq k).symm)
    exact eq ▸ h
  rcases lt_trichotomy u (target k) with l|e|g
  · have below (j : ℕ) : orbit k u j < target k := by
      induction j with
      | zero => exact l
      | succ j ih => rw [recurrence]; exact ((inward k _).1 ih).2
    have mono : Monotone (orbit k u) := monotone_nat_of_le_succ fun j => by
      rw [recurrence]; exact ((inward k _).1 (below j)).1.le
    exact finish _ (tendsto_atTop_ciSup mono ⟨target k,by rintro _ ⟨j,rfl⟩; exact (below j).le⟩)
  · subst u
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
      (Function.iterate_fixed (fixed k) j).symm)
  · have above (j : ℕ) : target k < orbit k u j := by
      induction j with
      | zero => exact g
      | succ j ih => rw [recurrence]; exact ((inward k _).2 ih).1
    have mono : Antitone (orbit k u) := antitone_nat_of_succ_le fun j => by
      rw [recurrence]; exact ((inward k _).2 (above j)).2.le
    exact finish _ (tendsto_atTop_ciInf mono ⟨target k,by rintro _ ⟨j,rfl⟩; exact (above j).le⟩)

theorem fades (k : ℕ) (u : ℝ) (ρ : Matrix Qubit Qubit ℂ) :
    Tendsto (fun j => signOutput (Real.sigmoid_pos (orbit k u j)) (k+2) ρ 1 0)
      atTop (𝓝 0) := by
  have h := (residual_cont k).continuousAt.tendsto.comp (convergent k u)
  rw [(rest k _).mpr (target_eq k)] at h
  simp only [signal]
  simpa only [Complex.ofReal_zero,mul_zero,Function.comp_apply] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_mul (ρ 1 0)

/-- Each adjustment consumes exactly this much of the remaining
coordinate distance. The absolute residual also decreases. -/
theorem descent (k : ℕ) (u : ℝ) :
    |feedback k u - target k| + |residual k (feedback k u)| = |u-target k| ∧
    |residual k (feedback k u)| ≤ |residual k u| := by
  have z := (rest k _).mpr (target_eq k)
  have e := adjustment k u
  rcases lt_trichotomy u (target k) with l|h|g
  · obtain ⟨a,b⟩ := (inward k u).1 l
    have r := residual_anti k a
    rw [abs_of_neg (sub_neg.mpr b),abs_of_pos (by linarith : 0 < residual k (feedback k u)),
      abs_of_neg (sub_neg.mpr l),abs_of_pos (by linarith : 0 < residual k u)]
    constructor <;> linarith
  · rw [h,fixed,z]; simp
  · obtain ⟨a,b⟩ := (inward k u).2 g
    have r := residual_anti k b
    rw [abs_of_pos (sub_pos.mpr a),abs_of_neg (by linarith : residual k (feedback k u) < 0),
      abs_of_pos (sub_pos.mpr g),abs_of_neg (by linarith : residual k u < 0)]
    constructor <;> linarith

theorem finite_error (k : ℕ) (u : ℝ) (j : ℕ) :
    |orbit k u j - target k| + j * |residual k (orbit k u j)| ≤ |u-target k| := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [recurrence,Nat.cast_succ]
    have e := descent k (orbit k u j)
    linarith only [e.1,ih,mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α := ℝ) j)]

def frequency (κ : ℝ) (k : ℕ) (u : ℝ) (j : ℕ) :=
  κ * (-Real.log (Real.sigmoid (orbit k u j)) / (2 * Real.pi))

theorem frequency_limit (κ : ℝ) (k : ℕ) (u : ℝ) :
    Tendsto (frequency κ k u) atTop (𝓝 (κ * ratio k)) := by
  have s := continuous_sigmoid.continuousAt.tendsto.comp (convergent k u)
  rw [target_eq] at s
  exact (((s.log (selected k).1.1.ne').neg).div_const _).const_mul κ

theorem frequency_base {κ : ℝ} (pos : 0 < κ) (k : ℕ) (u : ℝ) (j : ℕ) :
    rindlerBase (frequency κ k u j) κ = Real.sigmoid (orbit k u j) := by
  rw [rindlerBase,frequency]
  rw [show -2 * Real.pi * (κ * (-Real.log (Real.sigmoid (orbit k u j)) /
      (2 * Real.pi))) / κ = Real.log (Real.sigmoid (orbit k u j)) by field_simp]
  exact Real.exp_log (Real.sigmoid_pos _)

theorem any_start {x : ℝ} (p : 0 < x) (lt : x < 1) :
    ∃ u, Real.sigmoid u = x := by
  change x ∈ Set.range Real.sigmoid
  rw [Real.range_sigmoid]
  exact ⟨p,lt⟩

/-- All observed limiting arrays satisfy the exact sign condition,
independently of their initial detunings. -/
theorem selected_limit (extra : Fin n → ℕ) (seed : Fin n → ℝ)
    (lim : ∀ i, Tendsto (frequency D.κ (extra i) (seed i)) atTop (𝓝 (D.ω i)))
    (i : Fin n) : ExactSign (D.valid i).1 (extra i+2) :=
  (frequency_iff D i _).mpr (tendsto_nhds_unique (lim i) (frequency_limit _ _ _))

def arraySignal (extra : Fin n → ℕ) (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, CutStationarity.mutualInfo
    (signJoint (start i) (D.valid i).1 (extra i+2) (depth t)
      (t * (D.row i ⬝ᵥ k))) / t^2

def arrayFlux (extra : Fin n → ℕ) (depth : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    (((diagDist (margL (signJoint (start i) (D.valid i).1 (extra i+2)
      (depth t) (t * (D.row i ⬝ᵥ k))))).prob 1 -
      last (start i) (D.valid i).1 (depth t)) / t^2)

theorem settled (extra : Fin n → ℕ) (seed : Fin n → ℝ)
    (lim : ∀ i, Tendsto (frequency D.κ (extra i) (seed i)) atTop (𝓝 (D.ω i)))
    (depth : ℝ → ℕ) (k : Fin d → ℝ) :
    arraySignal D start extra depth k = directEntropy D start depth k ∧
    arrayFlux D start extra depth k = directEnergy D start depth k := by
  have h := selected_limit D extra seed lim
  constructor
  · funext t
    unfold arraySignal directEntropy
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_information _ _ (h i)]
  · funext t
    unfold arrayFlux directEnergy
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_system _ _ (h i)]

/-- The gate input uses the limit of each feedback sequence. The
contact and weak-drive limit is taken after this controller limit. -/
theorem feedback_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (array : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (extra : M → Fin n → ℕ) (seed : M → Fin n → ℝ)
    (lim : ∀ x i, Tendsto (frequency (array x).κ (extra x i) (seed x i))
      atTop (𝓝 ((array x).ω i)))
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (temp : ∀ x, (array x).temperature = (F.horizon x).TU)
    (flux : ∀ x k, IsNull k → Tendsto (arrayFlux (array x) (initial x) (extra x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (arraySignal (array x) (initial x) (extra x) depth k)
      (𝓝[≠] 0) (𝓝 (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have e (x : M) (k : Fin d → ℝ) :=
    settled (array x) (initial x) (extra x) (seed x) (lim x) depth k
  simp only [fun x k => (e x k).2] at flux
  simp only [fun x k => (e x k).1]
  exact direct_field hd F array initial deep temp flux

theorem design_limit (C : Design d n) (seed : Fin n → ℝ) (i : Fin n) :
    Tendsto (frequency (modes C).κ (C.extra i) (seed i)) atTop (𝓝 ((modes C).ω i)) :=
  frequency_limit _ _ _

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
#print axioms collision_bounds
#print axioms finite_depth
#print axioms ties
#print axioms tune
#print axioms modulus
#print axioms reflected
#print axioms cancelled
#print axioms unit
#print axioms entry
#print axioms unchanged
#print axioms dephase
#print axioms undo
#print axioms realized
#print axioms final_eq
#print axioms direct_limit
#print axioms direct_energy
#print axioms direct_field
#print axioms system
#print axioms fixed_aux
#print axioms auxiliary
#print axioms information
#print axioms correlation_field
#print axioms sign_action
#print axioms sign_mean
#print axioms coherence
#print axioms sign_iff
#print axioms collision_eq
#print axioms declining
#print axioms collision_low
#print axioms depth_needed
#print axioms unique_bias
#print axioms selected
#print axioms bias_iff
#print axioms bias_decreases
#print axioms ratio_pos
#print axioms ratio_increases
#print axioms frequency_iff
#print axioms bank_exact
#print axioms sign_system
#print axioms sign_information
#print axioms responses
#print axioms sign_field
#print axioms signal
#print axioms residual_anti
#print axioms residual_cont
#print axioms residual_bound
#print axioms backward_strict
#print axioms onto
#print axioms adjustment
#print axioms feedback_strict
#print axioms rest
#print axioms target_eq
#print axioms fixed
#print axioms inward
#print axioms recurrence
#print axioms no_capture
#print axioms convergent
#print axioms fades
#print axioms descent
#print axioms finite_error
#print axioms frequency_limit
#print axioms frequency_base
#print axioms any_start
#print axioms selected_limit
#print axioms settled
#print axioms feedback_field
#print axioms design_limit
end
end Unification.RegistrationCore.ThermalDigits.ContactField
