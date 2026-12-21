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
end
end Unification.RegistrationCore.ThermalDigits.ContactField
