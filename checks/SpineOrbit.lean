import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import SpineCompact
import Unification.RegistrationHeat.ContactRecovery

/-!
# Phase entropy at the compact spine's own horizon

Use the local measurer before imposing its ledger. The crossing flux is
the emitters' lost heat. It need not equal heat exported by the cut memory.
Build this check as described in docs/REGISTRATION_MAP.md.
-/

namespace SpineCutBudget.Orbit

open Unification Jacobson MeasuredSpacetime RegistrationCore HorizonPencil PhaseOrbit
open Landauer Spine SpineWitness Interlock
open scoped Classical

noncomputable section

variable {d : ℕ}

/-- The measurer already has the geometric inputs, even when its ledger fails. -/
def horizon (H : Measurer d) : HorizonGeometry d where
  T := H.T
  R := H.R
  T_symm := H.T_symm
  R_symm := H.R_symm
  η := H.η
  η_pos := H.η_pos
  ħ := H.ħ
  ħ_pos := H.ħ_pos
  κ := H.boost
  κ_pos := boost_pos H
  c := H.pencil
  c_pos := H.pencil_pos
  deltaQ := H.deltaQ
  deltaA := H.deltaA
  TU := H.temperature
  heat_flux k hk := by rw [H.heat_flux k hk,boost_eq_c_div_ell]
  unruh_temp := rfl
  raychaudhuri_area := H.raychaudhuri_area

structure Reading (H : Measurer d) where
  emitter : Type
  loss : LostRegistrars (horizon H) emitter
  cross : CrossSection (horizon H)
  cut : HorizonCut loss cross
  quantum : QuantumHorizonStretch cut

variable {H : Measurer d} (D : Reading H) {k : Fin d → ℝ}

def entropy (k : Fin d → ℝ) := produced D.quantum k

/-- Two distinct sources of slack in the channel estimate. -/
theorem bounds (hk : IsNull k) :
    entropy D k ≤ Real.log 2 * D.loss.bits k ∧
    Real.log 2 * D.loss.bits k ≤ H.deltaQ k / H.bath.kT := by
  refine ⟨(squeeze D.quantum hk).1, (le_div_iff₀' H.bath.kT_pos).mpr ?_⟩
  rw [bath_kT]
  exact D.loss.heat_ge k hk

theorem funds (hk : IsNull k) {n : ℕ} (enough : Real.log 2 * n ≤ entropy D k) :
    price H * n ≤ H.deltaQ k := by
  rw [price,mul_assoc]
  exact (le_div_iff₀' H.bath.kT_pos).mp
    (enough.trans ((bounds D hk).1.trans (bounds D hk).2))

/-- The sufficient direction needs neither reversibility nor saturation. -/
theorem supply (hk : IsNull k) {n : ℕ} (enough : Real.log 2 * n ≤ entropy D k) :
    Fits H k n := (fixed H).mpr (funds D hk enough)

/-- These equalities concern the quantum information and the crossing
flux. They do not require optimal erasure inside the cut memory. -/
def NoGap := ∀ u, IsNull u →
  entropy D u = Real.log 2 * D.loss.bits u ∧
  Real.log 2 * D.loss.bits u = H.deltaQ u / H.bath.kT

structure Exact : Prop where
  reversible : D.loss.Reversible
  tight : ∀ u, IsNull u → accounted D.cut u = entropy D u

theorem noGap (E : Exact D) : NoGap D := by
  intro u hu
  refine ⟨tight_bits D.quantum hu (E.tight u hu), ?_⟩
  rw [eq_div_iff_mul_eq H.bath.kT_pos.ne',mul_comm,bath_kT]
  exact (D.loss.heat_law E.reversible u hu).symm

theorem flux (E : NoGap D) (hk : IsNull k) :
    H.deltaQ k = H.bath.kT * entropy D k := by
  obtain ⟨a,b⟩ := E k hk
  rw [a,b,mul_div_cancel₀ _ H.bath.kT_pos.ne']

theorem capacity (E : NoGap D) (hk : IsNull k) (s K : ℕ) :
    (∃ n, Nonempty (DimFlowRecorder s K n) ∧ Fits H k n) ↔
      Real.log 2 * leastChannels s K ≤ entropy D k := by
  rw [flow_fits,flux D E hk,price,mul_assoc,mul_le_mul_iff_right₀ H.bath.kT_pos]

/-- A finite quantum system operating over a fixed stretch limits how
many channels can fit. Only the emitter equality is needed here. -/
theorem depth_bound (rev : D.loss.Reversible) (hk : IsNull k) {n : ℕ} (fit : Fits H k n) :
    Real.log 2 * n ≤ ((D.cut.pencil k).q - (D.cut.pencil k).p : ℕ) *
      Real.log (Fintype.card (D.quantum.V k) : ℝ) := by
  apply le_trans _ (D.quantum.bits_le hk)
  have f := (fixed H).mp fit
  have eq : H.deltaQ k = H.temperature * (Real.log 2 * D.loss.bits k) :=
    D.loss.heat_law rev k hk
  rwa [price,bath_kT,mul_assoc,eq,mul_le_mul_iff_right₀ (temperature_pos H)] at f

def AreaLaw := ∀ u, IsNull u → entropy D u = H.η * H.deltaA u

theorem balance (E : NoGap D) : LedgerBalances H ↔ AreaLaw D := by
  unfold LedgerBalances AreaLaw
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [flux D E hu,bath_kT,mul_assoc,mul_right_inj' (temperature_pos H).ne']

/-- At a balanced horizon, the orbit cannot overshoot the area
allowance. This necessary condition works away from equilibrium. -/
theorem ceiling (bal : LedgerBalances H) (hk : IsNull k) :
    entropy D k ≤ H.η * H.deltaA k := by
  have h := (bounds D hk).1.trans (bounds D hk).2
  rwa [bath_kT,bal k hk,mul_assoc,mul_div_cancel_left₀ _ (temperature_pos H).ne'] at h

theorem rigidity (area : AreaLaw D) : LedgerBalances H ↔ NoGap D := by
  constructor
  · intro bal u hu
    have e : H.deltaQ u / H.bath.kT = entropy D u := by
      rw [bath_kT,bal u hu,mul_assoc,mul_div_cancel_left₀ _ (temperature_pos H).ne',area u hu]
    obtain ⟨a,b⟩ := bounds D hu
    exact ⟨le_antisymm a (b.trans_eq e),le_antisymm b (e.le.trans a)⟩
  · intro g u hu
    obtain ⟨a,b⟩ := g u hu
    rw [mul_assoc,← area u hu,a,b,bath_kT,mul_div_cancel₀ _ (temperature_pos H).ne']

section Field

variable {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
  (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x))

include E in
theorem ledgers :
    (∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x)) ↔
      ∀ x, AreaLaw (R x) := by
  refine forall_congr' fun x => ?_
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT,Chain.horizonBath_kT,ms.measurer_temperature_eq_TU x]),
    balance (R x) (E x)]

include E in
theorem field (hd : 3 ≤ d) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x, AreaLaw (R x) := by
  rw [← einstein_iff_canonical_landauer_ledgers_balance hd r ms,ledgers R E]

/-- With the area law fixed, the field equation tests precisely the two
gaps. No assumption about cut heat saturation or reversible emitters. -/
theorem field_gaps (hd : 3 ≤ d) (area : ∀ x, AreaLaw (R x)) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x, NoGap (R x) := by
  rw [← einstein_iff_canonical_landauer_ledgers_balance hd r ms]
  refine forall_congr' fun x => ?_
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT,Chain.horizonBath_kT,ms.measurer_temperature_eq_TU x]),
    rigidity (R x) (area x)]

end Field

/-- Choose the funding horizon at a point of the very same field that supports
the bounded orbit. The remaining cosmological and observational inputs of
completeOrbit still have to be supplied. -/
def assemble {s : ℕ} {X : Type} {r : Geometry.Region X (s + 1)}
    {ms : MeasurerField r} (wf : LedgerOrbit.WeakFieldLimit s r ms)
    (hs : 1 ≤ s) (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x))
    (area : ∀ x, AreaLaw (R x)) (x : X)
    (test : OrbitTest wf (ms.measurer x).bath 1 1 1 1 1 1)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {B : ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade B)
    {u : Fin (s + 1) → ℝ} (hu : IsNull u)
    (enough : Real.log 2 * leastChannels 3 ⌊C.cutoffRatio⌋₊ ≤ entropy (R x) u)
    (similar : OneInterface.SelfSimilarCutoffInterface C)
    (large : Interlock.horizonInterlockThreshold pc M < C.reynolds) :=
  @completeOrbit (s+1) (ms.measurer x) u s X r ms wf hs ((ledgers R E).mpr area)
    test pc M hM B C hu (funds (R x) hu enough) similar large
    ((balance (R x) (E x)).mpr (area x))

section Pointer

open ThermalDigits ThermalDigits.ContactField ThermalDigits.ContactRecovery
open Unruh InfiniteLadder

/-- Two separate debits against one flux. No claim that the pointer is
the horizon memory or that the two resets are microscopically independent. -/
def WithReset (H : Measurer d) (k : Fin d → ℝ) (n : ℕ)
    (p : ProbDist (Fin 2)) {Y : Type} [Fintype Y] [DecidableEq Y] (keep : Fin 2 → Y) :=
  ∃ Q : ℝ, RecordRecovery.ClearGiven H.bath p id keep 0 Q ∧
    (cycleRun H.bath n).totalHeat + Q ≤ H.deltaQ k

variable (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) {j : ℕ}

theorem separate (E : NoGap D) (hk : IsNull k) (n : ℕ)
    (gate : ExactSign hq j) (l : ℕ) (x : ℝ) :
    WithReset H k n (label P hq j l x) (fun _ => ()) ↔
      Real.log 2 * n + (shannonEntropy (pair P hq l) +
        CutStationarity.mutualInfo (signJoint P hq j l x)) ≤ entropy D k := by
  unfold WithReset
  simp only [reset_budget P hq H.bath _ gate,cycle_price,price,mul_assoc,flux D E hk]
  rw [← mul_le_mul_iff_right₀ H.bath.kT_pos,mul_add _ (Real.log 2 * (n : ℝ))]
  constructor
  · rintro ⟨Q,lower,paid⟩
    exact (add_le_add le_rfl lower).trans paid
  · intro paid
    exact ⟨_,le_rfl,paid⟩

theorem retained (n : ℕ) (j l : ℕ) (x : ℝ) :
    WithReset H k n (label P hq j l x) id ↔ Fits H k n := by
  rw [fixed]
  constructor
  · rintro ⟨Q,reset,paid⟩
    rw [RecordRecovery.clear_given_iff] at reset
    have inj : Function.Injective (fun y : Fin 2 => (id y,id y)) :=
      fun _ _ e => congrArg Prod.fst e
    rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
      (shannonEntropy_push_eq_iff_injOn id _).mpr Function.injective_id.injOn,
      sub_self,mul_zero] at reset
    rw [cycle_price] at paid
    exact (le_add_of_nonneg_right reset).trans paid
  · intro paid
    exact ⟨0,reset_with_copy P hq H.bath j l x,by rwa [add_zero,cycle_price]⟩

open Filter Topology

/-- At the channel threshold, even a weak drive separates the two budgets. -/
theorem threshold_reset (E : NoGap D) (hk : IsNull k) {n : ℕ}
    (full : entropy D k = Real.log 2 * n)
    (lt : q < 1) {depth : ℝ → ℕ} (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (gate : ExactSign hq j) {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let p := label P hq j (depth t) (t*b)
      WithReset H k n p id ∧ ¬ WithReset H k n p (fun _ => ()) := by
  filter_upwards [ContactRecovery.separation P hq lt deep gate hb] with t h
  constructor
  · rw [retained]
    exact supply D hk full.ge
  · rw [separate D P hq E hk n gate,full]
    exact not_le.mpr (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos
      (shannonEntropy_nonneg _) h.1))

end Pointer

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``assemble).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 75 && props.size == 37 && result.isConstOf ``SpinePremises do
        throwError "Expected the original spine"
      logInfo m!"Orbit assembly has {xs.size} inputs with {props.size} propositions"

/-! ### A cyclic pointer with a diagonal initial state -/

open MeasurementAsErasure CutStationarity Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
  (v : ι → ZMod N) (μ : ProbDist (ZMod N))

/-- The same controlled translation is used at each step. -/
def shift (t : ℕ) : Equiv.Perm (ι × ZMod N) where
  toFun p := (p.1,p.2 + t • v p.1)
  invFun p := (p.1,p.2 - t • v p.1)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
theorem repeated (t : ℕ) (p : ι × ZMod N) :
    (shift v 1)^[t] p = shift v t p := by
  induction t with
  | zero => simp [shift]
  | succ t ih => rw [Function.iterate_succ_apply',ih]; simp [shift,add_mul,add_assoc]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
theorem returns (p : ι × ZMod N) : (shift v 1)^[N] p = p := by
  rw [repeated]
  simp [shift,nsmul_eq_mul]

def joint (t : ℕ) (ρ : DensityMatrix ι) : DensityMatrix (ι × ZMod N) where
  mat := (ρ.mat ⊗ₖ (classicalState μ).mat).submatrix (shift v t).symm (shift v t).symm
  posSemidef := (ρ.posSemidef.kronecker (classicalState μ).posSemidef).submatrix _
  trace_eq_one := by
    let A := ρ.mat ⊗ₖ (classicalState μ).mat
    change (∑ p, A ((shift v t).symm p) ((shift v t).symm p)) = 1
    rw [Equiv.sum_comp (shift v t).symm (fun p => A p p)]
    change A.trace = 1
    unfold A
    rw [trace_kronecker,ρ.trace_eq_one,(classicalState μ).trace_eq_one,one_mul]

def reduced (t : ℕ) (M : Matrix ι ι ℂ) :=
  partialTraceRight ((M ⊗ₖ (classicalState μ).mat).submatrix (shift v t).symm (shift v t).symm)

theorem reduce_eq (t : ℕ) (M : Matrix ι ι ℂ) :
    reduced v μ t M = pinch (fun i => t • v i) M := by
  ext i j
  rw [reduced,partialTraceRight_apply,pinch_apply]
  by_cases h : t • v i = t • v j
  · simp only [submatrix_apply,shift,Equiv.coe_fn_symm_mk,kroneckerMap_apply,h,ite_true,
      ← Finset.mul_sum]
    refine (congrArg (M i j * ·) (Equiv.sum_comp (Equiv.subRight (t • v j))
      (fun p => (classicalState μ).mat p p))).trans ?_
    change M i j * (classicalState μ).mat.trace = _
    rw [(classicalState μ).trace_eq_one,mul_one]
  · simp only [nsmul_eq_mul] at h
    simp [shift,classicalState,h]

theorem pointer_law (t : ℕ) (ρ : DensityMatrix ι) (b : ZMod N) :
    (partialTraceLeft (joint v μ t ρ).mat b b).re =
      ∑ i, (ρ.mat i i).re * μ.prob (b - t • v i) := by
  simp [partialTraceLeft_apply,joint,shift,classicalState,Complex.re_sum]

theorem uniform_blind (t : ℕ) (ρ : DensityMatrix ι) (b : ZMod N) :
    (partialTraceLeft (joint v ProbDist.uniform t ρ).mat b b).re =
      (ProbDist.uniform (Ω := ZMod N)).prob b := by
  rw [pointer_law]
  simp only [ProbDist.uniform,← Finset.sum_mul,← Complex.re_sum]
  change ρ.mat.trace.re * _ = _
  rw [ρ.trace_eq_one,Complex.one_re,one_mul]

def offset (p : ZMod N × ZMod N) := p.2 + p.1

variable (p : ProbDist (ZMod N))

theorem offset_prob (b : ZMod N) :
    (pushDist offset (p.prod μ)).prob b = ∑ a, p.prob a * μ.prob (b-a) := by
  rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [offset,ProbDist.prod,← eq_sub_iff_add_eq]

theorem joint_label (t : ℕ) (ρ : DensityMatrix ι) (a b : ZMod N) :
    ∑ i ∈ Finset.univ.filter (fun i => t • v i = a),
        ((joint v μ t ρ).mat (i,b) (i,b)).re =
      (pushDist (fun i => t • v i) (diagDist ρ)).prob a * μ.prob (b-a) := by
  rw [pushDist_prob,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_filter.mp hi).2
  simp only [joint,submatrix_apply,shift,Equiv.coe_fn_symm_mk,kroneckerMap_apply,h,
    classicalState,diagonal_apply_eq,diagDist]
  simp

theorem offset_law (t : ℕ) (ρ : DensityMatrix ι) (b : ZMod N) :
    (partialTraceLeft (joint v μ t ρ).mat b b).re =
      (pushDist offset ((pushDist (fun i => t • v i) (diagDist ρ)).prod μ)).prob b := by
  rw [pointer_law,offset_prob,sum_pushDist_mul _ _ (fun a => μ.prob (b-a))]
  rfl

theorem erase_price (B : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven B (p.prod μ) Prod.fst offset 0 Q ↔
      B.kT * (shannonEntropy p + shannonEntropy μ -
        shannonEntropy (pushDist offset (p.prod μ))) ≤ Q := by
  have inj : Function.Injective (fun z : ZMod N × ZMod N => (z.1,offset z)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [offset,Prod.mk.injEq] at h
    obtain ⟨rfl,e⟩ := h
    exact Prod.ext rfl (add_right_cancel e)
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
    shannonEntropy_prod]

theorem mixed_price (B : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven B (p.prod ProbDist.uniform) Prod.fst offset 0 Q ↔
      B.kT * shannonEntropy p ≤ Q := by
  have e : pushDist offset (p.prod ProbDist.uniform) = ProbDist.uniform := by
    ext b
    rw [offset_prob]
    simp only [ProbDist.uniform,← Finset.sum_mul,p.sum_eq_one,one_mul]
  rw [erase_price,e,add_sub_cancel_right]

theorem blank_price (B : ThermalBath) :
    RecordRecovery.ClearGiven B (p.prod (ProbDist.pointMass 0)) Prod.fst offset 0 0 := by
  rw [RecordRecovery.predict_iff]
  rintro ⟨a,b⟩ ⟨c,d⟩ h k e
  have z (x y : ZMod N) (pos : 0 < (p.prod (ProbDist.pointMass 0)).prob (x,y)) : y = 0 := by
    by_contra ne
    simp [ProbDist.prod,ProbDist.pointMass,ne] at pos
  simpa [offset,z a b h,z c d k] using e

/-- The fundamental Fourier mode of the moving pointer fixes a phase
increment for each system basis state. -/
def tone (t : ℕ) (i : ι) := ZMod.stdAddChar (t • v i)

omit [Fintype ι] [DecidableEq ι] in
theorem mode (t : ℕ) (p : ι × ZMod N) :
    ZMod.stdAddChar ((shift v t p).2) = ZMod.stdAddChar p.2 * tone v t p.1 := by
  exact ZMod.stdAddChar.map_add_eq_mul _ _

omit [Fintype ι] [DecidableEq ι] in
theorem period (t : ℕ) (i : ι) : tone v t i ^ N = 1 := by
  rw [tone,← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

/-- Tracing out the translated pointer has the same effect as the full
phase average. The translation itself has no random choice of tick. -/
theorem effective_average (t : ℕ) (M : Matrix ι ι ℂ) :
    reduced v μ t M = average (tone v t) N M := by
  rw [reduce_eq,average_eq _ (NeZero.ne N) _ (period v t) (fun i => t • v i)]
  · intro i j
    exact ZMod.injective_stdAddChar.eq_iff
  · intro i
    simp [tone,ZMod.stdAddChar_apply]

theorem recurrence (M : Matrix ι ι ℂ) : reduced v μ N M = M := by
  rw [reduce_eq]
  ext i j
  simp [pinch_apply,nsmul_eq_mul]

variable {β : Type} [Fintype β] [DecidableEq β]

theorem identifies (t : ℕ) (blk : ι → β) :
    (∀ M, reduced v μ t M = pinch blk M) ↔
      ∀ i j, t • v i = t • v j ↔ blk i = blk j := by
  constructor
  · intro eq i j
    have e := congrArg (fun M : Matrix ι ι ℂ => M i j) (eq (Matrix.of fun _ _ => 1))
    simp only [reduce_eq,pinch_apply,of_apply] at e
    split at e <;> split at e <;> simp_all
  · intro cls M
    rw [reduce_eq]
    ext i j
    simp only [pinch_apply,cls]

/-- The extra side information available for clearing the displacement
is at most the initial entropy deficit of the pointer. -/
theorem deficit (B : ThermalBath) {Q : ℝ}
    (paid : RecordRecovery.ClearGiven B (p.prod μ) Prod.fst offset 0 Q) :
    shannonEntropy p ≤ Q / B.kT + (Real.log N - shannonEntropy μ) := by
  rw [erase_price] at paid
  have bound := shannonEntropy_le_log_card (pushDist offset (p.prod μ))
  rw [ZMod.card] at bound
  linarith [(le_div_iff₀' B.kT_pos).mpr paid]

variable (G : QuantumHistory ι β)

/-- A fresh pointer for one measurement. The charge is for clearing
a separate displacement record while retaining the final pointer. -/
def Allowed (B : ThermalBath) (m : ℕ) (cost : ℝ) :=
  ∃ (N : ℕ) (_ : NeZero N) (v : ι → ZMod N) (t : ℕ) (μ : ProbDist (ZMod N)) (Q : ℝ),
    (∀ M, reduced v μ t M = pinch (G.blk m) M) ∧
    RecordRecovery.ClearGiven B
      ((blockDist (fun i => t • v i) (G.pre m)).prod μ) Prod.fst offset 0 Q ∧
    Q / B.kT + (Real.log N - shannonEntropy μ) ≤ cost

theorem charge (B : ThermalBath) {m : ℕ} {cost : ℝ} (h : Allowed G B m cost) :
    vonNeumannEntropy (G.state (m+1)) - vonNeumannEntropy (G.state m) ≤ cost := by
  obtain ⟨N,inst,v,t,μ,Q,matchCut,paid,price⟩ := h
  have e : G.state (m+1) = pinchDensity (fun i => t • v i) (G.pre m) := by
    apply DensityMatrix.ext
    rw [G.state_succ,pinchDensity_mat,pinchDensity_mat,← matchCut,reduce_eq]
  rw [e,← G.entropy_pre m]
  exact (vonNeumann_pinch_sub_le _ _).trans ((deficit μ _ B paid).trans price)

theorem stretch (B : ThermalBath) (cost : ℕ → ℝ) {a b : ℕ} (h : a ≤ b)
    (ready : ∀ m ∈ Finset.Ico a b, Allowed G B m (cost m)) :
    vonNeumannEntropy (G.state b) - vonNeumannEntropy (G.state a) ≤
      ∑ m ∈ Finset.Ico a b, cost m := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [Finset.sum_Ico_succ_top ab]
    have prev := ih fun m hm => ready m (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hm).1,Nat.lt_succ_of_lt (Finset.mem_Ico.mp hm).2⟩)
    have step := charge G B (ready b (Finset.mem_Ico.mpr ⟨ab,Nat.lt_succ_self _⟩))
    linarith

theorem horizon_cost (D : Reading H) (k : Fin d → ℝ) (cost : ℕ → ℝ)
    (ready : ∀ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q,
      Allowed (D.quantum.quantum k).hist H.bath m (cost m)) :
    entropy D k ≤ ∑ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q, cost m := by
  simp only [entropy,produced,density_eq]
  exact stretch _ _ _ (D.cut.pencil k).hpq ready

theorem area_cost (D : Reading H) (area : AreaLaw D) (hk : IsNull k) (cost : ℕ → ℝ)
    (ready : ∀ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q,
      Allowed (D.quantum.quantum k).hist H.bath m (cost m)) :
    H.η * H.deltaA k ≤ ∑ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q, cost m := by
  rw [← area k hk]
  exact horizon_cost D k cost ready

/-- The same cyclic coding used by the finite phase orbit. -/
def code (b : β) : ZMod (Fintype.card β + 1) := (Fintype.equivFin β b).val

omit [DecidableEq β] in
theorem code_inj : Function.Injective (code (β := β)) := by
  intro b c h
  have e := congrArg ZMod.val h
  simp only [code,ZMod.val_cast_of_lt (Nat.lt_succ_of_lt (Fin.isLt _))] at e
  exact (Fintype.equivFin β).injective (Fin.ext e)

omit [DecidableEq β] in
theorem code_tone (b : β) : ZMod.stdAddChar (code b) = frequency b := by
  let a := (Fintype.equivFin β b).val
  have e := ZMod.stdAddChar_coe (N := Fintype.card β + 1) (a : ℤ)
  push_cast at e
  rw [frequency,← Complex.exp_nat_mul]
  unfold code
  rw [e]
  congr 1
  unfold a
  push_cast
  ring

omit [DecidableEq β] in
theorem canonical (m : ℕ) (μ : ProbDist (ZMod (Fintype.card β + 1))) (M : Matrix ι ι ℂ) :
    reduced (code ∘ G.blk m) μ 1 M =
      average (fun i => frequency (G.blk m i)) (Fintype.card β + 1) M := by
  rw [effective_average]
  have e : tone (code ∘ G.blk m) 1 = fun i => frequency (G.blk m i) := by
    funext i
    rw [tone,one_smul,Function.comp_apply,code_tone]
  rw [e]

theorem same_labels (m t : ℕ)
    (matchesCut : ∀ M, reduced v μ t M = pinch (G.blk m) M) :
    shannonEntropy (blockDist (G.blk m) (G.pre m)) =
      shannonEntropy (blockDist (fun i => t • v i) (G.pre m)) := by
  rw [blockDist_eq_pushDist,blockDist_eq_pushDist]
  have e := (identifies v μ t (G.blk m)).mp matchesCut
  have aux {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]
      (f : ι → A) (g : ι → Y) (h : ∀ i j, g i = g j → f i = f j) :
      shannonEntropy (pushDist f (diagDist (G.pre m))) ≤
        shannonEntropy (pushDist g (diagDist (G.pre m))) := by
    have a := (RecordRecovery.entropy_iff (diagDist (G.pre m)) f g).mpr
      (fun i j _ _ => h i j)
    have b := shannonEntropy_push_le Prod.fst
      (pushDist (fun i => (f i,g i)) (diagDist (G.pre m)))
    rw [pushDist_pushDist] at b
    exact b.trans a
  exact le_antisymm (aux _ _ fun i j => (e i j).mp) (aux _ _ fun i j => (e i j).mpr)

theorem minimum (B : ThermalBath) (m : ℕ) (cost : ℝ) :
    Allowed G B m cost ↔ shannonEntropy (blockDist (G.blk m) (G.pre m)) ≤ cost := by
  constructor
  · rintro ⟨N,inst,v,t,μ,Q,h,paid,budget⟩
    rw [same_labels v μ G m t h]
    exact (deficit μ _ B paid).trans budget
  · intro h
    let N := Fintype.card β + 1
    let v := code ∘ G.blk m
    let μ : ProbDist (ZMod N) := ProbDist.uniform
    have matchCut : ∀ M, reduced v μ 1 M = pinch (G.blk m) M := by
      apply (identifies v μ 1 (G.blk m)).mpr
      intro i j
      simp only [one_smul,v,Function.comp_apply,code_inj.eq_iff]
    rw [same_labels v μ G m 1 matchCut] at h
    refine ⟨N,inferInstance,v,1,μ,B.kT * cost,matchCut,?_,?_⟩
    · exact (mixed_price _ _ _).mpr (mul_le_mul_of_nonneg_left h B.kT_pos.le)
    · rw [mul_div_cancel_left₀ _ B.kT_pos.ne']
      simp [μ,shannonEntropy_uniform,ZMod.card]

/-- The state recurrence uses only a controlled translation and a trace
after the supplied unitary. A fresh pointer is used at each step. -/
def track (input : ℕ → ProbDist (ZMod (Fintype.card β + 1))) : ℕ → Matrix ι ι ℂ
  | 0 => G.ρ₀.mat
  | m+1 => reduced (code ∘ G.blk m) (input m) 1 (unitaryConj (G.U m) (track input m))

omit [DecidableEq β] in
theorem track_orbit (input : ℕ → ProbDist (ZMod (Fintype.card β + 1))) (m : ℕ) :
    track G input m = orbit G m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [track,canonical,ih]
    rfl

theorem mixed_state (t : ℕ) (ρ : DensityMatrix ι) :
    margM (joint v ProbDist.uniform t ρ) = classicalState ProbDist.uniform := by
  apply DensityMatrix.ext
  ext a b
  by_cases e : a = b
  · subst b
    rw [← (margM (joint v ProbDist.uniform t ρ)).diag_eq_ofReal]
    change ((partialTraceLeft _ a a).re : ℂ) = _
    rw [uniform_blind]
    simp [classicalState]
  · change partialTraceLeft _ a b = _
    simp [partialTraceLeft_apply,joint,shift,classicalState,e]

def tracked (input : ℕ → ProbDist (ZMod (Fintype.card β + 1))) (m : ℕ) :
    DensityMatrix ι where
  mat := track G input m
  posSemidef := by rw [track_orbit,orbit_eq]; exact (G.state m).posSemidef
  trace_eq_one := by rw [track_orbit,orbit_eq]; exact (G.state m).trace_eq_one

def PointerInput (D : Reading H) :=
  ∀ k, ℕ → ProbDist (ZMod (Fintype.card (D.cut.pencil k).β + 1))

def pointerGain (D : Reading H) (input : PointerInput D) (k : Fin d → ℝ) :=
  let G := (D.quantum.quantum k).hist
  vonNeumannEntropy (tracked G (input k) (D.cut.pencil k).q) -
    vonNeumannEntropy (tracked G (input k) (D.cut.pencil k).p)

theorem pointer_eq (D : Reading H) (input : PointerInput D) (k : Fin d → ℝ) :
    pointerGain D input k = entropy D k := by
  let G := (D.quantum.quantum k).hist
  have e (m : ℕ) : tracked G (input k) m = density G m :=
    DensityMatrix.ext (track_orbit G (input k) m)
  change vonNeumannEntropy (tracked G _ _) - vonNeumannEntropy (tracked G _ _) = _
  rw [e,e]
  rfl

theorem pointer_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (input : ∀ x, PointerInput (R x)) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k → pointerGain (R x) (input x) k =
        (ms.measurer x).η * (ms.measurer x).deltaA k := by
  rw [field R E hd]
  simp only [pointer_eq,AreaLaw]

#print axioms bounds
#print axioms funds
#print axioms supply
#print axioms noGap
#print axioms flux
#print axioms capacity
#print axioms depth_bound
#print axioms balance
#print axioms ceiling
#print axioms rigidity
#print axioms ledgers
#print axioms field
#print axioms field_gaps
#print axioms separate
#print axioms retained
#print axioms threshold_reset
#print axioms repeated
#print axioms returns
#print axioms reduce_eq
#print axioms pointer_law
#print axioms uniform_blind
#print axioms offset_prob
#print axioms joint_label
#print axioms offset_law
#print axioms erase_price
#print axioms mixed_price
#print axioms blank_price
#print axioms mode
#print axioms period
#print axioms effective_average
#print axioms recurrence
#print axioms identifies
#print axioms deficit
#print axioms charge
#print axioms stretch
#print axioms horizon_cost
#print axioms area_cost
#print axioms code_inj
#print axioms code_tone
#print axioms canonical
#print axioms same_labels
#print axioms minimum
#print axioms track_orbit
#print axioms mixed_state
#print axioms pointer_eq
#print axioms pointer_field
end
end SpineCutBudget.Orbit
