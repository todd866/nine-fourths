import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import SpineCompact
import Unification.RegistrationHeat.ContactRecovery
import Unification.RegistrationHeat.ContactGeometry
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

/-! ### Reusing one cyclic register through intervening unitaries -/

/-- A block sum at a fixed relative displacement. At zero this is the
system marginal. Nonzero displacements track the coherence still in the pair. -/
def lag (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (z : ZMod N) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ b, R (i,b+z) (j,b)

omit [Fintype ι] [DecidableEq ι] in
theorem lag_zero (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) :
    lag R 0 = partialTraceRight R := by
  ext i j
  simp [lag,partialTraceRight_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem lag_move (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (z : ZMod N) (i j : ι) :
    lag (R.submatrix (shift v 1).symm (shift v 1).symm) z i j =
      lag R (z + v j - v i) i j := by
  unfold lag
  simp only [of_apply,submatrix_apply,shift,Equiv.coe_fn_symm_mk,one_smul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight (v j))
    (fun b => R (i,b+(z+v j-v i)) (j,b)))
  apply Finset.sum_congr rfl
  intro b _
  change R (i,b+z-v i) (j,b-v j) = R (i,b-v j+(z+v j-v i)) (j,b-v j)
  rw [show b-v j+(z+v j-v i) = b+z-v i by abel]

theorem local_entry (U : Matrix ι ι ℂ) (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ)
    (a b : ZMod N) (i j : ι) :
    unitaryConj (U ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) R (i,a) (j,b) =
      ∑ l, (∑ h, U i h * R (h,a) (l,b)) * Uᴴ l j := by
  simp [unitaryConj,conjTranspose_kronecker,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Matrix.one_apply]

theorem lag_local (U : Matrix ι ι ℂ) (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ)
    (z : ZMod N) :
    lag (unitaryConj (U ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) R) z =
      unitaryConj U (lag R z) := by
  ext i j
  simp only [lag,of_apply,local_entry]
  rw [Finset.sum_comm]
  simp only [unitaryConj,Matrix.mul_apply,← Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

def moved (ρ : DensityMatrix (ι × ZMod N)) : DensityMatrix (ι × ZMod N) where
  mat := ρ.mat.submatrix (shift v 1).symm (shift v 1).symm
  posSemidef := ρ.posSemidef.submatrix _
  trace_eq_one := by
    change (∑ p, ρ.mat ((shift v 1).symm p) ((shift v 1).symm p)) = 1
    rw [Equiv.sum_comp (shift v 1).symm (fun p => ρ.mat p p)]
    exact ρ.trace_eq_one

omit [Fintype β] [DecidableEq β] in
theorem extended (m : ℕ) :
    let U := G.U m ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)
    Uᴴ * U = 1 := by
  simp only [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
    G.unitary m,Matrix.one_mul,one_kronecker_one]

variable (speed : ℕ → ι → ZMod N)

def stored : ℕ → DensityMatrix (ι × ZMod N)
  | 0 => joint (fun _ => 0) μ 0 G.ρ₀
  | m+1 => moved (speed m) (unitaryConjDensity (extended (N := N) G m) (stored m))

/-- Later displacements cannot undo a distinction at this step. -/
structure Safe (T : ℕ) (C : ℕ → Set (ZMod N)) : Prop where
  zero : ∀ m, 0 ∈ C m
  back : ∀ m, m < T → ∀ z ∈ C (m+1), ∀ i j,
    z + speed m j - speed m i ∈ C m
  unique : ∀ m, m < T → ∀ z ∈ C (m+1), ∀ i j,
    z + speed m j - speed m i = 0 ↔ z = 0 ∧ G.blk m i = G.blk m j

variable {T : ℕ} {C : ℕ → Set (ZMod N)}

omit [Fintype β] [DecidableEq β] in
theorem start_lag (z : ZMod N) :
    lag (stored μ G speed 0).mat z = if z = 0 then G.ρ₀.mat else 0 := by
  by_cases e : z = 0
  · subst z
    rw [lag_zero,ite_eq_left rfl]
    change reduced (fun _ => 0) μ 0 G.ρ₀.mat = _
    rw [reduce_eq]
    ext i j
    simp [pinch_apply]
  · ext i j
    simp [lag,stored,joint,shift,classicalState,e]

theorem stored_lag (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T)
    (z : ZMod N) (hz : z ∈ C m) :
    lag (stored μ G speed m).mat z = if z = 0 then (G.state m).mat else 0 := by
  induction m generalizing z with
  | zero => exact start_lag μ G speed z
  | succ m ih =>
    ext i j
    rw [stored]
    simp only [moved,unitaryConjDensity]
    rw [lag_move,lag_local,ih (Nat.le_of_succ_le hm) _ (safe.back m hm z hz i j)]
    simp only [safe.unique m hm z hz i j]
    by_cases h : z = 0
    · by_cases s : G.blk m i = G.blk m j <;>
        simp [h,s,QuantumHistory.state_succ,pinchDensity_mat,pinch_apply,QuantumHistory.pre,
          unitaryConjDensity,unitaryConj]
    · simp [h,unitaryConj]

theorem reuse (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    margL (stored μ G speed m) = G.state m := by
  apply DensityMatrix.ext
  have e := stored_lag μ G speed safe hm 0 (safe.zero m)
  rwa [lag_zero,ite_eq_left rfl] at e

/-- Only the number of distinct labels used in the step enters the radix. -/
def radix (m : ℕ) := Fintype.card (Set.range (G.blk m))

def digit (m : ℕ) (i : ι) : Fin (radix G m) :=
  Fintype.equivFin (Set.range (G.blk m)) ⟨G.blk m i,i,rfl⟩

def places (m : ℕ) := ∏ l ∈ Finset.range m, radix G l

def stride (N : ℕ) (m : ℕ) (i : ι) : ZMod N :=
  ↑(places G m * (digit G m i).val)

def future (N : ℕ) (m : ℕ) : Set (ZMod N) := {z | (places G m : ZMod N) ∣ z}

section Digits
omit [Fintype β] [NeZero N]

theorem places_succ (m : ℕ) : places G (m+1) = places G m * radix G m :=
  Finset.prod_range_succ _ _

theorem places_dvd {m : ℕ} (h : m ≤ T) : places G m ∣ places G T :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

theorem places_pos (m : ℕ) : 0 < places G m := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (diagDist G.ρ₀).card_pos
  exact Finset.prod_pos fun l _ => lt_of_le_of_lt (Nat.zero_le _) (digit G l i).isLt

theorem digit_eq (m : ℕ) (i j : ι) :
    digit G m i = digit G m j ↔ G.blk m i = G.blk m j := by
  constructor
  · intro h
    exact congrArg Subtype.val ((Fintype.equivFin (Set.range (G.blk m))).injective h)
  · intro h
    exact congrArg (Fintype.equivFin (Set.range (G.blk m))) (Subtype.ext h)

theorem low_digit (size : places G T ∣ N) {m : ℕ} (hm : m < T)
    {z : ZMod N} (hz : z ∈ future G N (m+1)) (i j : ι)
    (e : z + stride G N m j - stride G N m i = 0) : G.blk m i = G.blk m j := by
  have : NeZero (places G (m+1)) := ⟨(places_pos G _).ne'⟩
  let f := ZMod.castHom ((places_dvd G hm).trans size) (ZMod (places G (m+1)))
  obtain ⟨a,rfl⟩ := hz
  have h := congrArg f (sub_eq_zero.mp e)
  rw [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add,stride,stride,
    map_natCast,map_natCast] at h
  have b (x : ι) : places G m * (digit G m x).val < places G (m+1) := by
    rw [places_succ]
    exact Nat.mul_lt_mul_of_pos_left (digit G m x).isLt (places_pos G m)
  have he := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (b j),ZMod.val_cast_of_lt (b i)] at he
  exact (digit_eq G m i j).mp (Fin.ext (Nat.eq_of_mul_eq_mul_left (places_pos G m) he.symm))

theorem safe_schedule (size : places G T ∣ N) :
    Safe G (stride G N) T (future G N) := by
  constructor
  · intro m
    exact dvd_zero _
  · intro m _ z hz i j
    have d : (places G m : ZMod N) ∣ z :=
      dvd_trans (by rw [places_succ,Nat.cast_mul]; exact dvd_mul_right _ _ :
        (places G m : ZMod N) ∣ ↑(places G (m+1))) hz
    unfold future stride
    simp only [Set.mem_ofPred_eq,Nat.cast_mul]
    exact dvd_sub (dvd_add d (dvd_mul_right _ _)) (dvd_mul_right _ _)
  · intro m hm z hz i j
    constructor
    · intro h
      have e := low_digit G size hm hz i j h
      refine ⟨?_,e⟩
      simpa [stride,(digit_eq G m i j).mpr e] using h
    · rintro ⟨rfl,e⟩
      simp [stride,(digit_eq G m i j).mpr e]

end Digits

theorem single_ring (size : places G T ∣ N) {m : ℕ} (hm : m ≤ T) :
    (margL (stored μ G (stride G N) m)).mat = orbit G m := by
  rw [reuse μ G _ (safe_schedule G size) hm,orbit_eq]

omit [NeZero N] [Fintype β] [DecidableEq β] in
/-- At every digit, the register retains the earlier distinction against
any differences in later displacements allowed by the schedule. -/
theorem distinguish (safe : Safe G speed T C) (a b : ℕ → ι) {m : ℕ} (hm : m ≤ T) :
    let z := ∑ l ∈ Finset.Ico m T, (speed l (b l) - speed l (a l))
    z ∈ C m ∧ (z = 0 ↔ ∀ l ∈ Finset.Ico m T, G.blk l (a l) = G.blk l (b l)) := by
  induction hm using Nat.decreasingInduction with
  | self => simp [safe.zero]
  | of_succ m h ih =>
    dsimp only at ih ⊢
    have diff : Finset.Ico m T = insert m (Finset.Ico (m+1) T) := by
      ext l
      simp only [Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [diff,Finset.sum_insert (by simp),add_comm,← add_sub_assoc]
    rw [← diff]
    refine ⟨safe.back m h _ ih.1 _ _,?_⟩
    rw [safe.unique m h _ ih.1,ih.2]
    simp only [Finset.mem_Ico]
    constructor
    · rintro ⟨tail,head⟩ l hl
      by_cases e : l = m
      · exact e.symm ▸ head
      · exact tail l (by omega)
    · intro all
      exact ⟨fun l hl => all l (by omega),all m (by omega)⟩

omit [Fintype β] in
/-- The bound covers all combinations of step labels, even if a particular
input state assigns some combinations zero probability. -/
theorem address_bound (safe : Safe G speed T C) : places G T ≤ N := by
  let W := (l : Fin T) → Set.range (G.blk l.val)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (diagDist G.ρ₀).card_pos
  let pick (w : W) (l : ℕ) := if h : l < T then (w ⟨l,h⟩).property.choose else i
  have digit_read (w : W) (l : Fin T) : G.blk l.val (pick w l.val) = (w l).val := by
    simp only [pick,dite_eq_left l.isLt]
    exact (w l).property.choose_spec
  let pos (w : W) := ∑ l ∈ Finset.Ico 0 T, speed l (pick w l)
  have inj : Function.Injective pos := by
    intro a b eq
    have e := (distinguish G speed safe (pick a) (pick b) (Nat.zero_le T)).2.mp
      (by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr eq.symm)
    funext l
    exact Subtype.ext ((digit_read a l).symm.trans
      ((e l.val (Finset.mem_Ico.mpr ⟨Nat.zero_le _,l.isLt⟩)).trans (digit_read b l)))
  have count := Fintype.card_le_of_injective pos inj
  rw [ZMod.card] at count
  rw [places,← Fin.prod_univ_eq_prod_range]
  simpa only [W,Fintype.card_pi,radix] using count

omit [Fintype β] in
theorem minimum_ring (T : ℕ) :
    (∃ (speed : ℕ → ι → ZMod (places G T)), ∃ C, Safe G speed T C) ∧
      ∀ (N : ℕ) [NeZero N] (speed : ℕ → ι → ZMod N), ∀ C, Safe G speed T C → places G T ≤ N :=
  ⟨⟨_,_,safe_schedule G (dvd_refl _)⟩,fun _ _ speed _ h => address_bound G speed h⟩

theorem sector_step (m : ℕ) :
    vonNeumannEntropy (G.state (m+1)) - vonNeumannEntropy (G.state m) ≤
      Real.log (radix G m) := by
  have e : G.state (m+1) = pinchDensity (digit G m) (G.pre m) := by
    apply DensityMatrix.ext
    rw [G.state_succ,pinchDensity_mat,pinchDensity_mat]
    ext i j
    simp only [pinch_apply,digit_eq]
  rw [e,← G.entropy_pre m]
  apply (vonNeumann_pinch_sub_le _ _).trans
  simpa only [Fintype.card_fin] using
    shannonEntropy_le_log_card (blockDist (digit G m) (G.pre m))

/-- Simultaneous translation of both pointer indices. -/
def Homogeneous (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) :=
  ∀ i j a b (c : ZMod N), R (i,a-c) (j,b-c) = R (i,a) (j,b)

theorem local_symmetry (U : Matrix ι ι ℂ) (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ)
    (h : Homogeneous R) :
    Homogeneous (unitaryConj (U ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) R) := by
  intro i j a b c
  unfold Homogeneous at h
  simp only [local_entry,h]

omit [Fintype β] [DecidableEq β] in
theorem symmetry (m : ℕ) :
    Homogeneous (stored ProbDist.uniform G speed m).mat := by
  induction m with
  | zero =>
    intro i j a b c
    simp [stored,joint,shift,classicalState,ProbDist.uniform,Matrix.diagonal_apply]
  | succ m ih =>
    intro i j a b c
    rw [stored]
    simp only [moved,unitaryConjDensity,submatrix_apply,shift,Equiv.coe_fn_symm_mk,one_smul]
    rw [sub_right_comm a c,sub_right_comm b c]
    exact local_symmetry (G.U m) _ ih _ _ _ _ _

theorem untouched (U : Matrix ι ι ℂ) (unit : Uᴴ * U = 1)
    (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) :
    partialTraceLeft (unitaryConj (U ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) R) =
      partialTraceLeft R := by
  ext a b
  have e := unitaryConj_trace unit (Matrix.of fun i j => R (i,a) (j,b))
  simp only [Matrix.trace,Matrix.diag_apply,unitaryConj,Matrix.mul_apply,of_apply] at e
  simp only [partialTraceLeft_apply,local_entry]
  exact e

omit [Fintype β] [DecidableEq β] in
/-- Even after many interactions the uniform register alone has no
dependence on the system input. The system can still dephase. -/
theorem blind_register (m : ℕ) :
    margM (stored ProbDist.uniform G speed m) = classicalState ProbDist.uniform := by
  induction m with
  | zero => exact mixed_state (fun _ => 0) 0 G.ρ₀
  | succ m ih =>
    rw [← ih]
    apply DensityMatrix.ext
    let R := (stored ProbDist.uniform G speed m).mat
    let U := G.U m ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)
    change partialTraceLeft ((unitaryConj U R).submatrix (shift (speed m) 1).symm
      (shift (speed m) 1).symm) = partialTraceLeft R
    refine Eq.trans ?_ (untouched _ (G.unitary m) R)
    ext a b
    have e : Homogeneous (unitaryConj U R) := local_symmetry _ _ (symmetry G speed m)
    unfold Homogeneous at e
    simp only [partialTraceLeft_apply,submatrix_apply,shift,Equiv.coe_fn_symm_mk,one_smul,e]
    rfl

/-- At the minimum schedule size the system follows the whole reduced
history even though the register has a constant marginal. -/
theorem hidden_history (T : ℕ) :
    let N := places G T
    letI : NeZero N := ⟨(places_pos G T).ne'⟩
    ∀ m ≤ T,
      let ρ := stored ProbDist.uniform G (stride G N) m
      (margL ρ).mat = orbit G m ∧ margM ρ = classicalState ProbDist.uniform := by
  intro N m hm
  have : NeZero N := ⟨(places_pos G T).ne'⟩
  exact ⟨single_ring _ G (dvd_refl _) hm,blind_register G _ m⟩

theorem sector_window {a b : ℕ} (h : a ≤ b) :
    vonNeumannEntropy (G.state b) - vonNeumannEntropy (G.state a) ≤
      Real.log (places G b) - Real.log (places G a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    have p : 0 < (places G b : ℝ) := Nat.cast_pos.mpr (places_pos G b)
    have r : 0 < (radix G b : ℝ) := by
      have h := places_pos G (b+1)
      rw [places_succ] at h
      exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left h)
    rw [places_succ,Nat.cast_mul,Real.log_mul p.ne' r.ne']
    linarith [sector_step G b]

def ringGain (D : Reading H) (k : Fin d → ℝ) :=
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  letI : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  let f := stored ProbDist.uniform G (stride G (places G T))
  vonNeumannEntropy (margL (f T)) - vonNeumannEntropy (margL (f (D.cut.pencil k).p))

theorem ring_eq (D : Reading H) (k : Fin d → ℝ) : ringGain D k = entropy D k := by
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  have : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  have eq (m : ℕ) (hm : m ≤ T) :
      margL (stored ProbDist.uniform G (stride G (places G T)) m) = density G m :=
    DensityMatrix.ext ((hidden_history G T m hm).1)
  unfold ringGain
  dsimp only
  rw [eq T le_rfl,eq _ (D.cut.pencil k).hpq]
  rfl

theorem ring_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k → ringGain (R x) k = (ms.measurer x).η * (ms.measurer x).deltaA k := by
  rw [field R E hd]
  simp only [ring_eq,AreaLaw]

theorem area_capacity (D : Reading H) (area : AreaLaw D) (hk : IsNull k) :
    let G := (D.quantum.quantum k).hist
    H.η * H.deltaA k ≤ Real.log (places G (D.cut.pencil k).q) -
      Real.log (places G (D.cut.pencil k).p) := by
  rw [← area k hk]
  simp only [entropy,produced,density_eq]
  exact sector_window _ (D.cut.pencil k).hpq

theorem moved_entropy (ρ : DensityMatrix (ι × ZMod N)) :
    vonNeumannEntropy (moved v ρ) = vonNeumannEntropy ρ := by
  let σ := (shift v 1)⁻¹
  apply entropy_conj (U := σ.permMatrix ℂ)
  · rw [conjTranspose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]
  · rw [conjTranspose_permMatrix]
    unfold Equiv.Perm.permMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    rfl

omit [Fintype β] [DecidableEq β] in
theorem total_entropy (m : ℕ) :
    vonNeumannEntropy (stored μ G speed m) =
      vonNeumannEntropy G.ρ₀ + vonNeumannEntropy (classicalState μ) := by
  induction m with
  | zero =>
    rw [← entropy_kron]
    congr 1
    apply DensityMatrix.ext
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [stored,joint,shift,kronDensity]
  | succ m ih =>
    rw [stored,moved_entropy,← ih]
    exact entropy_conj (extended (N := N) G m) rfl

omit [Fintype β] [DecidableEq β] in
theorem accumulated (m : ℕ) :
    CutStationarity.mutualInfo (stored ProbDist.uniform G speed m) =
      vonNeumannEntropy (margL (stored ProbDist.uniform G speed m)) -
        vonNeumannEntropy G.ρ₀ := by
  rw [CutStationarity.mutualInfo,blind_register,total_entropy]
  ring

def correlations (D : Reading H) (k : Fin d → ℝ) (m : ℕ) :=
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  letI : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  CutStationarity.mutualInfo (stored ProbDist.uniform G (stride G (places G T)) m)

theorem correlations_eq (D : Reading H) (k : Fin d → ℝ) :
    correlations D k (D.cut.pencil k).q - correlations D k (D.cut.pencil k).p =
      ringGain D k := by
  simp only [correlations,accumulated,ringGain]
  ring

theorem correlation_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k →
        correlations (R x) k ((R x).cut.pencil k).q -
          correlations (R x) k ((R x).cut.pencil k).p =
        (ms.measurer x).η * (ms.measurer x).deltaA k := by
  simp only [correlations_eq]
  exact ring_field R E hd

/-- Correlations can only increase during the protected prefix.
This says nothing about monotonicity once the register wraps. -/
theorem monotone_prefix (safe : Safe G speed T C) {a b : ℕ} (ab : a ≤ b) (bt : b ≤ T) :
    CutStationarity.mutualInfo (stored ProbDist.uniform G speed a) ≤
      CutStationarity.mutualInfo (stored ProbDist.uniform G speed b) := by
  rw [accumulated,accumulated,reuse _ _ _ safe (ab.trans bt),reuse _ _ _ safe bt]
  exact sub_le_sub ((monotone_nat_of_le_succ (fun m => G.entropy_succ_ge m)) ab) le_rfl

/-! ### Reading the quantum history out of an initially blank register -/

def word (a : ℕ → ι) (m : ℕ) (l : Fin m) := G.blk l (a l)

def address (a : ℕ → ι) (m : ℕ) := ∑ l ∈ Finset.range m, speed l (a l)

omit [Fintype β] [DecidableEq β] [NeZero N] in
theorem address_iff (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) (a b : ℕ → ι) :
    address speed a m = address speed b m ↔ word G a m = word G b m := by
  have short : Safe G speed m C :=
    ⟨safe.zero,fun n h => safe.back n (h.trans_le hm),fun n h => safe.unique n (h.trans_le hm)⟩
  have e := (distinguish G speed short a b (Nat.zero_le m)).2
  rw [Nat.Ico_zero_eq_range,Finset.sum_sub_distrib,sub_eq_zero,eq_comm] at e
  rw [address,address,e]
  exact ⟨fun h => funext fun l => h l (Finset.mem_range.mpr l.isLt),
    fun h l hl => congrFun h ⟨l,Finset.mem_range.mp hl⟩⟩

omit [Fintype β] [DecidableEq β] in
theorem word_next (a : ℕ → ι) (m : ℕ) :
    word G a (m+1) = Fin.snoc (word G a m) (G.blk m (a m)) := by
  funext l
  refine Fin.lastCases ?_ (fun i => ?_) l
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem path_exists (m : ℕ) (w : Fin m → β) (pos : 0 < (G.seqDist m).prob w) :
    ∃ a : ℕ → ι, word G a m = w := by
  induction m with
  | zero =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (diagDist G.ρ₀).card_pos
    exact ⟨fun _ => i,Subsingleton.elim _ _⟩
  | succ m ih =>
    have prev := pos.trans_le (le_pushDist_prob Fin.init _ w)
    rw [G.seqDist_init] at prev
    obtain ⟨a,ha⟩ := ih _ prev
    have last := pos.trans_le (le_pushDist_prob (fun x : Fin (m+1) → β => x (Fin.last m)) _ w)
    rw [G.seqDist_last,blockDist_eq_pushDist,pushDist_prob] at last
    obtain ⟨i,hi,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero last.ne'
    let b := Function.update a m i
    have eq : word G b m = Fin.init w := by
      rw [← ha]
      funext l
      simp [word,b,l.isLt.ne]
    refine ⟨b,?_⟩
    rw [word_next,eq,show b m = i by simp [b],(Finset.mem_filter.mp hi).2,Fin.snoc_init_self]

def slice (R : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (a b : ZMod N) :=
  Matrix.of fun i j => R (i,a) (j,b)

omit [Fintype β] [DecidableEq β] in
theorem slice_step (m : ℕ) (a b : ZMod N) (i j : ι) :
    slice (stored μ G speed (m+1)).mat a b i j =
      unitaryConj (G.U m) (slice (stored μ G speed m).mat (a-speed m i) (b-speed m j)) i j := by
  rw [stored]
  simp only [slice,of_apply,moved,unitaryConjDensity,submatrix_apply,shift,
    Equiv.coe_fn_symm_mk,one_smul,local_entry]
  simp only [unitaryConj,Matrix.mul_apply,of_apply]

theorem branch_entry (m : ℕ) (a : ℕ → ι) (i j : ι) :
    G.branchOp (m+1) (word G a (m+1)) i j =
      if G.blk m i = G.blk m (a m) ∧ G.blk m j = G.blk m (a m) then
        unitaryConj (G.U m) (G.branchOp m (word G a m)) i j else 0 := by
  rw [word_next,← G.stepKraus_branchOp]
  simp only [QuantumHistory.stepKraus,conjTranspose_mul,blockProj_conjTranspose]
  have assoc (P U R : Matrix ι ι ℂ) :
      P * U * R * (Uᴴ * P) = P * (U * R * Uᴴ) * P := by simp only [Matrix.mul_assoc]
  rw [assoc]
  unfold blockProj
  rw [mul_diagonal,diagonal_mul]
  simp [unitaryConj,ite_and]
  split_ifs <;> rfl

theorem blank_slice (safe : Safe G speed T C) (a : ℕ → ι) {m : ℕ} (hm : m ≤ T)
    (x y : ZMod N) (hx : x ∈ C m) (hy : y ∈ C m) :
    slice (stored (ProbDist.pointMass 0) G speed m).mat
      (address speed a m + x) (address speed a m + y) =
      if x = 0 ∧ y = 0 then G.branchOp m (word G a m) else 0 := by
  induction m generalizing x y with
  | zero =>
    ext i j
    by_cases h : x = y
    · subst y
      simp [slice,stored,joint,shift,address,classicalState,ProbDist.pointMass,
        QuantumHistory.branchOp,QuantumHistory.seqOp]
      split <;> simp
    · have ne : ¬ (x = 0 ∧ y = 0) := fun e => h (e.1.trans e.2.symm)
      simp [slice,stored,joint,shift,address,classicalState,ne,h]
  | succ m ih =>
    ext i j
    have step (z : ZMod N) (r : ι) :
        address speed a (m+1) + z - speed m r =
          address speed a m + (z + speed m (a m) - speed m r) := by
      rw [address,Finset.sum_range_succ,address]
      abel
    rw [slice_step,step,step,ih (Nat.le_of_succ_le hm) _ _
      (safe.back _ hm x hx i (a m)) (safe.back _ hm y hy j (a m))]
    simp only [safe.unique _ hm x hx,safe.unique _ hm y hy]
    by_cases e : x = 0 ∧ y = 0
    · simp [e.1,e.2,branch_entry]
      split <;> simp [unitaryConj]
    · have ne : ¬ ((x = 0 ∧ G.blk m i = G.blk m (a m)) ∧
          y = 0 ∧ G.blk m j = G.blk m (a m)) := fun h => e ⟨h.1.1,h.2.1⟩
      simp [e,ne,unitaryConj]

def reading (m : ℕ) := diagDist (margM (stored (ProbDist.pointMass 0) G speed m))

theorem read_path (safe : Safe G speed T C) (a : ℕ → ι) {m : ℕ} (hm : m ≤ T) :
    (reading G speed m).prob (address speed a m) = (G.seqDist m).prob (word G a m) := by
  have e := blank_slice G speed safe a hm 0 0 (safe.zero m) (safe.zero m)
  simp at e
  have h := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) e
  simp only [G.branchOp_trace,Complex.ofReal_re] at h
  change (partialTraceLeft _ _ _).re = _
  rw [partialTraceLeft_apply]
  exact h

def encode (m : ℕ) (w : Fin m → β) : ZMod N :=
  if h : 0 < (G.seqDist m).prob w then address speed (path_exists G m w h).choose m else 0

omit [NeZero N] in
theorem encoded_inj (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    Set.InjOn (encode G speed m) {w | 0 < (G.seqDist m).prob w} := by
  intro u hu v hv e
  change 0 < (G.seqDist m).prob u at hu
  change 0 < (G.seqDist m).prob v at hv
  rw [encode,encode,dite_eq_left hu,dite_eq_left hv,address_iff G speed safe hm] at e
  exact (path_exists G m u hu).choose_spec.symm.trans
    (e.trans (path_exists G m v hv).choose_spec)

theorem read_law (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    reading G speed m = pushDist (encode G speed m) (G.seqDist m) := by
  have le (z : ZMod N) : (pushDist (encode G speed m) (G.seqDist m)).prob z ≤
      (reading G speed m).prob z := by
    by_cases h : 0 < (pushDist (encode G speed m) (G.seqDist m)).prob z
    · rw [pushDist_prob] at h ⊢
      obtain ⟨w,mem,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      have pos := lt_of_le_of_ne (G.seqDist m |>.nonneg w) (Ne.symm ne)
      rw [Finset.sum_eq_single_of_mem w mem]
      · rw [← (Finset.mem_filter.mp mem).2,encode,dite_eq_left pos,read_path G speed safe _ hm,
          (path_exists G m w pos).choose_spec]
      · intro u hu diff
        by_contra nz
        exact diff (encoded_inj G speed safe hm
          (lt_of_le_of_ne ((G.seqDist m).nonneg u) (Ne.symm nz)) pos
          ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp mem).2.symm))
    · exact (le_of_not_gt h).trans ((reading G speed m).nonneg z)
  ext z
  exact ((Finset.sum_eq_sum_iff_of_le (fun z _ => le z)).mp
    (by rw [ProbDist.sum_eq_one,ProbDist.sum_eq_one]) z (Finset.mem_univ _)).symm

theorem read_entropy (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    shannonEntropy (reading G speed m) = shannonEntropy (G.seqDist m) := by
  rw [read_law G speed safe hm]
  exact (shannonEntropy_push_eq_iff_injOn _ _).mpr (encoded_inj G speed safe hm)

/-- The earlier endpoint is a function of the completed word. -/
def truncate {a b : ℕ} (h : a ≤ b) (w : Fin b → β) : Fin a → β := fun l => w (Fin.castLE h l)

theorem truncate_law {a b : ℕ} (h : a ≤ b) :
    pushDist (truncate (β := β) h) (G.seqDist b) = G.seqDist a := by
  induction b,h using Nat.le_induction with
  | base =>
    exact pushDist_id' (G.seqDist a)
  | succ b ab ih =>
    rw [← ih,← G.seqDist_init b,pushDist_pushDist]
    rfl

def snapshot {a b : ℕ} (h : a ≤ b) (w : Fin b → β) :=
  encode G speed a (truncate h w)

theorem snapshot_law (safe : Safe G speed T C) {a b : ℕ} (h : a ≤ b) (bt : b ≤ T) :
    pushDist (snapshot G speed h) (G.seqDist b) = reading G speed a := by
  rw [read_law G speed safe (h.trans bt),← truncate_law G h,pushDist_pushDist]
  rfl

/-- A classical copy of the earlier address survives while the later
address is cleared. The physical unitary evolution need not run backwards. -/
def ClearAddress (B : ThermalBath) {a b : ℕ} (h : a ≤ b) (Q : ℝ) :=
  RecordRecovery.ClearGiven B (G.seqDist b) (encode G speed b) (snapshot G speed h) 0 Q

theorem clear_address (safe : Safe G speed T C) (B : ThermalBath)
    {a b : ℕ} (h : a ≤ b) (bt : b ≤ T) (Q : ℝ) :
    ClearAddress G speed B h Q ↔
      B.kT * (shannonEntropy (reading G speed b) - shannonEntropy (reading G speed a)) ≤ Q := by
  rw [ClearAddress,RecordRecovery.clear_given_iff,snapshot_law G speed safe h bt,
    read_entropy G speed safe bt]
  have inj : Set.InjOn (fun w => (encode G speed b w,snapshot G speed h w))
      {w | 0 < (G.seqDist b).prob w} :=
    fun _ hi _ hj e => encoded_inj G speed safe bt hi hj (congrArg Prod.fst e)
  rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr inj]

def recorded (D : Reading H) (k : Fin d → ℝ) :=
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  letI : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  let out := reading G (stride G (places G T))
  shannonEntropy (out T) - shannonEntropy (out (D.cut.pencil k).p)

theorem recorded_eq (D : Reading H) (k : Fin d → ℝ) :
    recorded D k =
      ∑ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q,
        condEntropy ((D.quantum.quantum k).hist.seqJoint m) := by
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  have : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  have safe := safe_schedule G (dvd_refl (places G T))
  unfold recorded
  dsimp only
  rw [read_entropy G _ safe le_rfl,read_entropy G _ safe (D.cut.pencil k).hpq]
  exact (G.entropy_stretch_le (D.cut.pencil k).hpq).2.symm

theorem read_bounds (D : Reading H) (hk : IsNull k) :
    ringGain D k ≤ recorded D k ∧ recorded D k ≤ Real.log 2 * D.loss.bits k := by
  rw [ring_eq,recorded_eq]
  constructor
  · simp only [entropy,produced,density_eq]
    exact ((D.quantum.quantum k).hist.entropy_stretch_le (D.cut.pencil k).hpq).1
  · rw [← D.cut.labels_are_lost k hk,D.quantum.condInfo_eq hk]
    let Q := D.quantum.quantum k
    exact Finset.sum_le_sum fun m _ => Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u m

def PencilClear (D : Reading H) (k : Fin d → ℝ) (Q : ℝ) :=
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  have : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  ClearAddress G (stride G (places G T)) H.bath (D.cut.pencil k).hpq Q

theorem price_iff (D : Reading H) (k : Fin d → ℝ) (Q : ℝ) :
    PencilClear D k Q ↔ H.bath.kT * recorded D k ≤ Q := by
  let G := (D.quantum.quantum k).hist
  let T := (D.cut.pencil k).q
  have : NeZero (places G T) := ⟨(places_pos G T).ne'⟩
  exact clear_address G _ (safe_schedule G (dvd_refl (places G T)))
    H.bath (D.cut.pencil k).hpq le_rfl Q

theorem affordable (D : Reading H) (hk : IsNull k) : PencilClear D k (H.deltaQ k) := by
  rw [price_iff]
  exact (le_div_iff₀' H.bath.kT_pos).mp ((read_bounds D hk).2.trans (bounds D hk).2)

/-- Saturation can be tested using only reset budgets for the two addresses. -/
def TightRead (D : Reading H) :=
  ∀ k, IsNull k → ∀ Q, PencilClear D k Q ↔ H.deltaQ k ≤ Q

theorem tight_read_iff (D : Reading H) :
    TightRead D ↔ ∀ k, IsNull k → H.deltaQ k = H.bath.kT * recorded D k := by
  constructor
  · intro test k hk
    exact le_antisymm ((test k hk _).mp ((price_iff D k _).mpr le_rfl))
      ((price_iff D k _).mp (affordable D hk))
  · intro h k hk Q
    rw [price_iff,h k hk]

theorem tight_of_exact (D : Reading H) (E : NoGap D) : TightRead D := by
  rw [tight_read_iff]
  intro k hk
  obtain ⟨a,b⟩ := read_bounds D hk
  rw [ring_eq] at a
  rw [flux D E hk,le_antisymm a (b.trans_eq (E k hk).1.symm)]

def ReadArea (D : Reading H) := ∀ k, IsNull k → recorded D k = H.η * H.deltaA k

theorem read_balance (D : Reading H) (r : TightRead D) :
    LedgerBalances H ↔ ReadArea D := by
  unfold LedgerBalances ReadArea
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [(tight_read_iff D).mp r u hu,bath_kT,mul_assoc,mul_right_inj' (temperature_pos H).ne']

theorem read_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (tight : ∀ x, TightRead (R x)) (hd : 3 ≤ d) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x, ReadArea (R x) := by
  rw [← einstein_iff_canonical_landauer_ledgers_balance hd r ms]
  refine forall_congr' fun x => ?_
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT,Chain.horizonBath_kT,ms.measurer_temperature_eq_TU x]),
    read_balance (R x) (tight x)]

/-- The existing cut memory can decode every supported earlier outcome
word at the steps where conditional information is charged. -/
def DecodesAt {M : Type} [Fintype M] [DecidableEq M] {B : ThermalBath}
    (Q : QuantumCutRecord B ι β M) (m : ℕ) :=
  ∃ read : M → Fin m → β, ∀ z : M × (Fin (m+1) → β),
    0 < (Q.init.prod (Q.hist.seqDist (m+1))).prob z →
    read (cutMemAt Q.u m z.1 (Fin.init z.2)) = Fin.init z.2

theorem decoded_step {M : Type} [Fintype M] [DecidableEq M] {B : ThermalBath}
    (Q : QuantumCutRecord B ι β M) {m : ℕ} (dec : DecodesAt Q m) :
    condEntropy (Q.hist.seqJoint m) = condEntropy (Q.toHistory.joint m) := by
  obtain ⟨read,correct⟩ := dec
  apply le_antisymm (Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u m)
  have e : pushDist (fun z : M × β => (read z.1,z.2)) (Q.hist.recJoint Q.init Q.u m) =
      Q.hist.seqJoint m := by
    unfold QuantumHistory.recJoint QuantumHistory.seqJoint
    rw [pushDist_pushDist]
    let p := Q.init.prod (Q.hist.seqDist (m+1))
    have snd : pushDist Prod.snd p = Q.hist.seqDist (m+1) := sndDist_prod _ _
    refine Eq.trans ?_ (congrArg (pushDist (fun w : Fin (m+1) → β =>
      (Fin.init w,w (Fin.last m)))) snd)
    rw [pushDist_pushDist]
    exact pushDist_congr_support _ fun z hz => Prod.ext (correct z hz) rfl
  exact (condEntropy_le_push _ read).trans_eq (congrArg condEntropy e)

def Readable (D : Reading H) :=
  ∀ k, IsNull k → ∀ m ∈ Finset.Ico (D.cut.pencil k).p (D.cut.pencil k).q,
    DecodesAt (D.quantum.quantum k) m

theorem counted (D : Reading H) (dec : Readable D) (hk : IsNull k) :
    recorded D k = Real.log 2 * D.loss.bits k := by
  rw [recorded_eq,← D.cut.labels_are_lost k hk,D.quantum.condInfo_eq hk]
  exact Finset.sum_congr rfl fun m hm => decoded_step _ (dec k hk m hm)

theorem read_tight (D : Reading H) (dec : Readable D) (rev : D.loss.Reversible) :
    TightRead D := by
  rw [tight_read_iff]
  intro k hk
  rw [counted D dec hk,bath_kT]
  exact D.loss.heat_law rev k hk

/-- Classical update induced by the same controlled shifts. Off-range
labels are unreachable and contribute no displacement. -/
def advance (m : ℕ) (z : ZMod N) (b : β) :=
  if h : ∃ i, G.blk m i = b then z + speed m h.choose else z

omit [NeZero N] [Fintype β] in
theorem advance_step (safe : Safe G speed T C) {m : ℕ} (hm : m < T)
    (z : ZMod N) (i : ι) :
    advance G speed m z (G.blk m i) = z + speed m i := by
  have h : ∃ j, G.blk m j = G.blk m i := ⟨i,rfl⟩
  have e := (safe.unique m hm _ (safe.zero (m+1)) i h.choose).mpr
    ⟨rfl,h.choose_spec.symm⟩
  rw [zero_add,sub_eq_zero] at e
  rw [advance,dite_eq_left h,e]

omit [NeZero N] [Fintype β] in
theorem advance_path (safe : Safe G speed T C) (a : ℕ → ι) {m : ℕ} (hm : m ≤ T) :
    cutMemAt (advance G speed) m 0 (word G a m) = address speed a m := by
  induction m with
  | zero => simp [cutMemAt,address]
  | succ m ih =>
    rw [cutMemAt_succ,word_next,Fin.init_snoc,Fin.snoc_last,ih (Nat.le_of_succ_le hm),
      advance_step G speed safe hm,address,address,Finset.sum_range_succ]

variable (B : ThermalBath) (blank : β)

def register : QuantumCutRecord B ι β (ZMod N) where
  hist := G
  init := ProbDist.pointMass 0
  u := advance G speed
  slot := blank
  proc m := tightProcess B
    (G.recJoint (ProbDist.pointMass 0) (advance G speed) m)
    ((G.recLaw (ProbDist.pointMass 0) (advance G speed) (m+1)).prod (ProbDist.pointMass blank))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem register_law (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    (register G speed B blank).toHistory.record m = reading G speed m := by
  rw [QuantumCutRecord.toHistory_record,read_law G speed safe hm]
  let p := (ProbDist.pointMass (0 : ZMod N)).prod (G.seqDist m)
  have snd : pushDist Prod.snd p = G.seqDist m := sndDist_prod _ _
  refine Eq.trans ?_ (congrArg (pushDist (encode G speed m)) snd)
  rw [pushDist_pushDist]
  change pushDist (fun z => cutMemAt (advance G speed) m z.1 z.2) p = _
  apply pushDist_congr_support
  rintro ⟨a,w⟩ pos
  have ha : a = 0 := by
    by_contra ne
    simp [p,ProbDist.prod,ProbDist.pointMass,ne] at pos
  subst a
  simp [p,ProbDist.prod,ProbDist.pointMass] at pos
  change cutMemAt _ _ _ w = encode G speed m w
  rw [encode,dite_eq_left pos,← advance_path G speed safe _ hm,
    (path_exists G m w pos).choose_spec]

theorem register_decodes (safe : Safe G speed T C) {m : ℕ} (hm : m ≤ T) :
    DecodesAt (register G speed B blank) m := by
  let read (z : ZMod N) :=
    if h : ∃ a : ℕ → ι, address speed a m = z then word G h.choose m else fun _ => blank
  refine ⟨read,?_⟩
  rintro ⟨x,w⟩ pos
  have hx : x = 0 := by
    by_contra ne
    simp [register,ProbDist.prod,ProbDist.pointMass,ne] at pos
  subst x
  simp [register,ProbDist.prod,ProbDist.pointMass] at pos
  have prev := pos.trans_le (le_pushDist_prob Fin.init _ w)
  rw [G.seqDist_init] at prev
  obtain ⟨a,ha⟩ := path_exists G m _ prev
  change read (cutMemAt (advance G speed) m 0 (Fin.init w)) = Fin.init w
  rw [← ha,advance_path G speed safe _ hm]
  have e : ∃ b : ℕ → ι, address speed b m = address speed a m := ⟨a,rfl⟩
  unfold read
  rw [dite_eq_left e]
  exact (address_iff G speed safe hm _ _).mp e.choose_spec

/-- With the specified tight endpoint process, writing the supported
prefix costs no exported heat. This does not reset a used register. -/
theorem write_heat (safe : Safe G speed T C) {m : ℕ} (hm : m < T) :
    ((register G speed B blank).proc m).heat = 0 := by
  let R := register G speed B blank
  have step := decoded_step R (register_decodes G speed B blank safe (Nat.le_of_lt hm))
  have chain := shannonEntropy_eq_add_condEntropy (R.toHistory.joint m)
  change shannonEntropy (R.toHistory.joint m) = shannonEntropy (R.toHistory.record m) + _ at chain
  rw [← step,register_law G speed B blank safe (Nat.le_of_lt hm),
    read_entropy G speed safe (Nat.le_of_lt hm)] at chain
  have next : shannonEntropy (R.toHistory.joint m) =
      shannonEntropy (R.toHistory.record (m+1)) := by
    rw [chain,register_law G speed B blank safe hm,read_entropy G speed safe hm]
    exact (G.seqDist_succ m).symm
  change B.kT * (shannonEntropy (R.toHistory.joint m) -
    shannonEntropy ((R.hist.recLaw R.init R.u (m+1)).prod (ProbDist.pointMass blank))) = 0
  rw [next,R.toHistory_record,shannonEntropy_prod,shannonEntropy_pointMass,add_zero,sub_self,mul_zero]

theorem charge_later (safe : Safe G speed T C) {a b : ℕ} (ab : a ≤ b) (bt : b ≤ T)
    (Q : ℝ) :
    ClearAddress G speed B ab Q ↔
      B.kT * (register G speed B blank).toHistory.condInfo a b ≤ Q := by
  rw [clear_address G speed safe B ab bt,read_entropy G speed safe bt,
    read_entropy G speed safe (ab.trans bt),← (G.entropy_stretch_le ab).2]
  have e : (∑ m ∈ Finset.Ico a b, condEntropy (G.seqJoint m)) =
      (register G speed B blank).toHistory.condInfo a b := by
    unfold CorrRecordHistory.condInfo
    refine Finset.sum_congr rfl fun m hm => ?_
    exact decoded_step (register G speed B blank) (m := m) (register_decodes G speed B blank safe
      ((Finset.mem_Ico.mp hm).2.le.trans bt))
  rw [e]

theorem split_bounds (D : Reading H) (hk : IsNull k) :
    correlations D k (D.cut.pencil k).q - correlations D k (D.cut.pencil k).p ≤ recorded D k ∧
    recorded D k ≤ Real.log 2 * D.loss.bits k ∧
    Real.log 2 * D.loss.bits k ≤ H.deltaQ k / H.bath.kT :=
  ⟨(correlations_eq D k).le.trans (read_bounds D hk).1,(read_bounds D hk).2,(bounds D hk).2⟩

/-- The measured flux suffices for a channel count certified by the
classical endpoint readout, even with gaps in the entropy inequalities. -/
theorem read_funds (D : Reading H) (hk : IsNull k) {n : ℕ}
    (enough : Real.log 2 * n ≤ recorded D k) : price H * n ≤ H.deltaQ k := by
  rw [price,mul_assoc]
  exact (le_div_iff₀' H.bath.kT_pos).mp
    (enough.trans ((read_bounds D hk).2.trans (bounds D hk).2))

theorem read_ledgers {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, TightRead (R x)) :
    (∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x)) ↔
      ∀ x, ReadArea (R x) := by
  refine forall_congr' fun x => ?_
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT,Chain.horizonBath_kT,ms.measurer_temperature_eq_TU x]),
    read_balance (R x) (E x)]

/-- Use the endpoint record in place of the von Neumann entropy bound.
The register reset price is a comparison with the same flux, not an
additional payment out of the channel budget. -/
def assembleRead {s : ℕ} {X : Type} {r : Geometry.Region X (s + 1)}
    {ms : MeasurerField r} (wf : LedgerOrbit.WeakFieldLimit s r ms)
    (hs : 1 ≤ s) (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, TightRead (R x))
    (area : ∀ x, ReadArea (R x)) (x : X)
    (test : OrbitTest wf (ms.measurer x).bath 1 1 1 1 1 1)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {B : ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade B)
    {u : Fin (s + 1) → ℝ} (hu : IsNull u)
    (enough : Real.log 2 * leastChannels 3 ⌊C.cutoffRatio⌋₊ ≤ recorded (R x) u)
    (similar : OneInterface.SelfSimilarCutoffInterface C)
    (large : Interlock.horizonInterlockThreshold pc M < C.reynolds) :=
  @completeOrbit (s+1) (ms.measurer x) u s X r ms wf hs ((read_ledgers R E).mpr area)
    test pc M hM B C hu (read_funds (R x) hu enough) similar large
    ((read_balance (R x) (E x)).mpr (area x))

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``assembleRead).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 75 && props.size == 37 && result.isConstOf ``SpinePremises do
        throwError "Unexpected readout constructor signature"

/-! ### Constructing the horizon cut from the measured history -/

/-- No horizon data are used to specify the quantum histories. -/
structure Schedule (d : ℕ) where
  V : (Fin d → ℝ) → Type
  label : (Fin d → ℝ) → Type
  [fv : ∀ u, Fintype (V u)]
  [dv : ∀ u, DecidableEq (V u)]
  [fl : ∀ u, Fintype (label u)]
  [dl : ∀ u, DecidableEq (label u)]
  run : ∀ u, QuantumHistory (V u) (label u)
  slot : ∀ u, label u
  start : (Fin d → ℝ) → ℕ
  stop : (Fin d → ℝ) → ℕ
  span : ∀ u, start u < stop u

attribute [instance] Schedule.fv Schedule.dv Schedule.fl Schedule.dl

variable (S : Schedule d)

def loadAt (u : Fin d → ℝ) (m : ℕ) := shannonEntropy ((S.run u).seqDist m)

def growth (u : Fin d → ℝ) := loadAt S u (S.stop u) - loadAt S u (S.start u)

theorem growth_nonneg (u : Fin d → ℝ) : 0 ≤ growth S u := by
  let G := S.run u
  have e := (G.entropy_stretch_le (S.span u).le)
  exact (sub_nonneg.mpr ((monotone_nat_of_le_succ (fun m => G.entropy_succ_ge m))
    (S.span u).le)).trans (e.1.trans_eq e.2)

def ringSize (u : Fin d → ℝ) := places (S.run u) (S.stop u)

instance ring_nonzero (u : Fin d → ℝ) : NeZero (ringSize S u) :=
  ⟨(places_pos (S.run u) (S.stop u)).ne'⟩

def device (H : Measurer d) (u : Fin d → ℝ) :=
  register (S.run u) (stride (S.run u) (ringSize S u)) H.bath (S.slot u)

theorem device_load (H : Measurer d) (u : Fin d → ℝ) {m : ℕ} (hm : m ≤ S.stop u) :
    shannonEntropy ((device S H u).toHistory.record m) = loadAt S u m := by
  have safe := safe_schedule (S.run u) (dvd_refl (ringSize S u)) (T := S.stop u)
  rw [device,register_law _ _ _ _ safe hm,read_entropy _ _ safe hm]
  rfl

theorem device_info (H : Measurer d) (u : Fin d → ℝ) :
    (device S H u).toHistory.condInfo (S.start u) (S.stop u) = growth S u := by
  refine Eq.trans ?_ ((S.run u).entropy_stretch_le (S.span u).le).2
  unfold CorrRecordHistory.condInfo
  refine Finset.sum_congr rfl fun m hm => ?_
  exact (decoded_step (device S H u) (m := m) (register_decodes _ _ _ _
    (safe_schedule (S.run u) (dvd_refl (ringSize S u)) (T := S.stop u))
    (Finset.mem_Ico.mp hm).2.le)).symm

theorem device_heat (H : Measurer d) (u : Fin d → ℝ) :
    (device S H u).toHistory.heat (S.start u) (S.stop u) = 0 := by
  exact Finset.sum_eq_zero fun m hm => write_heat _ _ _ _
    (safe_schedule (S.run u) (dvd_refl (ringSize S u)) (T := S.stop u))
    (Finset.mem_Ico.mp hm).2

/-- This matching equation is a physical input when the histories
and the stress field are specified independently. -/
def Matches (H : Measurer d) := ∀ u, IsNull u → H.deltaQ u = H.temperature * growth S u

def clockSource (H : Measurer d) := thermalEmitter (temperature_pos H) H.ħ_pos 0

def duration (H : Measurer d) (u : Fin d → ℝ) :=
  (clockSource H).ledger.thermalTick * (growth S u / Real.log 2)

theorem duration_nonneg (H : Measurer d) (u : Fin d → ℝ) : 0 ≤ duration S H u :=
  mul_nonneg (clockSource H).tick_pos.le
    (div_nonneg (growth_nonneg S u) (Real.log_pos one_lt_two).le)

theorem clock_count (H : Measurer d) (u : Fin d → ℝ) :
    Real.log 2 * (singleFamily (clockSource H)).pencilCount.elapsed 0 (duration S H u) =
      growth S u := by
  rw [singleFamily_elapsed (clockSource H) (p := 0) (le_refl _) (duration_nonneg S H u)]
  change Real.log 2 * ((duration S H u - 0) / _) = _
  rw [sub_zero,duration,mul_div_cancel_left₀ _ (clockSource H).tick_pos.ne',
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

def emit (fit : Matches S H) : LostRegistrars (horizon H) Unit where
  family _ := singleFamily (clockSource H)
  start _ := 0
  stop := duration S H
  start_le := duration_nonneg S H
  kB_eq _ _ _ := rfl
  T_eq _ _ _ := rfl
  flux_is_lost_heat u hu := by
    rw [(singleFamily (clockSource H)).lostHeat_eq (T := H.temperature)
      (temperature_pos H) H.ħ_pos (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => thermalLedger_reversible _ _) (duration_nonneg S H u),clock_count]
    exact fit u hu

/-- Smallest nonnegative starting slack compatible with both entropy
bounds and the given signed change in area capacity. -/
def reserve (H : Measurer d) (u : Fin d → ℝ) :=
  max 0 (growth S u - H.η * H.deltaA u)

def initialCap (H : Measurer d) (u : Fin d → ℝ) :=
  loadAt S u (S.start u) + reserve S H u

theorem reserve_minimal (H : Measurer d) (u : Fin d → ℝ) (c : ℝ) :
    initialCap S H u ≤ c ↔
      loadAt S u (S.start u) ≤ c ∧ loadAt S u (S.stop u) ≤ c + H.η * H.deltaA u := by
  rw [initialCap,reserve,growth,← le_sub_iff_add_le',max_le_iff]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def capacityAt (H : Measurer d) (u : Fin d → ℝ) (m : ℕ) :=
  if m = S.start u then initialCap S H u
  else if m = S.stop u then initialCap S H u + H.η * H.deltaA u
  else Real.log (ringSize S u)

def memory (H : Measurer d) (u : Fin d → ℝ) :
    HorizonRecord H.bath (ZMod (ringSize S u)) (S.label u) where
  toCorrRecordHistory := (device S H u).toHistory
  cap := capacityAt S H u
  entropy_le m := by
    change shannonEntropy ((device S H u).toHistory.record m) ≤ _
    have ok := (reserve_minimal S H u _).mp le_rfl
    unfold capacityAt
    split
    · next e => subst m; rw [device_load S H u (S.span u).le]; exact ok.1
    · split
      · next e => subst m; rw [device_load S H u le_rfl]; exact ok.2
      · simpa only [ZMod.card] using
          shannonEntropy_le_log_card ((device S H u).toHistory.record m)

def pencil (H : Measurer d) (u : Fin d → ℝ) : PencilRecord where
  R := ZMod (ringSize S u)
  β := S.label u
  bath := H.bath
  hist := memory S H u
  p := S.start u
  q := S.stop u
  hpq := (S.span u).le

def surface (H : Measurer d) : CrossSection (horizon H) where
  σ := H.η / Real.log 2
  σ_pos := div_pos H.η_pos (Real.log_pos one_lt_two)
  start _ := 0
  stop _ := 1
  area u t := initialCap S H u / H.η + t * H.deltaA u
  held u t := (H.η / Real.log 2) * (initialCap S H u / H.η + t * H.deltaA u)
  density _ _ := rfl
  area_change u _ := by change _ = H.deltaA u; ring

theorem surface_count (H : Measurer d) (u : Fin d → ℝ) (t : ℝ) :
    Real.log 2 * (surface S H).held u t = initialCap S H u + t * (H.η * H.deltaA u) := by
  simp only [surface]
  have := H.η_pos.ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp

def ringCut (fit : Matches S H) : HorizonCut (emit S fit) (surface S H) where
  pencil := pencil S H
  capacity_start u _ := by
    rw [surface_count]
    simp [surface,pencil,memory,capacityAt]
  capacity_stop u _ := by
    rw [surface_count]
    simp [surface,pencil,memory,capacityAt,(S.span u).ne']
  labels_are_lost u _ := (device_info S H u).trans (clock_count S H u).symm

def realize (fit : Matches S H) : Reading H where
  emitter := Unit
  loss := emit S fit
  cross := surface S H
  cut := ringCut S fit
  quantum := {
    V := S.V
    quantum := device S H
    realises := fun _ _ => rfl
  }

variable (fit : Matches S H)

theorem realize_readable : Readable (realize S fit) := by
  intro u _ m hm
  exact register_decodes _ _ _ _
    (safe_schedule (S.run u) (dvd_refl (ringSize S u)) (T := S.stop u))
    (Finset.mem_Ico.mp hm).2.le

theorem realize_tight : TightRead (realize S fit) :=
  read_tight _ (realize_readable S fit) (fun _ _ _ => thermalLedger_reversible _ _)

theorem realize_amount (hk : IsNull k) : recorded (realize S fit) k = growth S k :=
  (counted _ (realize_readable S fit) hk).trans (clock_count S H k)

theorem realize_mergeFree : (ringCut S fit).HorizonMergeFree := by
  intro u _
  change (memory S H u).MergeFree (S.start u) (S.stop u)
  rw [HorizonRecord.mergeFree_iff]
  have e := (memory S H u).entropy_gain_eq (S.span u).le
  change shannonEntropy ((device S H u).toHistory.record (S.stop u)) -
    shannonEntropy ((device S H u).toHistory.record (S.start u)) =
    (device S H u).toHistory.condInfo (S.start u) (S.stop u) - _ at e
  rw [device_load S H u le_rfl,device_load S H u (S.span u).le,device_info,growth] at e
  exact (sub_eq_self.mp e.symm)

theorem saturated_iff :
    (ringCut S fit).HorizonSaturated ↔ ReadArea (realize S fit) := by
  unfold HorizonCut.HorizonSaturated ReadArea
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [realize_amount S fit hu]
  change (shannonEntropy ((device S H u).toHistory.record (S.start u)) =
      capacityAt S H u (S.start u) ∧
    shannonEntropy ((device S H u).toHistory.record (S.stop u)) =
      capacityAt S H u (S.stop u)) ↔ _
  rw [device_load S H u (S.span u).le,device_load S H u le_rfl]
  simp only [capacityAt,↓reduceIte,(S.span u).ne']
  constructor
  · rintro ⟨a,b⟩
    rw [growth,b,a,add_sub_cancel_left]
  · intro eq
    have e : reserve S H u = 0 := by rw [reserve,eq,sub_self,max_self]
    rw [initialCap,e,add_zero,← eq,growth]
    exact ⟨rfl,by ring⟩

theorem saturation_balance :
    (ringCut S fit).HorizonSaturated ↔ LedgerBalances H :=
  (saturated_iff S fit).trans (read_balance _ (realize_tight S fit)).symm

/-- Fitting after the fact. The construction uses the flux as input,
so it does not predict the flux or the underlying spectrum. -/
def target (H : Measurer d) (u : Fin d → ℝ) := max 0 (H.deltaQ u / H.temperature)

def tuned (H : Measurer d) : Schedule d where
  V u := Fin (entN (show 0 ≤ target H u from le_max_left _ _) + 1)
  label u := Fin (entN (show 0 ≤ target H u from le_max_left _ _) + 1)
  run u := appendQHist (entDist (show 0 ≤ target H u from le_max_left _ _)) 0
  slot _ := 0
  start _ := 0
  stop _ := 1
  span _ := zero_lt_one

theorem single_growth (ν : ProbDist β) (b : β) :
    shannonEntropy ((appendQHist ν b).seqDist 1) -
      shannonEntropy ((appendQHist ν b).seqDist 0) = shannonEntropy ν := by
  let G := appendQHist ν b
  have inj : Function.Injective (fun w : Fin 1 → β => w (Fin.last 0)) := by
    intro w v eq
    funext l
    rw [Subsingleton.elim l (Fin.last 0)]
    exact eq
  have e : G.pre 0 = sqrtState ν := DensityMatrix.ext (appendQHist_pre_mat ν b 0)
  rw [shannonEntropy_of_subsingleton (G.seqDist 0),sub_zero,
    ← shannonEntropy_push_of_injective inj,G.seqDist_last,e]
  exact congrArg shannonEntropy (blockDist_id_sqrtState ν)

theorem tuned_growth (H : Measurer d) (u : Fin d → ℝ) :
    growth (tuned H) u = target H u := by
  let ok : 0 ≤ target H u := le_max_left _ _
  exact (single_growth (entDist ok) 0).trans (entDist_entropy ok)

def Nonnegative (H : Measurer d) := ∀ u, IsNull u → 0 ≤ H.deltaQ u

theorem tuned_matches (h : Nonnegative H) : Matches (tuned H) H := by
  intro u hu
  rw [tuned_growth,target,max_eq_right (div_nonneg (h u hu) (temperature_pos H).le),
    mul_div_cancel₀ _ (temperature_pos H).ne']

theorem reading_iff (H : Measurer d) : Nonempty (Reading H) ↔ Nonnegative H := by
  constructor
  · rintro ⟨D⟩ u hu
    exact (mul_nonneg (temperature_pos H).le
      (mul_nonneg (Real.log_pos one_lt_two).le (D.loss.bits_nonneg u))).trans
      (D.loss.heat_ge u hu)
  · exact fun h => ⟨realize _ (tuned_matches h)⟩

theorem calibrated_exact (h : Nonnegative H) :
    NoGap (realize (tuned H) (tuned_matches h)) := by
  intro u hu
  let D := realize (tuned H) (tuned_matches h)
  have e : entropy D u = growth (tuned H) u := by
    rw [entropy,produced,density_eq,density_eq,tuned_growth]
    let ok : 0 ≤ target H u := le_max_left _ _
    exact (appendQHist_entropy (entDist ok) 0).trans (entDist_entropy ok)
  constructor
  · exact e.trans (clock_count (tuned H) H u).symm
  · refine (clock_count (tuned H) H u).trans ?_
    rw [bath_kT,tuned_matches h u hu,
      mul_div_cancel_left₀ _ (temperature_pos H).ne']

/-- The measured history supplies the horizon memory, including its
readout law and the flux comparison used by the field test. -/
theorem scheduled_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (plans : X → Schedule d) (matchesAt : ∀ x, Matches (plans x) (ms.measurer x))
    (hd : 3 ≤ d) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x, (ringCut (plans x) (matchesAt x)).HorizonSaturated := by
  rw [read_field (fun x => realize (plans x) (matchesAt x))
    (fun x => realize_tight (plans x) (matchesAt x)) hd]
  exact forall_congr' fun x => (saturated_iff (plans x) (matchesAt x)).symm

/-- Two local geometries can have identical strictly positive flux and
the very same quantum schedule, while only one balances. -/
def testPoint (a : ℝ) : Measurer 3 :=
  quadraticMeasurer 3 1 1 (2 * Real.pi) 1 1 one_pos one_pos (by positivity)
    one_pos one_pos 1 (a • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm])

theorem point_temperature (a : ℝ) : (testPoint a).temperature = 1 := by
  rw [measurer_temperature]
  simp [testPoint,quadraticMeasurer,Real.pi_ne_zero]

theorem point_flux (a : ℝ) (u : Fin 3 → ℝ) : (testPoint a).deltaQ u = u ⬝ᵥ u := by
  simp [testPoint,quadraticMeasurer]

theorem common_schedule (a : ℝ) : Matches (tuned (testPoint 0)) (testPoint a) := by
  intro u hu
  rw [point_flux,point_temperature,tuned_growth,target,point_flux,point_temperature,
    div_one,one_mul,max_eq_right (dotProduct_pos_of_isNull hu).le]

theorem one_balances (a : ℝ) :
    (ringCut (tuned (testPoint 0)) (common_schedule a)).HorizonSaturated ↔ a = 1 := by
  rw [saturation_balance]
  have area (u : Fin 3 → ℝ) : (testPoint a).deltaA u = a * (u ⬝ᵥ u) := by
    simp [testPoint,quadraticMeasurer,Matrix.smul_mulVec,dotProduct_smul]
  have eq (u : Fin 3 → ℝ) :
      (testPoint a).deltaQ u = (testPoint a).temperature * (testPoint a).η *
        (testPoint a).deltaA u ↔ u ⬝ᵥ u = a * (u ⬝ᵥ u) := by
    rw [point_flux,point_temperature,area,show (testPoint a).η = 1 from rfl,one_mul,one_mul]
  constructor
  · intro bal
    let i : Fin 3 := 1
    have hu := isNull_time_add_space (d := 3) (by decide) i (by decide) 1 (by norm_num)
    exact mul_right_cancel₀ (dotProduct_pos_of_isNull hu).ne'
      (((eq _).mp (bal _ hu)).symm.trans (one_mul _).symm)
  · rintro rfl u _
    exact (eq u).mpr (one_mul _).symm

theorem calibrated_price (h : Nonnegative H) (hk : IsNull k) :
    let D := realize (tuned H) (tuned_matches h)
    D.cut.heat k = 0 ∧
    (∀ Q, PencilClear D k Q ↔ H.deltaQ k ≤ Q) ∧
    entropy D k = recorded D k := by
  let D := realize (tuned H) (tuned_matches h)
  exact ⟨device_heat _ _ _,realize_tight _ (tuned_matches h) k hk,
    ((calibrated_exact h k hk).1.trans (counted D (realize_readable _ (tuned_matches h)) hk).symm)⟩

/-- The area and stress may be independently supplied. The channel test
uses the history itself, with no free choice of a second cut. -/
def assembleSchedule {s : ℕ} {X : Type} {r : Geometry.Region X (s + 1)}
    {ms : MeasurerField r} (wf : LedgerOrbit.WeakFieldLimit s r ms)
    (hs : 1 ≤ s) (plans : X → Schedule (s+1))
    (matchesAt : ∀ x, Matches (plans x) (ms.measurer x))
    (sat : ∀ x, (ringCut (plans x) (matchesAt x)).HorizonSaturated) (x : X)
    (test : OrbitTest wf (ms.measurer x).bath 1 1 1 1 1 1)
    (pc : BlackHole.PhysicalConstants) (M : ℝ) (hM : 0 < M)
    {B : ThermalBath} (C : BitPriceUniform.SingleBathCutoffCascade B)
    {u : Fin (s + 1) → ℝ} (hu : IsNull u)
    (enough : Real.log 2 * leastChannels 3 ⌊C.cutoffRatio⌋₊ ≤ growth (plans x) u)
    (similar : OneInterface.SelfSimilarCutoffInterface C)
    (large : Interlock.horizonInterlockThreshold pc M < C.reynolds) :=
  @assembleRead s X r ms wf hs (fun y => realize (plans y) (matchesAt y))
    (fun y => realize_tight _ (matchesAt y))
    (fun y => (saturated_iff _ (matchesAt y)).mp (sat y)) x test pc M hM B C u hu
    (enough.trans_eq (realize_amount _ (matchesAt x) hu).symm) similar large

/-- A test on the history alone. A single symmetric matrix must represent
the information increments for every null direction at this point. -/
def QuadraticGrowth := ∃ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm ∧
  ∀ u, IsNull u → growth S u = u ⬝ᵥ (A *ᵥ u)

theorem necessary_form (fit : Matches S H) : QuadraticGrowth S := by
  let c := (H.c / H.ℓ) * H.pencil
  refine ⟨(c / H.temperature) • H.T,?_,?_⟩
  · rw [Matrix.IsSymm,transpose_smul,H.T_symm.eq]
  · intro u hu
    have e := (fit u hu).symm.trans (H.heat_flux u hu)
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,div_mul_eq_mul_div,
      eq_div_iff (temperature_pos H).ne',mul_comm]
    exact e

/-- A local realization in units where temperature, pencil weight,
boost and entropy density are one. This is not a metric construction. -/
def normalized {A : Matrix (Fin d) (Fin d) ℝ} (ha : A.IsSymm) : Measurer d :=
  quadraticMeasurer d 1 1 (2 * Real.pi) 1 1 one_pos one_pos (by positivity)
    one_pos one_pos A A ha ha

theorem normalized_temp {A : Matrix (Fin d) (Fin d) ℝ} (ha : A.IsSymm) :
    (normalized ha).temperature = 1 := by
  rw [measurer_temperature]
  simp [normalized,quadraticMeasurer,Real.pi_ne_zero]

theorem local_iff : QuadraticGrowth S ↔
    ∃ (H : Measurer d) (fit : Matches S H), (ringCut S fit).HorizonSaturated := by
  constructor
  · rintro ⟨A,ha,e⟩
    have ok : Matches S (normalized ha) := by
      intro u hu
      rw [normalized_temp,e u hu]
      simp [normalized,quadraticMeasurer]
    refine ⟨_,ok,(saturation_balance S ok).mpr ?_⟩
    intro u _
    rw [normalized_temp]
    simp [normalized,quadraticMeasurer]
  · rintro ⟨H,ok,_⟩
    exact necessary_form S ok

open Lean Meta in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    forallTelescope (← getConstInfo ``assembleSchedule).type fun xs result => do
      let props ← xs.filterM fun x => do isProp (← inferType x)
      unless xs.size == 75 && props.size == 37 && result.isConstOf ``SpinePremises do
        throwError "Unexpected schedule constructor signature"

theorem scale_growth (form : QuadraticGrowth S) (hk : IsNull k) {a : ℝ} (ha : 0 < a) :
    IsNull (a • k) ∧ growth S (a • k) = a ^ 2 * growth S k := by
  obtain ⟨A,_,e⟩ := form
  have quad (M : Matrix (Fin d) (Fin d) ℝ) :
      (a • k) ⬝ᵥ (M *ᵥ (a • k)) = a ^ 2 * (k ⬝ᵥ (M *ᵥ k)) := by
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hn : IsNull (a • k) := by
    refine ⟨?_,smul_ne_zero ha.ne' hk.2⟩
    unfold minkowskiForm
    rw [quad,show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1,mul_zero]
  exact ⟨hn,by rw [e _ hn,e _ hk,quad]⟩

theorem size_floor (u : Fin d → ℝ) : growth S u ≤ Real.log (ringSize S u) := by
  let G := S.run u
  let speed := stride G (ringSize S u)
  have e := shannonEntropy_le_log_card (reading G speed (S.stop u))
  rw [read_entropy G speed (safe_schedule G (dvd_refl (ringSize S u)) (T := S.stop u)) le_rfl,ZMod.card] at e
  exact (sub_le_self _ (shannonEntropy_nonneg (G.seqDist (S.start u)))).trans e

/-- All positive rescalings are allowed by the local null-cone test. -/
theorem unbounded_ring (form : QuadraticGrowth S) (hk : IsNull k)
    (active : 0 < growth S k) (B : ℕ) :
    ∃ a : ℝ, 0 < a ∧ IsNull (a • k) ∧ B < ringSize S (a • k) := by
  let a := Real.sqrt (Real.log (B+1 : ℝ) / growth S k + 1)
  have nonneg : 0 ≤ Real.log (B+1 : ℝ) / growth S k :=
    div_nonneg (Real.log_nonneg (by simp)) active.le
  have pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hn,e⟩ := scale_growth S form hk pos
  refine ⟨a,pos,hn,?_⟩
  have bound := size_floor S (a • k)
  rw [e,show a ^ 2 = _ from Real.sq_sqrt (by linarith :
    0 ≤ Real.log (B+1 : ℝ) / growth S k + 1),add_mul,div_mul_cancel₀ _ active.ne',one_mul] at bound
  by_contra! h
  have p : 0 < (ringSize S (a • k) : ℝ) := Nat.cast_pos.mpr (places_pos _ _)
  have small := Real.log_le_log p (show (ringSize S (a • k) : ℝ) ≤ B+1 by
    exact_mod_cast h.trans (Nat.le_succ _))
  linarith


section Drive
open Filter Topology Unification.Unruh InfiniteLadder ThermalDigits ThermalDigits.ContactField
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum

variable (P : LadderState ℕ) {q : ℝ} (hq : 0 < q)

def contactRun (j : ℕ) (v : Fin d → ℝ) (t : ℝ) : Schedule d where
  V _ := Fin 2
  label _ := Fin 2
  run u := probe P hq j (t * (v ⬝ᵥ u))
  slot _ := 0
  start _ := 0
  stop _ := 1
  span _ := zero_lt_one

theorem contact_load (j : ℕ) (v u : Fin d → ℝ) (t : ℝ) :
    growth (contactRun P hq j v t) u =
      Real.binEntropy (pop (last P hq j) (t * (v ⬝ᵥ u))) := by
  let G := probe P hq j (t * (v ⬝ᵥ u))
  have inj : Function.Injective (fun w : Fin 1 → Fin 2 => w (Fin.last 0)) := by
    intro w z e
    funext l
    rw [Subsingleton.elim l (Fin.last 0)]
    exact e
  change shannonEntropy (G.seqDist 1) - shannonEntropy (G.seqDist 0) = _
  rw [shannonEntropy_of_subsingleton (G.seqDist 0),sub_zero,
    ← shannonEntropy_push_of_injective inj,G.seqDist_last,blockDist_eq_pushDist]
  change shannonEntropy (pushDist (fun i => i) (diagDist (G.pre 0))) = _
  have e : diagDist (G.pre 0) = observed P hq j (t * (v ⬝ᵥ u)) := by
    ext i
    simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
    rfl
  rw [pushDist_id',e,Response.binary,born]

def threshold (B : ThermalBath) (u : Fin d → ℝ) := B.kT * growth S u

theorem threshold_iff (B : ThermalBath) (u : Fin d → ℝ) (Q : ℝ) :
    ClearAddress (S.run u) (stride (S.run u) (ringSize S u)) B (S.span u).le Q ↔
      threshold S B u ≤ Q := by
  have safe := safe_schedule (S.run u) (dvd_refl (ringSize S u)) (T := S.stop u)
  rw [clear_address _ _ safe B _ le_rfl,read_entropy _ _ safe le_rfl,
    read_entropy _ _ safe (S.span u).le]
  rfl

theorem least_reset (B : ThermalBath) (u : Fin d → ℝ) :
    IsLeast {Q | ClearAddress (S.run u) (stride (S.run u) (ringSize S u)) B
      (S.span u).le Q} (threshold S B u) :=
  ⟨(threshold_iff S B u _).mpr le_rfl,fun _ h => (threshold_iff S B u _).mp h⟩

theorem contact_excess (B : ThermalBath) (j : ℕ) (v u : Fin d → ℝ) (t : ℝ) :
    threshold (contactRun P hq j v t) B u - threshold (contactRun P hq j v 0) B u =
      B.kT * gain P hq j (t * (v ⬝ᵥ u)) := by
  rw [threshold,threshold,← mul_sub,contact_load,contact_load,gain_eq]
  simp [pop]


open ThermalDigits.Response
variable {depth : ℝ → ℕ}

theorem raw_diverges (B : ThermalBath) (lt : q < 1)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (v u : Fin d → ℝ) :
    Tendsto (fun t => threshold (contactRun P hq (depth t) v t) B u / t^2)
      (𝓝[≠] 0) atTop := by
  have hx : Tendsto (fun t => last P hq (depth t)) (𝓝[≠] 0) (𝓝 (excited q)) :=
    (prepared P hq lt).comp deep
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy : Tendsto (fun t => pop (last P hq (depth t)) (t * (v ⬝ᵥ u)))
      (𝓝[≠] 0) (𝓝 (excited q)) := by
    simpa [pop] using hx.add (((hx.const_mul 2).const_sub 1).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp (ht.mul_const (v ⬝ᵥ u))).pow 2))
  have pos : 0 < B.kT * Real.binEntropy (excited q) :=
    mul_pos B.kT_pos (Real.binEntropy_pos (by unfold excited; positivity)
      ((div_lt_iff₀ (by positivity : 0 < 1+q)).mpr (by linarith)))
  have lim := (Real.binEntropy_continuous.continuousAt.tendsto.comp hy).const_mul B.kT
  apply tendsto_atTop.2
  intro b
  have small := (ht.pow 2).const_mul b
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at small
  filter_upwards [small.eventually (Iio_mem_nhds (half_pos pos)),
    lim.eventually (Ioi_mem_nhds (half_lt_self pos)),
    self_mem_nhdsWithin] with t h large ne
  rw [threshold,contact_load,le_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ne))]
  exact le_trans (le_of_lt h) (le_of_lt large)

variable {n : ℕ} (D : ArrayData d n) (initial : Fin n → LadderState ℕ)

def excessSignal (B : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :=
  ∑ i, (threshold (contactRun (initial i) (D.valid i).1 (depth t) (D.row i) t) B u -
    threshold (contactRun (initial i) (D.valid i).1 (depth t) (D.row i) 0) B u) / t^2

theorem excess_limit (B : ThermalBath) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (u : Fin d → ℝ) :
    Tendsto (excessSignal D initial B depth u) (𝓝[≠] 0)
      (𝓝 (B.kT * (u ⬝ᵥ (D.form D.entropyWeight *ᵥ u)))) := by
  rw [ArrayData.quadratic,Finset.mul_sum]
  unfold excessSignal
  apply tendsto_finsetSum
  intro i _
  simp only [contact_excess, mul_div_assoc, ArrayData.entropyWeight]
  rw [mul_right_comm
    (contrast (D.base i))]
  exact (weak_gain (initial i) (D.valid i).1 (D.valid i).2 deep _).const_mul _


theorem calibrated_iff (B : ThermalBath) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (u : Fin d → ℝ) (i : Fin n) (hit : D.row i ⬝ᵥ u ≠ 0) :
    Tendsto (fun t => excessSignal D initial B depth u t -
      ContactField.heat D initial depth u t) (𝓝[≠] 0) (𝓝 0) ↔ B.kT = D.temperature := by
  have lim := (excess_limit D initial B deep u).sub (energy_limit D initial deep u)
  rw [ArrayData.first_law] at lim
  constructor
  · intro test
    exact mul_right_cancel₀ (D.visible u i hit).ne'
      (sub_eq_zero.mp (tendsto_nhds_unique lim test))
  · intro e
    rw [e,sub_self] at lim
    exact lim

/-- One visible test per point suffices to calibrate the bath.
The field and the identification of excitation flux are still inputs. -/
theorem excess_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (modes x) (seed x) (bath x) depth u t -
        ContactField.heat (modes x) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x k, IsNull k → Tendsto (ContactField.heat (modes x) (seed x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto (excessSignal (modes x) (seed x) (bath x) depth k)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  rw [← clausius_iff_einstein hd F]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => ?_
  obtain ⟨u,i,hit,e⟩ := test x
  have cal := (calibrated_iff (modes x) (seed x) (bath x) deep u i hit).mp e
  have lim := excess_limit (modes x) (seed x) (bath x) deep k
  rw [cal,← ArrayData.first_law,← tendsto_nhds_unique (flux x k hk)
    (energy_limit (modes x) (seed x) deep k)] at lim
  rw [← temp,mul_assoc]
  exact ⟨fun h => tendsto_nhds_unique lim h,fun h => h ▸ lim⟩


open LedgerFromRecords

/-- Finite directional data determine a symmetric response up to a metric term. -/
theorem fan_response (hd : 3 ≤ d) {A C : Matrix (Fin d) (Fin d) ℝ}
    (ha : A.IsSymm) (hc : C.IsSymm)
    (signal : (Fin d → ℝ) → ℝ → ℝ) (target : (Fin d → ℝ) → ℝ)
    (lim : ∀ u, Tendsto (signal u) (𝓝[≠] 0) (𝓝 (u ⬝ᵥ (A *ᵥ u))))
    (law : ∀ u, IsNull u → target u = u ⬝ᵥ (C *ᵥ u)) :
    (∀ u ∈ fan hd, Tendsto (signal u) (𝓝[≠] 0) (𝓝 (target u))) ↔
      ∃ f : ℝ, A - C = f • minkowskiMatrix d := by
  constructor
  · intro test
    apply symm_eq_smul_minkowski_of_fan_vanish hd _ (ha.sub hc)
    intro u hu
    rw [Matrix.sub_mulVec,dotProduct_sub,← law u (inFan_isNull hd hu)]
    exact sub_eq_zero.mpr (tendsto_nhds_unique (lim u) (test u ((mem_fan hd u).mpr hu)))
  · rintro ⟨f,e⟩ u hu
    have hn := inFan_isNull hd ((mem_fan hd u).mp hu)
    have z : u ⬝ᵥ ((A - C) *ᵥ u) = 0 := by
      rw [e,Matrix.smul_mulVec,dotProduct_smul,
        show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from hn.1,smul_zero]
    rw [Matrix.sub_mulVec,dotProduct_sub] at z
    rw [law u hn,← sub_eq_zero.mp z]
    exact lim u

theorem fan_flux (hd : 3 ≤ d) (G : HorizonGeometry d)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    (∀ u ∈ fan hd, Tendsto (ContactField.heat D initial depth u) (𝓝[≠] 0) (𝓝 (G.deltaQ u))) ↔
      ∃ f : ℝ, D.form D.energyWeight - (G.κ * G.c) • G.T = f • minkowskiMatrix d := by
  apply fan_response hd (D.symmetric _) (G.T_symm.smul _) _ _ (energy_limit D initial deep)
  intro u hu
  rw [G.heat_flux u hu,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem fan_area (hd : 3 ≤ d) (G : HorizonGeometry d) (B : ThermalBath)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    (∀ u ∈ fan hd, Tendsto (excessSignal D initial B depth u)
      (𝓝[≠] 0) (𝓝 (B.kT * (G.η * G.deltaA u)))) ↔
      ∃ f : ℝ, D.form D.entropyWeight - (G.η * G.c) • G.R = f • minkowskiMatrix d := by
  have eq : ∀ u, Tendsto (excessSignal D initial B depth u)
      (𝓝[≠] 0) (𝓝 (B.kT * (G.η * G.deltaA u))) ↔
      Tendsto (D.entropySignal u) (𝓝[≠] 0) (𝓝 (G.η * G.deltaA u)) := by
    intro u
    constructor
    · intro h
      rw [← mul_left_cancel₀ B.kT_pos.ne' (tendsto_nhds_unique (excess_limit D initial B deep u) h)]
      exact D.entropy_limit u
    · intro h
      rw [← tendsto_nhds_unique (D.entropy_limit u) h]
      exact excess_limit D initial B deep u
  simp only [eq]
  apply fan_response hd (D.symmetric _) (G.R_symm.smul _) _ _ D.entropy_limit
  intro u hu
  rw [G.raychaudhuri_area u hu,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc]


theorem null_agree {A C : Matrix (Fin d) (Fin d) ℝ}
    (e : ∃ f : ℝ, A - C = f • minkowskiMatrix d) {u : Fin d → ℝ} (hu : IsNull u) :
    u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (C *ᵥ u) := by
  obtain ⟨f,h⟩ := e
  rw [← sub_eq_zero,← dotProduct_sub,← Matrix.sub_mulVec,h,Matrix.smul_mulVec,
    dotProduct_smul,show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from hu.1,smul_zero]

/-- Finitely many directions per point suffice for both limiting tests. -/
theorem finite_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (modes x) (seed x) (bath x) depth u t -
        ContactField.heat (modes x) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (ContactField.heat (modes x) (seed x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (excessSignal (modes x) (seed x) (bath x) depth k)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have all_flux : ∀ x k, IsNull k → Tendsto (ContactField.heat (modes x) (seed x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k)) := by
    intro x k hk
    have e := null_agree ((fan_flux (modes x) (seed x) hd (F.horizon x) deep).mp (flux x)) hk
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at e
    rw [(F.horizon x).heat_flux k hk,← e]
    exact energy_limit _ _ deep k
  rw [← excess_field hd F modes seed deep bath temp test all_flux]
  constructor
  · intro h x k hk
    have e := null_agree ((fan_area (modes x) (seed x) hd (F.horizon x) (bath x) deep).mp
      (by rw [F.horizon_η]; exact h x)) hk
    rw [F.horizon_η,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc] at e
    rw [(F.horizon x).raychaudhuri_area k hk,← e]
    exact excess_limit _ _ _ deep k
  · intro h x k hk
    exact h x k (inFan_isNull hd ((mem_fan hd k).mp hk))


/-- An independent non-null contraction removes the remaining ambiguity.
The horizon equations themselves only give null contractions. -/
theorem tensor_unique {A C : Matrix (Fin d) (Fin d) ℝ}
    (e : ∃ f : ℝ, A - C = f • minkowskiMatrix d)
    (v : Fin d → ℝ) (hv : minkowskiForm v v ≠ 0)
    (extra : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (C *ᵥ v)) : A = C := by
  obtain ⟨f,h⟩ := e
  rw [← sub_eq_zero,← dotProduct_sub,← Matrix.sub_mulVec,h,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul] at extra
  have zero : f = 0 := (mul_eq_zero.mp extra).resolve_right hv
  rw [zero,zero_smul] at h
  exact sub_eq_zero.mp h


open PairBalance PairBalance.Supply

theorem cooler_ground {r : ℝ} (hr : 0 < r) (le : q ≤ r) (j : ℕ) :
    (ladder P hr j).p 0 ≤ (ladder P hq j).p 0 := by
  suffices ∀ m, below (ladder P hr j) m ≤ below (ladder P hq j) m by
    simpa [below] using this 1
  induction j with
  | zero => intro m; simp [below,starts]
  | succ j ih =>
    rintro (_|m)
    · simp [below]
    rw [transport (realizes P hr),transport (realizes P hq)]
    have gap : below (ladder P hr j) m ≤ below (ladder P hr j) (m+2) := by
      simp only [below,Finset.sum_range_succ]
      linarith [(ladder P hr j).nonneg m,(ladder P hr j).nonneg (m+1)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr gap),
      mul_nonneg (by positivity : 0 ≤ q * (1+r)) (sub_nonneg.mpr (ih m)),
      mul_nonneg (by positivity : 0 ≤ 1+r) (sub_nonneg.mpr (ih (m+2)))]

variable {odds : ℝ → ℝ} (pos : ∀ t, 0 < odds t)

include hq in
theorem moving_ground (lt : q < 1) (tune : Tendsto odds (𝓝[≠] 0) (𝓝 q))
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    Tendsto (fun t => (ladder P (pos t) (depth t)).p 0) (𝓝[≠] 0) (𝓝 (1-q)) := by
  have fixedLim (r : ℝ) (hr : 0 < r) (one : r < 1) :
      Tendsto (fun t => (ladder P hr (depth t)).p 0) (𝓝[≠] 0) (𝓝 (1-r)) := by
    have e := (PairBalance.converges hr one (realizes P hr) 0).comp deep
    rw [show (geom r hr.le one).p 0 = 1-r by change (1-r)*r^0 = _; simp] at e
    exact e
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨r,h,l⟩ := exists_between (lt_min lt (show q < 1-b by linarith))
    obtain ⟨one,z⟩ := lt_min_iff.mp l
    have hr := hq.trans h
    filter_upwards [tune.eventually (gt_mem_nhds h),
      (fixedLim r hr one).eventually (lt_mem_nhds (show b < 1-r by linarith))] with t small big
    exact lt_of_lt_of_le big (cooler_ground P (pos t) hr (le_of_lt small) _)
  · intro b hb
    obtain ⟨r,h,l⟩ := exists_between (max_lt hq (show 1-b < q by linarith))
    obtain ⟨hr,z⟩ := max_lt_iff.mp h
    filter_upwards [tune.eventually (lt_mem_nhds l),
      (fixedLim r hr (l.trans lt)).eventually (gt_mem_nhds (show 1-r < b by linarith))] with t big small
    exact lt_of_le_of_lt (cooler_ground P hr (pos t) (le_of_lt big) _) small


include hq in
theorem moving_last (lt : q < 1) (tune : Tendsto odds (𝓝[≠] 0) (𝓝 q))
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    Tendsto (fun t => last P (pos t) (depth t)) (𝓝[≠] 0) (𝓝 (excited q)) := by
  simp only [last_eq,fraction]
  have e := ((moving_ground P hq pos lt tune deep).const_sub 1).div
    (tune.const_add 1) (by positivity)
  rw [sub_sub_cancel] at e
  exact e


include hq in
theorem moving_pop (lt : q < 1) (tune : Tendsto odds (𝓝[≠] 0) (𝓝 q))
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (a : ℝ) :
    Tendsto (fun t => (pop (last P (pos t) (depth t)) (t*a) -
      last P (pos t) (depth t)) / t^2) (𝓝[≠] 0) (𝓝 (contrast q * a^2)) := by
  have h := moving_last P hq pos lt tune deep
  have s := Response.response 0 a
  simp only [Response.after,Response.contrast,excited,zero_div,mul_zero,sub_zero,one_mul,zero_add] at s
  simpa only [pop,add_sub_cancel_left,mul_div_assoc,Response.contrast] using
    ((h.const_mul 2).const_sub 1).mul s

include hq in
/-- The divided difference from ContactField.weak_gain works when both
endpoints drift with the finite controller state. -/
theorem moving_gain (lt : q < 1) (tune : Tendsto odds (𝓝[≠] 0) (𝓝 q))
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (a : ℝ) :
    Tendsto (fun t => ContactField.gain P (pos t) (depth t) (t*a) / t^2) (𝓝[≠] 0)
      (𝓝 (contrast q * a^2 * (-Real.log q))) := by
  let x := fun t => last P (pos t) (depth t)
  let y := fun t => pop (x t) (t*a)
  have hx : Tendsto x (𝓝[≠] 0) (𝓝 (excited q)) := moving_last P hq pos lt tune deep
  have hy : Tendsto y (𝓝[≠] 0) (𝓝 (excited q)) := by
    have t : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [y,pop] using hx.add (((hx.const_mul 2).const_sub 1).mul ((Real.continuous_sin.continuousAt.tendsto.comp (t.mul_const a)).pow 2))
  have p : 0 < excited q := by unfold excited; positivity
  have b : 0 < 1 - excited q := by
    unfold excited
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have sx := hx.const_sub 1
  have sy := hy.const_sub 1
  have e := (moving_pop P hq pos lt tune deep a).mul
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
  rw [ContactField.gain_eq,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change (y t - x t) / t^2 * _ = (Real.negMulLog (y t) + Real.negMulLog (1-y t) -
    (Real.negMulLog (x t) + Real.negMulLog (1-x t))) / t^2
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination term_eq h₁ h₂ + term_eq h₃ h₄

variable (C : Design d n) (seed : Fin n → ℝ)

def running (j : ℕ) : ArrayData d n where
  ħ := C.ħ
  hp := C.hp
  κ := C.κ
  kp := C.kp
  row := C.row
  ω i := frequency C.κ (C.extra i) (seed i) j
  wp i := mul_pos C.kp (div_pos (neg_pos.mpr
    (Real.log_neg (Real.sigmoid_pos _) (Real.sigmoid_lt_one _))) (by positivity))

variable {steps : ℝ → ℕ}

theorem running_base (long : Tendsto steps (𝓝[≠] 0) atTop) (i : Fin n) :
    Tendsto (fun t => (running C seed (steps t)).base i) (𝓝[≠] 0) (𝓝 ((modes C).base i)) := by
  have e := (continuous_sigmoid.continuousAt.tendsto.comp
    (ContactField.convergent (C.extra i) (seed i))).comp long
  rw [target_eq] at e
  have b := (bias_iff ((modes C).valid i).1 ((modes C).valid i).2 (C.extra i)).mp
    (bank_exact C.hp C.kp C.extra C.row i)
  rw [b]
  simp only [ArrayData.base,running,frequency_base C.kp]
  exact e


theorem running_heat (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (u : Fin d → ℝ) :
    Tendsto (fun t => ContactField.heat (running C seed (steps t)) initial depth u t)
      (𝓝[≠] 0) (𝓝 (u ⬝ᵥ ((modes C).form (modes C).energyWeight *ᵥ u))) := by
  rw [ArrayData.quadratic]
  unfold ContactField.heat
  apply tendsto_finsetSum
  intro i _
  simp only [ContactField.born,ArrayData.energyWeight,mul_assoc ((modes C).ħ * (modes C).ω i)]
  have w := ((frequency_limit C.κ (C.extra i) (seed i)).comp long).const_mul C.ħ
  exact w.mul (moving_pop (initial i) ((modes C).valid i).1
    (fun t => ((running C seed (steps t)).valid i).1) ((modes C).valid i).2
    (running_base C seed long i) deep (C.row i ⬝ᵥ u))

theorem running_reset (B : ThermalBath) (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (u : Fin d → ℝ) :
    Tendsto (fun t => excessSignal (running C seed (steps t)) initial B depth u t)
      (𝓝[≠] 0) (𝓝 (B.kT * (u ⬝ᵥ ((modes C).form (modes C).entropyWeight *ᵥ u)))) := by
  rw [ArrayData.quadratic,Finset.mul_sum]
  unfold excessSignal
  apply tendsto_finsetSum
  intro i _
  simp only [contact_excess,mul_div_assoc,ArrayData.entropyWeight]
  rw [mul_right_comm (Response.contrast ((modes C).base i))]
  exact (moving_gain (initial i) ((modes C).valid i).1
    (fun t => ((running C seed (steps t)).valid i).1) ((modes C).valid i).2
    (running_base C seed long i) deep (C.row i ⬝ᵥ u)).const_mul _


/-- Each experiment runs finitely many controller steps before preparing its
contact word. The two lengths need no prescribed relative rate. -/
theorem running_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (running (design x) (start x) (steps t)) (seed x) (bath x) depth u t -
        ContactField.heat (running (design x) (start x) (steps t)) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => ContactField.heat (running (design x) (start x) (steps t)) (seed x) depth k t)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => excessSignal (running (design x) (start x) (steps t)) (seed x) (bath x) depth k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  let A := fun x => modes (design x)
  have flux' : ∀ x, ∀ k ∈ fan hd, Tendsto (ContactField.heat (A x) (seed x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k)) := by
    intro x k hk
    rw [← tendsto_nhds_unique (running_heat (seed x) (design x) (start x) long deep k)
      (flux x k hk)]
    exact energy_limit _ _ deep k
  have test' : ∀ x, ∃ u i, (A x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (A x) (seed x) (bath x) depth u t -
        ContactField.heat (A x) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    obtain ⟨u,i,hit,e⟩ := test x
    refine ⟨u,i,hit,?_⟩
    have lim := (running_reset (seed x) (design x) (start x) (bath x) long deep u).sub
      (running_heat (seed x) (design x) (start x) long deep u)
    have h := (excess_limit (A x) (seed x) (bath x) deep u).sub
      (energy_limit (A x) (seed x) deep u)
    exact (tendsto_nhds_unique lim e) ▸ h
  rw [← finite_field hd F A seed deep bath temp test' flux']
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have a := running_reset (seed x) (design x) (start x) (bath x) long deep k
  have b := excess_limit (A x) (seed x) (bath x) deep k
  exact ⟨fun h => (tendsto_nhds_unique a h) ▸ b,fun h => (tendsto_nhds_unique b h) ▸ a⟩


/-- The diagonal of the system is independent of the sign gate's residual. -/
theorem sign_diag (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) (i : Qubit) :
    signOutput hq k ρ i i = ρ i i := by
  simp only [signOutput,trMem,unchanged,Matrix.kroneckerMap_apply,mixture,diagonal_apply_eq,
    ← Finset.mul_sum,← Complex.ofReal_sum,ProbDist.sum_eq_one,Complex.ofReal_one,mul_one]

def signFlip (r : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun i => if i = 0 ∨ 0 ≤ r then 1 else -1

theorem flip_unit (r : ℝ) : (signFlip r)ᴴ * signFlip r = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    by_cases h : i = 0 ∨ 0 ≤ r <;> simp [signFlip,diagonal_conjTranspose,h]
  · simp [signFlip,diagonal_conjTranspose,e]

def flipLaw (r : ℝ) (hr : |r| ≤ 1) : ProbDist Bool where
  prob b := if b then |r| else 1-|r|
  nonneg b := by cases b <;> simp [hr]
  sum_eq_one := by simp

variable (R W : DensityMatrix Qubit)

theorem same_pinching (diag : ∀ i, W.mat i i = R.mat i i) :
    pinchDensity id W = pinchDensity id R := by
  apply DensityMatrix.ext
  ext i j
  by_cases h : i = j <;> simp [pinchDensity_mat,pinch_apply,h,diag]

theorem flip_decomposition (r : ℝ) (hr : |r| ≤ 1)
    (diag : ∀ i, W.mat i i = R.mat i i) (off : W.mat 1 0 = R.mat 1 0 * (r : ℂ)) :
    W = mixDensity (flipLaw r hr) (fun b => if b then unitaryConjDensity (flip_unit r) R
      else pinchDensity id R) := by
  have other : W.mat 0 1 = R.mat 0 1 * (r : ℂ) := by
    have e := congrArg (conj : ℂ → ℂ) off
    rw [map_mul,Complex.conj_ofReal] at e
    change star (W.mat 1 0) = star (R.mat 1 0) * (r : ℂ) at e
    rw [W.posSemidef.isHermitian.apply,R.posSemidef.isHermitian.apply] at e
    exact e
  apply DensityMatrix.ext
  ext i j
  simp only [mixDensity,Fintype.sum_bool,flipLaw,↓reduceIte,Bool.false_eq_true,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,pinchDensity_mat,pinch_apply,unitaryConjDensity,unitaryConj,
    signFlip,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  by_cases h : 0 ≤ r
  · fin_cases i <;> fin_cases j <;> simp [diag,off,other,h,abs_of_nonneg h] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [diag,off,other,h,abs_of_neg (not_le.mp h)] <;> ring


theorem residual_cost (r : ℝ) (hr : |r| ≤ 1)
    (diag : ∀ i, W.mat i i = R.mat i i) (off : W.mat 1 0 = R.mat 1 0 * (r : ℂ)) :
    vonNeumannEntropy (pinchDensity id W) - vonNeumannEntropy W ≤
      |r| * (vonNeumannEntropy (pinchDensity id R) - vonNeumannEntropy R) := by
  have a : pinchDensity id (unitaryConjDensity (flip_unit r) R) = pinchDensity id R := by
    apply same_pinching
    intro i
    by_cases h : i = 0 ∨ 0 ≤ r <;>
      simp [unitaryConjDensity,unitaryConj,signFlip,diagonal_conjTranspose,h]
  have b : pinchDensity id (pinchDensity id R) = pinchDensity id R :=
    same_pinching _ _ fun i => by simp [pinchDensity_mat,pinch_apply]
  rw [flip_decomposition R W r hr diag off]
  apply le_trans (pinch_gain_convex _ _ _)
  simp only [Fintype.sum_bool,flipLaw,↓reduceIte,Bool.false_eq_true,a,b,
    vonNeumann_unitaryConj,sub_self,mul_zero,add_zero,le_refl]


theorem sign_gap (k l : ℕ) (x : ℝ) :
    let g := ContactField.gain P hq l x
    let I := CutStationarity.mutualInfo (signJoint P hq k l x)
    0 ≤ g - I ∧ g - I ≤ |2 * collision q ^ k - 1| * g := by
  let A := classicalState (pair P hq l)
  let U := unitaryConjDensity (Response.unitary x) A
  let J := signJoint P hq k l x
  let V := margL J
  have a : margM J = classicalState (reservoir hq k) :=
    DensityMatrix.ext (fixed_aux Real.pi hq U)
  have e : vonNeumannEntropy J = vonNeumannEntropy (kronDensity U (classicalState (reservoir hq k))) :=
    vonNeumann_unitaryConj (unit k Real.pi) _
  have info : CutStationarity.mutualInfo J = vonNeumannEntropy V - vonNeumannEntropy U := by
    rw [CutStationarity.mutualInfo,a,e,entropy_kron]
    unfold V
    ring
  have diag : ∀ i, V.mat i i = U.mat i i := sign_diag hq k U.mat
  have off : V.mat 1 0 = U.mat 1 0 * ((2 * collision q ^ k - 1 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.ofReal_pow]
    exact coherence hq k U.mat
  have hr : |2 * collision q ^ k - 1| ≤ 1 := by
    obtain ⟨p,h⟩ := collision_bounds hq
    exact abs_le.mpr ⟨by linarith [pow_nonneg p k],by linarith [pow_le_one₀ p h.le (n := k)]⟩
  have g : ContactField.gain P hq l x =
      vonNeumannEntropy (pinchDensity id U) - vonNeumannEntropy U := by
    rw [show vonNeumannEntropy U = vonNeumannEntropy A from vonNeumann_unitaryConj _ _]
    rfl
  have z : ContactField.gain P hq l x - CutStationarity.mutualInfo J =
      vonNeumannEntropy (pinchDensity id V) - vonNeumannEntropy V := by
    rw [info,g,same_pinching U V diag]
    ring
  exact ⟨z.symm ▸ sub_nonneg.mpr (vonNeumann_pinch_ge id V),
    by rw [z,g]; exact residual_cost U V _ hr diag off⟩


theorem moving_information (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (i : Fin n) (a : ℝ) :
    Tendsto (fun t => CutStationarity.mutualInfo
      (signJoint P ((running C seed (steps t)).valid i).1 (C.extra i+2) (depth t) (t*a)) / t^2)
      (𝓝[≠] 0) (𝓝 (Response.contrast ((modes C).base i) * a^2 *
        (-Real.log ((modes C).base i)))) := by
  let k := C.extra i
  let f := fun t => (running C seed (steps t)).base i
  let p := fun t => ((running C seed (steps t)).valid i).1
  let g := fun t => ContactField.gain P (p t) (depth t) (t*a)
  let I := fun t => CutStationarity.mutualInfo (signJoint P (p t) (k+2) (depth t) (t*a))
  have lim := moving_gain P ((modes C).valid i).1 p ((modes C).valid i).2
    (running_base C seed long i) deep a
  have vanish : Tendsto (fun t => |2 * collision (f t) ^ (k+2) - 1|) (𝓝[≠] 0) (𝓝 0) := by
    have e := (residual_cont k).continuousAt.tendsto.comp ((convergent k (seed i)).comp long)
    rw [(rest k _).mpr (target_eq k)] at e
    simpa only [f,ArrayData.base,running,frequency_base C.kp,Function.comp_def,
      ContactField.residual,abs_zero,k] using e.abs
  have bound := vanish.mul lim
  rw [zero_mul] at bound
  have gap : Tendsto (fun t => (g t - I t) / t^2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound ?_ ?_
    · intro t
      exact div_nonneg (sign_gap P (p t) (k+2) (depth t) (t*a)).1 (sq_nonneg _)
    · intro t
      dsimp only
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (sign_gap P (p t) (k+2) (depth t) (t*a)).2 (sq_nonneg _)
  have e := lim.sub gap
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with t
  rw [sub_div,sub_sub_cancel]


theorem sign_flux_exact (extra : Fin n → ℕ) (depth : ℝ → ℕ) (u : Fin d → ℝ) :
    arrayFlux D initial extra depth u = ContactField.heat D initial depth u := by
  funext t
  unfold arrayFlux ContactField.heat
  apply Finset.sum_congr rfl
  intro i _
  have diag (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (l k : ℕ) (x : ℝ) :
      diagDist (margL (signJoint P hq k l x)) = observed P hq l x := by
    ext b
    simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
    exact congrArg Complex.re (sign_diag hq k
      (unitaryConj (rotate x) (classicalState (pair P hq l)).mat) b)
  rw [diag]

theorem running_correlations (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (u : Fin d → ℝ) :
    Tendsto (fun t => arraySignal (running C seed (steps t)) initial C.extra depth u t)
      (𝓝[≠] 0) (𝓝 (u ⬝ᵥ ((modes C).form (modes C).entropyWeight *ᵥ u))) := by
  rw [ArrayData.quadratic]
  unfold arraySignal
  apply tendsto_finsetSum
  intro i _
  rw [ArrayData.entropyWeight,mul_right_comm]
  exact moving_information (initial i) C seed long deep i (C.row i ⬝ᵥ u)


/-- Both sides of the comparison now use the same finite sign interaction.
The feedback need never attain an exact dephasing channel. -/
theorem gate_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (bath x).kT * arraySignal (running (design x) (start x) (steps t)) (seed x) (design x).extra depth u t -
        arrayFlux (running (design x) (start x) (steps t)) (seed x) (design x).extra depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => arrayFlux (running (design x) (start x) (steps t)) (seed x) (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (bath x).kT * arraySignal (running (design x) (start x) (steps t)) (seed x) (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [sign_flux_exact] at test flux
  have bridge (x : M) (u : Fin d → ℝ) :
      Tendsto (fun t => excessSignal (running (design x) (start x) (steps t)) (seed x)
        (bath x) depth u t - (bath x).kT * arraySignal (running (design x) (start x)
        (steps t)) (seed x) (design x).extra depth u t) (𝓝[≠] 0) (𝓝 0) := by
    have e := (running_reset (seed x) (design x) (start x) (bath x) long deep u).sub
      ((running_correlations (seed x) (design x) (start x) long deep u).const_mul (bath x).kT)
    rw [sub_self] at e
    exact e
  have check : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (running (design x) (start x) (steps t)) (seed x)
        (bath x) depth u t - ContactField.heat (running (design x) (start x) (steps t))
          (seed x) depth u t) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    obtain ⟨u,i,hit,e⟩ := test x
    refine ⟨u,i,hit,?_⟩
    simpa only [zero_add,sub_add_sub_cancel] using (bridge x u).add e
  rw [← running_field hd F design start long seed deep bath temp check flux]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  constructor
  · intro h
    simpa only [zero_add,sub_add_cancel] using (bridge x k).add h
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using h.sub (bridge x k)


end Drive

section Chart
open Filter Topology ThermalDigits ThermalDigits.ContactField ThermalDigits.ContactGeometry
open Geometry Geometry.ConformalTime Unification.Unruh InfiniteLadder LedgerFromRecords

variable {n : ℕ} (B : Design 4 n) (initial : Fin n → LadderState ℕ) (seed : Fin n → ℝ)
  (steps depth : ℝ → ℕ) {η c : ℝ}

def gateInfo (v : Vec 4) (t : ℝ) :=
  arraySignal (running B seed (steps t)) initial B.extra depth v t

def gateEnergy (v : Vec 4) (t : ℝ) :=
  arrayFlux (running B seed (steps t)) initial B.extra depth v t

variable {steps depth}

theorem gate_energy_limit (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (v : Vec 4) :
    Tendsto (gateEnergy B initial seed steps depth v) (𝓝[≠] 0)
      (𝓝 ((modes B).temperature * (v ⬝ᵥ (form B *ᵥ v)))) := by
  unfold gateEnergy
  simp only [sign_flux_exact,form,← Response.ArrayData.first_law]
  exact running_heat initial B seed long deep v

theorem origin_balance (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (p : ℝ) :
    (∀ v ∈ fan (by decide : 3 ≤ 4), Tendsto (gateInfo B initial seed steps depth v)
      (𝓝[≠] 0) (𝓝 (p * v 0 ^ 2))) ↔ Balanced B ∧ power B = p := by
  have sym : (e00 4).IsSymm := by ext i j; simp [e00,mul_comm]
  have law (v : Vec 4) (_ : IsNull v) : p * v 0 ^ 2 = v ⬝ᵥ ((p • e00 4) *ᵥ v) := by
    simpa using (quad_comb 0 p v).symm
  unfold gateInfo
  rw [fan_response (by decide : 3 ≤ 4) ((modes B).symmetric _) (sym.smul p)
    _ _ (running_correlations initial B seed long deep) law]
  constructor
  · rintro ⟨b,e⟩
    have h : form B = b • minkowskiMatrix 4 + p • e00 4 := sub_eq_iff_eq_add.mp e
    have w : power B = p := by
      rw [power,h,quad_comb,light.1,ContactGeometry.normalized]
      ring
    exact ⟨⟨b,by rw [w]; exact h⟩,w⟩
  · rintro ⟨⟨b,h⟩,rfl⟩
    exact ⟨b,sub_eq_iff_eq_add.mpr h⟩

theorem rest_test (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    Tendsto (gateEnergy B initial seed steps depth (basisVec 0)) (𝓝[≠] 0) (𝓝 0) ↔
      ∀ i, B.row i 0 = 0 := by
  have e := gate_energy_limit B initial seed long deep (basisVec 0)
  rw [basisVec_dotProduct_mulVec] at e
  have temp : 0 < (modes B).temperature :=
    div_pos (mul_pos B.hp B.kp) (by positivity)
  rw [← spatial_rows]
  constructor
  · exact fun h => (mul_eq_zero.mp (tendsto_nhds_unique e h)).resolve_left temp.ne'
  · intro h
    rwa [h,mul_zero] at e


/-- Only one direction is sampled over conformal time. -/
def timeSeries (steps depth : ℝ → ℕ) (η c : ℝ) (f : Profile) :=
  ∀ s : ℝ, let x : Vec 4 := fun i => if i = 0 then s else 0
           Tendsto (gateInfo B initial seed steps depth (Conformal.probe f x ray))
             (𝓝[≠] 0) (𝓝 (η * Conformal.area c f x ray))

theorem series_iff (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c) (f : Profile) :
    timeSeries B initial seed steps depth η c f ↔
      Conformal.Affine.Solves f (ContactGeometry.rate B η c) := by
  have lim (s : ℝ) :
      Tendsto (gateInfo B initial seed steps depth (Conformal.probe f (fun i => if i = 0 then s else 0) ray))
        (𝓝[≠] 0) (𝓝 (Real.exp (-2*f.1 s) * power B)) := by
    have e := running_correlations initial B seed long deep (Conformal.probe f (fun i => if i = 0 then s else 0) ray)
    rw [Conformal.probe,show (if (0:Fin 4) = 0 then s else 0) = s by simp,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add,
      show -f.1 s + -f.1 s = -2*f.1 s by ring] at e
    exact e
  constructor
  · intro test s
    have e := tendsto_nhds_unique (lim s) (test s)
    rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized,show (if (0:Fin 4) = 0 then s else 0) = s by simp] at e
    apply mul_left_cancel₀ (show 2*η*c ≠ 0 by positivity)
    rw [ContactGeometry.square B he hc]
    apply mul_left_cancel₀ (Real.exp_pos (-2*f.1 s)).ne'
    linear_combination -e
  · intro ode s
    dsimp only
    rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized,show (if (0:Fin 4) = 0 then s else 0) = s by simp,ode]
    convert lim s using 2
    rw [← ContactGeometry.square B he hc]
    ring


/-- The measured source comes from the metric variation of the raw
excitation response. This uses all probe directions, including timelike ones. -/
theorem chart_source (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (a : ℝ) (x : Vec 4) (S : FrameTensor) :
    (∃ A : FrameTensor, A.IsSymm ∧
      (∀ k : Vec 4, Tendsto (gateEnergy B initial seed steps depth
        (Conformal.probe (Conformal.linear a) x k)) (𝓝[≠] 0)
          (𝓝 (((modes B).κ * c) * (k ⬝ᵥ (A *ᵥ k))))) ∧ Variation A S) ↔ S = stressFromEnergy B c a (1/2) x := by
  let U := stressFromEnergy B c a 0 x
  have obs := (observed_iff B initial deep hc a x U).mpr rfl
  have lim (k : Vec 4) : Tendsto (gateEnergy B initial seed steps depth
        (Conformal.probe (Conformal.linear a) x k)) (𝓝[≠] 0)
          (𝓝 (((modes B).κ * c) * (k ⬝ᵥ (U *ᵥ k)))) := by
    let v := Conformal.probe (Conformal.linear a) x k
    have e := ContactField.energy_limit (modes B) initial deep v
    rw [Response.ArrayData.first_law] at e
    have h := obs.2 k
    rw [sign_flux_exact] at h
    rw [← tendsto_nhds_unique e h]
    exact gate_energy_limit B initial seed long deep v
  refine ⟨?_,fun h => ⟨U,obs.1,lim,(measured_variation B c a x _).mpr h⟩⟩
  rintro ⟨A,sym,data,var⟩
  have eq : A = U := polarized sym obs.1 fun k =>
    mul_left_cancel₀ (mul_pos (modes B).kp hc).ne' (tendsto_nhds_unique (data k) (lim k))
  rw [eq] at var
  exact (measured_variation B c a x _).mp var

theorem chart_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    {p : ℝ} (active : 0 < p) (f : Profile) (init : f.1 0 = 0)
    (scan : ∀ v ∈ fan (by decide : 3 ≤ 4), Tendsto (gateInfo B initial seed steps depth v)
      (𝓝[≠] 0) (𝓝 (p * v 0 ^ 2)))
    (resting : Tendsto (gateEnergy B initial seed steps depth (basisVec 0)) (𝓝[≠] 0) (𝓝 0))
    (series : timeSeries B initial seed steps depth η c f)
    (writes : ∃ R, Conformal.Affine.OnRay f R ∧ Conformal.Affine.Endless R) :
    let a := Real.sqrt (p / (2 * η * c))
    let S := stressFromEnergy B c a (1/2)
    f = Conformal.linear a ∧ Continuity B c a S ∧
      ∀ x : Vec 4, ConformalTime.einsteinL f 0 x = couplingConstant (modes B).ħ η • S x := by
  obtain ⟨bal,rfl⟩ := (origin_balance B initial seed long deep p).mp scan
  have ha : 0 < ContactGeometry.rate B η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
  have ode := (series_iff B initial seed long deep he hc f).mp series
  obtain rfl := (Conformal.Affine.selection f ha ode init).mp writes
  have obs := (from_variation_iff B initial deep hc (ContactGeometry.rate B η c) _).mpr rfl
  have cons := (variation_continuity B initial deep hc ha bal obs).mpr
    ((rest_test B initial seed long deep).mp resting)
  exact ⟨rfl,cons,(variation_field B initial deep he hc active bal obs cons).2.2⟩


theorem triad_tests (r : ℕ) (init : Fin 3 → LadderState ℕ) (start : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) :
    let D := triad r
    let f := Conformal.linear (ContactGeometry.rate D η c)
    0 < power D ∧ f.1 0 = 0 ∧
    (∀ v ∈ fan (by decide : 3 ≤ 4), Tendsto (gateInfo D init start steps depth v)
      (𝓝[≠] 0) (𝓝 (power D * v 0 ^ 2))) ∧
    Tendsto (gateEnergy D init start steps depth (basisVec 0)) (𝓝[≠] 0) (𝓝 0) ∧
    timeSeries D init start steps depth η c f ∧
    ∃ R, Conformal.Affine.OnRay f R ∧ Conformal.Affine.Endless R := by
  intro D f
  obtain ⟨eq,h⟩ := triad_form r
  have ha : 0 < ContactGeometry.rate D η c := Real.sqrt_pos.mpr (div_pos h (by positivity))
  have ode : Conformal.Affine.Solves f (ContactGeometry.rate D η c) := by
    intro t
    unfold f
    rw [Conformal.first,Conformal.second,sub_zero]
  have zero : f.1 0 = 0 := by simp [f,Conformal.linear]
  refine ⟨h,zero,(origin_balance D init start long deep _).mpr ⟨⟨_,eq⟩,rfl⟩,
    (rest_test D init start long deep).mpr ?_,(series_iff D init start long deep he hc f).mpr ode,
    (Conformal.Affine.selection f ha ode zero).mpr rfl⟩
  intro i
  simp [D,triad,basisVec]


open Conformal.Inference

def spatialFrame := minkowskiMatrix 4 + e00 4

variable (f : Profile) (g : ℝ) (y : Fin n → Fin 4 → ℝ → ℝ)

/-- Proposed coupling. One wave drives the spatial frame and every row
returns a current weighted by its energy response. -/
def FrameFlow : Prop :=
  (∀ j k t, HasDerivAt (fun s => wave f s * spatialFrame j k)
    (∑ i, B.row i j * y i k t) t) ∧
  ∀ i k t, HasDerivAt (y i k) (g * (modes B).energyWeight i * B.row i k * wave f t) t

theorem reverse_frame (ev : FrameFlow B f g y) :
    FrameFlow B (Conformal.Affine.reverse f) g (fun i k t => -y i k (-t)) := by
  constructor
  · intro j k t
    have e := (ev.1 j k (-t)).comp t (hasDerivAt_id' t).neg
    simpa [wave,Conformal.Affine.reverse,Function.comp_def,Finset.sum_neg_distrib] using! e
  · intro i k t
    have e := ((ev.2 i k (-t)).comp t (hasDerivAt_id' t).neg).neg
    simpa [wave,Conformal.Affine.reverse,Function.comp_def] using! e

theorem frame_sum (j k : Fin 4) (x : ℝ) :
    (∑ i, B.row i j * (g * (modes B).energyWeight i * B.row i k * x)) =
      g * (modes B).temperature * form B j k * x := by
  rw [form,Response.ArrayData.form,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Response.ArrayData.thermal,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  change _ = g * (modes B).temperature * ((modes B).entropyWeight i *
    (B.row i j * B.row i k)) * x
  ring

theorem frame_equation (ev : FrameFlow B f g y) (t : ℝ) :
    (f.d1.1 t ^ 2 - f.d1.d1.1 t) • spatialFrame =
      (g * (modes B).temperature) • form B := by
  ext j k
  have v : (fun s => velocity f s * spatialFrame j k) =
      fun s => ∑ i, B.row i j * y i k s :=
    funext fun s => ((wave_deriv f s).mul_const _).unique (ev.1 j k s)
  have d : HasDerivAt (fun s => ∑ i, B.row i j * y i k s)
      (∑ i, B.row i j * (g * (modes B).energyWeight i * B.row i k * wave f t)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (ev.2 i k t).const_mul _
  rw [← v,frame_sum] at d
  have h := ((velocity_deriv f t).mul_const (spatialFrame j k)).unique d
  rw [Conformal.Inference.acceleration,mul_right_comm] at h
  exact mul_right_cancel₀ (Real.exp_pos (-f.1 t)).ne' h

theorem frame_shape (ev : FrameFlow B f g y) (pos : 0 < g) :
    form B = power B • spatialFrame ∧
      ∀ t, f.d1.1 t ^ 2 - f.d1.d1.1 t = g * (modes B).temperature * power B := by
  have eq (t : ℝ) := congrArg (fun A : FrameTensor => ray ⬝ᵥ (A *ᵥ ray))
    (frame_equation B f g y ev t)
  have unit : ray ⬝ᵥ (spatialFrame *ᵥ ray) = 1 := by
    simpa [light.1,ContactGeometry.normalized,spatialFrame] using quad_comb 1 1 ray
  simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,unit,mul_one] at eq
  have temp := Conformal.Collective.temperature_pos (modes B)
  refine ⟨?_,eq⟩
  have h := frame_equation B f g y ev 0
  rw [eq,← smul_smul] at h
  exact (smul_right_injective _ (mul_pos pos temp).ne') h.symm


theorem flow_observations (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (ev : FrameFlow B f g y) (pos : 0 < g) :
    (∀ v ∈ fan (by decide : 3 ≤ 4), Tendsto (gateInfo B initial seed steps depth v)
      (𝓝[≠] 0) (𝓝 (power B * v 0 ^ 2))) ∧
    Tendsto (gateEnergy B initial seed steps depth (basisVec 0)) (𝓝[≠] 0) (𝓝 0) := by
  have shape := (frame_shape B f g y ev pos).1
  rw [spatialFrame,smul_add] at shape
  refine ⟨(origin_balance B initial seed long deep _).mpr ⟨⟨_,shape⟩,rfl⟩,
    (rest_test B initial seed long deep).mpr ((spatial_rows B).mp ?_)⟩
  rw [shape]
  simp [minkowskiMatrix,e00,ConformalFRW.δ]

theorem flow_area_iff (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) :
    timeSeries B initial seed steps depth η c f ↔
      2 * η * c * (g * (modes B).temperature) = 1 := by
  rw [series_iff B initial seed long deep he hc f]
  have e := (frame_shape B f g y ev pos).2
  constructor
  · intro ode
    apply mul_right_cancel₀ active.ne'
    rw [mul_assoc,← e 0,ode,ContactGeometry.square B he hc,one_mul]
  · intro h t
    apply mul_left_cancel₀ (show 2 * η * c ≠ 0 by positivity)
    rw [e,ContactGeometry.square B he hc,← mul_assoc,h,one_mul]


theorem flow_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (cal : 2 * η * c * (g * (modes B).temperature) = 1) (init : f.1 0 = 0)
    (writes : ∃ R, Conformal.Affine.OnRay f R ∧ Conformal.Affine.Endless R) :
    let a := ContactGeometry.rate B η c
    let S := stressFromEnergy B c a (1/2)
    timeSeries B initial seed steps depth η c f ∧
      f = Conformal.linear a ∧ Continuity B c a S ∧
      ∀ x : Vec 4, ConformalTime.einsteinL f 0 x = couplingConstant (modes B).ħ η • S x := by
  obtain ⟨scan,resting⟩ := flow_observations B initial seed f g y long deep ev pos
  have series := (flow_area_iff B initial seed f g y long deep he hc ev pos active).mpr cal
  exact ⟨series,chart_field B initial seed long deep he hc active f init scan resting series writes⟩

def currents (i : Fin n) (k : Fin 4) (t : ℝ) :=
  (g * (modes B).energyWeight i * B.row i k) *
    (velocity f t / (g * (modes B).temperature * power B))

theorem flow_realization (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame)
    (ode : ∀ t, f.d1.1 t ^ 2 - f.d1.d1.1 t = g * (modes B).temperature * power B) :
    FrameFlow B f g (currents B f g) := by
  have temp := Conformal.Collective.temperature_pos (modes B)
  have nonzero := (mul_pos (mul_pos pos temp) active).ne'
  constructor
  · intro j k t
    convert (wave_deriv f t).mul_const (spatialFrame j k) using 1
    unfold currents
    rw [frame_sum,shape,Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_right_comm,
      mul_div_cancel₀ _ nonzero]
  · intro i k t
    have d := ((velocity_deriv f t).div_const
      (g * (modes B).temperature * power B)).const_mul (g * (modes B).energyWeight i * B.row i k)
    rw [Conformal.Inference.acceleration,ode,mul_div_cancel_left₀ _ nonzero] at d
    exact d

theorem triad_flow (r : ℕ) (pos : 0 < g) :
    let B := triad r
    let a := Real.sqrt (g * (modes B).temperature * power B)
    let F := Conformal.linear a
    FrameFlow B F g (currents B F g) ∧
      ∃ R, Conformal.Affine.OnRay F R ∧ Conformal.Affine.Endless R := by
  intro B a F
  obtain ⟨shape,active⟩ := triad_form r
  have sq := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ode : Conformal.Affine.Solves F a := by
    intro t
    unfold F
    rw [Conformal.first,Conformal.second,sub_zero]
  have zero : F.1 0 = 0 := by simp [F,Conformal.linear]
  refine ⟨flow_realization B F g pos active ?_ ?_,
    (Conformal.Affine.selection F (Real.sqrt_pos.mpr sq) ode zero).mpr rfl⟩
  · rw [spatialFrame,smul_add]
    exact shape
  · intro t
    rw [ode,show a ^ 2 = _ from Real.sq_sqrt sq.le]


/-- A single area measurement calibrates the coupling. The frame law
propagates that calibration across the chart. -/
theorem one_area (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) (init : f.1 0 = 0) :
    Tendsto (gateInfo B initial seed steps depth ray) (𝓝[≠] 0)
      (𝓝 (η * Conformal.area c f 0 ray)) ↔ timeSeries B initial seed steps depth η c f := by
  rw [flow_area_iff B initial seed f g y long deep he hc ev pos active]
  have lim : Tendsto (gateInfo B initial seed steps depth ray) (𝓝[≠] 0) (𝓝 (power B)) :=
    running_correlations initial B seed long deep ray
  have eq : η * Conformal.area c f 0 ray =
      2 * η * c * (g * (modes B).temperature) * power B := by
    rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized,Pi.zero_apply,
      init,(frame_shape B f g y ev pos).2]
    simp
    ring
  rw [eq]
  constructor
  · intro test
    apply mul_right_cancel₀ active.ne'
    rw [one_mul]
    exact tendsto_nhds_unique test lim
  · intro h
    rw [h,one_mul]
    exact lim


/-- Weighted squared current in one column. The denominator is the
positive limiting energy response of the corresponding mode. -/
def currentLoad (k : Fin 4) (t : ℝ) :=
  ∑ i, y i k t ^ 2 / (modes B).energyWeight i

theorem current_change (ev : FrameFlow B f g y) {k : Fin 4} (hk : k ≠ 0) (t : ℝ) :
    currentLoad B y k t - currentLoad B y k 0 =
      g * (wave f t ^ 2 - wave f 0 ^ 2) := by
  have one : spatialFrame k k = 1 := by
    simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hk]
  have d (s : ℝ) : HasDerivAt (fun u => g * wave f u ^ 2 - currentLoad B y k u) 0 s := by
    have h : HasDerivAt (currentLoad B y k)
        (∑ i, 2 * g * wave f s * (B.row i k * y i k s)) s := by
      unfold currentLoad
      apply HasDerivAt.fun_sum
      intro i _
      convert ((ev.2 i k s).pow 2).div_const ((modes B).energyWeight i) using 1
      have := Conformal.Collective.energy_pos (modes B) i
      field_simp
      ring
    rw [← Finset.mul_sum] at h
    have w := ev.1 k k s
    simp only [one,mul_one] at w
    convert ((w.pow 2).const_mul g).sub h using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  linarith

/-- Some fixed bound is revisited arbitrarily far along the chosen direction. -/
def ReturnsBelow (k : Fin 4) : Prop :=
  ∃ L : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ currentLoad B y k t ≤ L

theorem wave_escape {a : ℝ} (ha : 0 < a) (ode : Conformal.Affine.Solves f a)
    (init : f.1 0 = 0) (below : f.d1.1 0 < a) :
    Tendsto (wave f) atTop atTop := by
  have grow : Tendsto (fun t : ℝ => a*t) atTop atTop :=
    tendsto_id.atTop_mul_const ha |>.congr (fun t => mul_comm t a)
  have climbs := (Real.tendsto_exp_atTop.comp grow).const_mul_atTop (sub_pos.mpr below)
  have falls := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).const_mul (a + f.d1.1 0)
  have both := falls.add_atTop climbs
  have scaled : Tendsto (fun t => 2 * a * wave f t) atTop atTop :=
    both.congr fun t => (Conformal.Affine.shape f ode init t).symm
  have z := scaled.const_mul_atTop (inv_pos.mpr (show 0 < 2 * a by positivity))
  simpa only [inv_mul_cancel_left₀ (show 2 * a ≠ 0 by positivity)] using z


theorem current_branch (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    ReturnsBelow B y k ↔ f = Conformal.linear
      (Real.sqrt (g * (modes B).temperature * power B)) := by
  let a := Real.sqrt (g * (modes B).temperature * power B)
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have ode : Conformal.Affine.Solves f a := by
    intro t
    rw [(frame_shape B f g y ev pos).2,show a ^ 2 = _ from Real.sq_sqrt p.le]
  constructor
  · rintro ⟨L,visit⟩
    apply Conformal.Affine.expanding f ha ode init
    by_contra! h
    have escape := wave_escape f ha ode init h
    have grow := (((escape.atTop_mul_atTop₀ escape).atTop_add (tendsto_const_nhds (x := -(wave f 0 ^ 2)))).const_mul_atTop pos)
    obtain ⟨T,after⟩ := eventually_atTop.1 (grow.eventually (eventually_gt_atTop (L - currentLoad B y k 0)))
    obtain ⟨t,ht,small⟩ := visit T
    have big := after t ht
    rw [← sq,← sub_eq_add_neg,← current_change B f g y ev hk] at big
    linarith
  · intro e
    refine ⟨currentLoad B y k 0,fun T => ⟨max T 0,le_max_left _ _,?_⟩⟩
    apply sub_nonpos.mp
    rw [current_change B f g y ev hk]
    apply mul_nonpos_of_nonneg_of_nonpos pos.le
    apply sub_nonpos.mpr
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [wave,init,Real.exp_le_exp,neg_le_neg_iff,e]
    exact mul_nonneg ha.le (le_max_right _ _)


theorem current_clock (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    ReturnsBelow B y k ↔ ∃ R, Conformal.Affine.OnRay f R ∧ Conformal.Affine.Endless R := by
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ode : Conformal.Affine.Solves f (Real.sqrt (g * (modes B).temperature * power B)) := by
    intro t
    rw [(frame_shape B f g y ev pos).2,Real.sq_sqrt p.le]
  rw [current_branch B f g y ev pos active init hk,
    Conformal.Affine.selection f (Real.sqrt_pos.mpr p) ode init]

def drawdown (k : Fin 4) (t : ℝ) := currentLoad B y k 0 - currentLoad B y k t

theorem finite_drawdown (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) (b : ℝ) :
    Tendsto (drawdown B y k) atTop (𝓝 b) ↔ ReturnsBelow B y k ∧ b = g := by
  have limit (visit : ReturnsBelow B y k) : Tendsto (drawdown B y k) atTop (𝓝 g) := by
    let a := Real.sqrt (g * (modes B).temperature * power B)
    have ha : 0 < a :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active)
    have grow : Tendsto (fun t : ℝ => a*t) atTop atTop :=
      tendsto_id.atTop_mul_const ha |>.congr (fun t => mul_comm t a)
    have fades : Tendsto (wave f) atTop (𝓝 0) := by
      rw [(current_branch B f g y ev pos active init hk).mp visit]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
    have e := (((fades.pow 2).const_sub 1).const_mul g)
    norm_num at e
    apply e.congr'
    filter_upwards with t
    have d := current_change B f g y ev hk t
    simp only [wave,init,neg_zero,Real.exp_zero,one_pow] at d
    unfold drawdown wave
    linarith
  constructor
  · intro test
    have visit : ReturnsBelow B y k := by
      refine ⟨currentLoad B y k 0 - (b-1),fun T => ?_⟩
      obtain ⟨t,h,l⟩ := ((eventually_ge_atTop T).and
        (test.eventually (lt_mem_nhds (show b-1 < b by linarith)))).exists
      refine ⟨t,h,?_⟩
      change b-1 < currentLoad B y k 0 - currentLoad B y k t at l
      linarith
    exact ⟨visit,tendsto_nhds_unique test (limit visit)⟩
  · rintro ⟨v,rfl⟩
    exact limit v


theorem current_criterion (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) (init : f.1 0 = 0)
    {k : Fin 4} (hk : k ≠ 0) :
    Tendsto (drawdown B y k) atTop (𝓝 ((2 * η * c * (modes B).temperature)⁻¹)) ↔
      (∃ R, Conformal.Affine.OnRay f R ∧ Conformal.Affine.Endless R) ∧
        timeSeries B initial seed steps depth η c f := by
  rw [finite_drawdown B f g y ev pos active init hk,
    current_clock B f g y ev pos active init hk,
    flow_area_iff B initial seed f g y long deep he hc ev pos active]
  have temp := Conformal.Collective.temperature_pos (modes B)
  rw [← one_div,div_eq_iff (by positivity),eq_comm (a := (1 : ℝ))]
  ring_nf

theorem current_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) (init : f.1 0 = 0)
    {k : Fin 4} (hk : k ≠ 0)
    (test : Tendsto (drawdown B y k) atTop (𝓝 ((2 * η * c * (modes B).temperature)⁻¹))) :
    let a := ContactGeometry.rate B η c
    let S := stressFromEnergy B c a (1/2)
    timeSeries B initial seed steps depth η c f ∧
      f = Conformal.linear a ∧ Continuity B c a S ∧
      ∀ x : Vec 4, ConformalTime.einsteinL f 0 x = couplingConstant (modes B).ħ η • S x := by
  obtain ⟨clock,series⟩ :=
    (current_criterion B initial seed f g y long deep he hc ev pos active init hk).mp test
  exact flow_field B initial seed f g y long deep he hc ev pos active
    ((flow_area_iff B initial seed f g y long deep he hc ev pos active).mp series) init clock

/-- Keeping the same oscillator design and contact rule, the future
branch supports every positive drawdown by varying only the gain. -/
theorem arbitrary_drawdown (r : ℕ) (pos : 0 < g) :
    let B := triad r
    ∃ (F : Profile) (Y : Fin 3 → Fin 4 → ℝ → ℝ),
      F.1 0 = 0 ∧ FrameFlow B F g Y ∧
      (∃ R, Conformal.Affine.OnRay F R ∧ Conformal.Affine.Endless R) ∧
      ∀ k : Fin 4, k ≠ 0 → Tendsto (drawdown B Y k) atTop (𝓝 g) := by
  intro D
  obtain ⟨ev,clock⟩ := triad_flow g r pos
  have zero : (Conformal.linear (Real.sqrt (g * (modes D).temperature * power D))).1 0 = 0 := by
    simp [Conformal.linear]
  refine ⟨_,_,zero,ev,clock,fun k hk => ?_⟩
  have active := (triad_form r).2
  exact (finite_drawdown D _ g _ ev pos active zero hk g).mpr
    ⟨(current_clock D _ g _ ev pos active zero hk).mpr clock,rfl⟩


open Conformal.Affine

def initialCurrent (k : Fin 4) := ∑ i, B.row i k * y i k 0

def clockRate := Real.sqrt (g * (modes B).temperature * power B)

def HasClock (F : Profile) := ∃ R, OnRay F R ∧ Endless R

theorem initial_projection (ev : FrameFlow B f g y) (init : f.1 0 = 0)
    {k : Fin 4} (hk : k ≠ 0) : initialCurrent B y k = -f.d1.1 0 := by
  have e := (ev.1 k k 0).unique ((wave_deriv f 0).mul_const (spatialFrame k k))
  simpa [initialCurrent,velocity,wave,init,spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hk] using e

theorem clock_sign (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    (HasClock f ↔ initialCurrent B y k = -clockRate B g) ∧
    (HasClock (Conformal.Affine.reverse f) ↔ initialCurrent B y k = clockRate B g) ∧
    |initialCurrent B y k| ≤ clockRate B g := by
  let a := clockRate B g
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have ode : Solves f a := by
    intro t
    rw [(frame_shape B f g y ev pos).2,show a ^ 2 = _ from Real.sq_sqrt p.le]
  have upper (F : Profile) (law : Solves F a) (z : F.1 0 = 0) :
      (HasClock F ↔ F.d1.1 0 = a) ∧ F.d1.1 0 ≤ a := by
    rw [HasClock,selection F ha law z]
    have h (e : a ≤ F.d1.1 0) : F.d1.1 0 = a := by
      rw [expanding F ha law z e,Conformal.first]
    exact ⟨⟨fun e => by rw [e,Conformal.first],fun e => expanding F ha law z e.ge⟩,
      le_of_not_gt fun e => e.ne (h e.le).symm⟩
  have fw := upper f ode init
  have bw := upper _ (reversed f ode) (by simp [Conformal.Affine.reverse,init])
  rw [reverse_first,neg_zero] at bw
  rw [initial_projection B f g y ev init hk,neg_inj]
  exact ⟨fw.1,bw.1,abs_le.mpr ⟨neg_le_neg fw.2,bw.2⟩⟩

theorem one_direction (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    (HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ↔
      initialCurrent B y k ^ 2 = g * (modes B).temperature * power B := by
  obtain ⟨fw,bw,_⟩ := clock_sign B f g y ev pos active init hk
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have e : clockRate B g ^ 2 = _ := Real.sq_sqrt p.le
  rw [fw,bw,← e,sq_eq_sq_iff_eq_or_eq_neg,or_comm]


variable (D : Design 4 3) (Y : Fin 3 → Fin 4 → ℝ → ℝ)

theorem minimal_load (ev : FrameFlow D f g Y) (pos : 0 < g) (active : 0 < power D)
    (init : f.1 0 = 0) (j : Fin 3) :
    initialCurrent D Y j.succ ^ 2 =
      (modes D).temperature * power D * currentLoad D Y j.succ 0 := by
  have shape := (frame_shape D f g Y ev pos).1
  rw [spatialFrame,smul_add] at shape
  have rows : ∀ i, D.row i 0 = 0 := by
    apply (spatial_rows D).mp
    rw [shape]
    simp [minkowskiMatrix,e00,ConformalFRW.δ]
  have axes := minimal_axes D active ⟨_,shape⟩ rows
  let z := fun i => Y i j.succ 0 / Real.sqrt ((modes D).entropyWeight i)
  have eq : (spatialBlock D)ᵀ *ᵥ z = initialCurrent D Y j.succ • basisVec j := by
    funext l
    have d := (ev.1 l.succ j.succ 0).unique ((wave_deriv f 0).mul_const _)
    change (∑ i, Real.sqrt ((modes D).entropyWeight i) * D.row i l.succ * z i) = _
    have cancel (i : Fin 3) : Real.sqrt ((modes D).entropyWeight i) * D.row i l.succ * z i =
        D.row i l.succ * Y i j.succ 0 := by
      have hp := Real.sqrt_pos.mpr ((modes D).positive_weight i)
      unfold z
      field_simp
    simp only [cancel,d,initial_projection D f g Y ev init (Fin.succ_ne_zero j)]
    by_cases h : l = j
    · subst l
      simp [basisVec,velocity,wave,init,spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ]
    · simp [basisVec,velocity,wave,init,spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,h]
  have norm : z ⬝ᵥ z = (modes D).temperature * currentLoad D Y j.succ 0 := by
    rw [dotProduct,currentLoad,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have p := (modes D).positive_weight i
    have t := Conformal.Collective.temperature_pos (modes D)
    rw [← sq,Response.ArrayData.thermal]
    unfold z
    rw [div_pow,Real.sq_sqrt p.le]
    field_simp
  have energy := congrArg (fun v => v ⬝ᵥ v) eq
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,axes,Matrix.smul_mulVec,
    Matrix.one_mulVec,smul_dotProduct,norm,smul_dotProduct,dotProduct_smul] at energy
  simp [basisVec,dotProduct,Pi.single_apply] at energy
  nlinarith


theorem minimal_clock (ev : FrameFlow D f g Y) (pos : 0 < g) (active : 0 < power D)
    (init : f.1 0 = 0) (j : Fin 3) :
    currentLoad D Y j.succ 0 ≤ g ∧
      ((HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ↔ currentLoad D Y j.succ 0 = g) ∧
      ¬ (HasClock f ∧ HasClock (Conformal.Affine.reverse f)) := by
  have temp := Conformal.Collective.temperature_pos (modes D)
  have p := mul_pos temp active
  have r : 0 < clockRate D g := Real.sqrt_pos.mpr (mul_pos (mul_pos pos temp) active)
  obtain ⟨fw,bw,le⟩ := clock_sign D f g Y ev pos active init (Fin.succ_ne_zero j)
  have h := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs,minimal_load f g D Y ev pos active init j,clockRate,
    Real.sq_sqrt (mul_pos (mul_pos pos temp) active).le] at h
  refine ⟨le_of_mul_le_mul_left (by linarith only [h]) p,?_,?_⟩
  · rw [one_direction D f g Y ev pos active init (Fin.succ_ne_zero j),
      minimal_load f g D Y ev pos active init j, mul_assoc g, mul_comm g, mul_right_inj' p.ne']
  · rw [fw,bw]
    rintro ⟨a,b⟩
    linarith

theorem initial_field (initial : Fin 3 → LadderState ℕ) (seed : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (ev : FrameFlow D f g Y) (pos : 0 < g)
    (active : 0 < power D) (init : f.1 0 = 0) (j : Fin 3)
    (full : currentLoad D Y j.succ 0 = g)
    (cal : 2 * η * c * (g * (modes D).temperature) = 1) :
    let F := if initialCurrent D Y j.succ < 0 then f else Conformal.Affine.reverse f
    let a := ContactGeometry.rate D η c
    let S := stressFromEnergy D c a (1/2)
    HasClock F ∧ ¬ HasClock (Conformal.Affine.reverse F) ∧
      timeSeries D initial seed steps depth η c F ∧ F = Conformal.linear a ∧
      Continuity D c a S ∧ ∀ x : Vec 4, ConformalTime.einsteinL F 0 x =
        couplingConstant (modes D).ħ η • S x := by
  have r : 0 < clockRate D g := Real.sqrt_pos.mpr
    (mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes D))) active)
  obtain ⟨_,which,excl⟩ := minimal_clock f g D Y ev pos active init j
  obtain ⟨fw,bw,_⟩ := clock_sign D f g Y ev pos active init (Fin.succ_ne_zero j)
  dsimp only
  split
  · next neg =>
    have h := (which.mpr full).resolve_right (fun b => by linarith [bw.mp b])
    exact ⟨h,fun b => excl ⟨h,b⟩,
      flow_field D initial seed f g Y long deep he hc ev pos active cal init h⟩
  · next nonneg =>
    have h := (which.mpr full).resolve_left (fun b => by linarith [fw.mp b])
    have rev := reverse_frame D f g Y ev
    have z : (Conformal.Affine.reverse f).1 0 = 0 := by simp [Conformal.Affine.reverse,init]
    have no := (minimal_clock _ g D _ rev pos active z j).2.2
    exact ⟨h,fun b => no ⟨h,b⟩,
      flow_field D initial seed _ g _ long deep he hc rev pos active cal z h⟩


/-- The same calibrated triad also supports a normalized, symmetric
solution with the entire area series but no endless clock either way. -/
theorem symmetric_no_clock (r : ℕ) (initial : Fin 3 → LadderState ℕ) (seed : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (pos : 0 < g)
    (cal : 2 * η * c * (g * (modes (triad r)).temperature) = 1) :
    let A := triad r
    let F := Conformal.Affine.symmetric (clockRate A g)
    let Z := currents A F g
    F.1 0 = 0 ∧ FrameFlow A F g Z ∧ (∀ j : Fin 3, currentLoad A Z j.succ 0 = 0) ∧
      timeSeries A initial seed steps depth η c F ∧
      ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F)) := by
  intro A F Z
  obtain ⟨shape,active⟩ := triad_form r
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes A))) active
  have zero : F.1 0 = 0 := by simp [F,Conformal.Affine.symmetric]
  have ev : FrameFlow A F g Z := by
    refine flow_realization A F g pos active ?_ ?_
    · rw [spatialFrame,smul_add]
      exact shape
    · intro t
      exact (symmetric_solves (clockRate A g) t).trans (Real.sq_sqrt p.le)
  have idle (j : Fin 3) : currentLoad A Z j.succ 0 = 0 := by
    simp [currentLoad,Z,currents,velocity,F,symmetric_first]
  refine ⟨zero,ev,idle,
    (flow_area_iff A initial seed F g Z long deep he hc ev pos active).mpr cal,?_⟩
  rw [(minimal_clock F g A Z ev pos active zero 0).2.1,idle]
  exact pos.ne


/-- Saturation at another time must use the local squared wave scale. -/
theorem persistent_deficit (ev : FrameFlow D f g Y) (pos : 0 < g) (active : 0 < power D)
    (init : f.1 0 = 0) (j : Fin 3) (t : ℝ) :
    g * wave f t ^ 2 - currentLoad D Y j.succ t = g - currentLoad D Y j.succ 0 ∧
    (currentLoad D Y j.succ t = g * wave f t ^ 2 ↔
      HasClock f ∨ HasClock (Conformal.Affine.reverse f)) := by
  have e := current_change D f g Y ev (Fin.succ_ne_zero j) t
  rw [show wave f 0 = 1 by simp [wave,init],one_pow] at e
  rw [(minimal_clock f g D Y ev pos active init j).2.1]
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

open PhaseOrbit.Retarded (affineClock clock_rate)

/-- Translate a solution in conformal time and renormalize its value at zero. -/
def recenter (F : Profile) (b : ℝ) : Profile :=
  ⟨fun t => F.1 (t-b) - F.1 (-b), (F.2.comp (contDiff_id.sub contDiff_const)).sub contDiff_const⟩

theorem recenter_first (F : Profile) (b t : ℝ) :
    (recenter F b).d1.1 t = F.d1.1 (t-b) := by
  have e := ((F.differentiable (t-b)).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const b)).sub_const (F.1 (-b))
  exact e.deriv.trans (by simp [ConformalTime.Profile.d1])

theorem recenter_solves {a : ℝ} (ode : Solves f a) (b : ℝ) :
    Solves (recenter f b) a := by
  intro t
  have d := (f.d1.differentiable (t-b)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const b)
  change _ - deriv (recenter f b).d1.1 t = _
  rw [funext (recenter_first f b)]
  have eq : deriv (fun s => f.d1.1 (s-b)) t = f.d1.d1.1 (t-b) :=
    d.deriv.trans (by simp [ConformalTime.Profile.d1])
  rw [eq,ode]

def turning (a b : ℝ) := recenter (Conformal.Affine.symmetric a) b

theorem finite_turn {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ¬ (HasClock (turning a b) ∨ HasClock (Conformal.Affine.reverse (turning a b))) := by
  have ode : Solves (turning a b) a := recenter_solves _ (symmetric_solves a) b
  have z : (turning a b).1 0 = 0 := by simp [turning,recenter]
  have stop : (turning a b).d1.1 b = 0 := by
    simp [turning,recenter_first,symmetric_first]
  rw [HasClock,HasClock,selection _ ha ode z,past _ ha ode z]
  rintro (e|e) <;> rw [e,Conformal.first] at stop <;> linarith


theorem turning_budget {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ≤ affineClock (turning a b) b := by
  let F := turning a b
  have above (t : ℝ) (ht : t ∈ Set.Icc 0 b) : 0 ≤ F.1 t := by
    change 0 ≤ -Real.log (Real.cosh (a*(t-b))) - -Real.log (Real.cosh (a * -b))
    rw [sub_nonneg,neg_le_neg_iff,← Real.cosh_neg (a*(t-b)),← Real.cosh_neg (a * -b)]
    apply Real.log_le_log (Real.cosh_pos _)
    have h : 0 ≤ -(a * (t-b)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr ht.2))
    have l : -(a * (t-b)) ≤ -(a * -b) := by nlinarith [ht.1]
    exact Real.cosh_strictMonoOn.monotoneOn h (h.trans l) l
  have mono : MonotoneOn (fun s => affineClock F s - s) (Set.Icc 0 b) := by
    have d (t : ℝ) := (clock_rate F t).sub (hasDerivAt_id' t)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (affineClock F - (fun x => x)) t
      rw [(d t).deriv]
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr
        (mul_nonneg (by norm_num) (above t (interior_subset ht))))
  have e := mono (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb
  simpa only [Conformal.Affine.origin,sub_zero,sub_nonneg] using e


theorem long_finite (r : ℕ) (initial : Fin 3 → LadderState ℕ) (seed : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (pos : 0 < g)
    (cal : 2 * η * c * (g * (modes (triad r)).temperature) = 1) (N : ℕ) :
    let A := triad r
    ∃ (F : Profile) (Z : Fin 3 → Fin 4 → ℝ → ℝ),
      F.1 0 = 0 ∧ FrameFlow A F g Z ∧
      timeSeries A initial seed steps depth η c F ∧
      ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F)) ∧
      (∀ j : Fin 3, ∀ t, currentLoad A Z j.succ t < g * wave F t ^ 2) ∧
      ∃ R : Metatime.RegisteredClock, OnRay F R ∧ R.channel.rate = 1 ∧ N ≤ R.count N := by
  intro A
  let a := clockRate A g
  let F := turning a N
  let Z := currents A F g
  obtain ⟨shape,active⟩ := triad_form r
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes A))) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have zero : F.1 0 = 0 := by simp [F,turning,recenter]
  have ev : FrameFlow A F g Z := by
    refine flow_realization A F g pos active ?_ ?_
    · rw [spatialFrame,smul_add]
      exact shape
    · intro t
      exact (recenter_solves _ (symmetric_solves a) N t).trans (Real.sq_sqrt p.le)
  have no := finite_turn ha N
  refine ⟨F,Z,zero,ev,(flow_area_iff A initial seed F g Z long deep he hc ev pos active).mpr cal,
    no,?_,registrar F ⟨1,one_pos⟩,ray_registrar _ _,rfl,Nat.le_floor ?_⟩
  · intro j t
    obtain ⟨diff,iff⟩ := persistent_deficit F g A Z ev pos active zero j t
    exact lt_of_le_of_ne (by linarith [(minimal_clock F g A Z ev pos active zero j).1])
      (fun h => no (iff.mp h))
  · apply le_trans _ (le_max_right _ _)
    simpa using turning_budget ha (Nat.cast_nonneg (α := ℝ) N)


/-- A long finite run constrains the deficit but cannot force it to zero. -/
theorem writes_bound (ev : FrameFlow D f g Y) (pos : 0 < g) (active : 0 < power D)
    (init : f.1 0 = 0) (j : Fin 3) (R : Metatime.RegisteredClock) (rayClock : OnRay f R)
    {t : ℝ} (ht : 0 ≤ t) :
    (R.count t : ℝ) * ((modes D).temperature * power D) *
      (g - currentLoad D Y j.succ 0) < 2 * clockRate D g * R.channel.rate := by
  let a := clockRate D g
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes D))) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have ode : Solves f a := by
    intro s
    rw [(frame_shape D f g Y ev pos).2,show a ^ 2 = _ from Real.sq_sqrt p.le]
  have span : (R.count t : ℝ) * (a - f.d1.1 0) < R.channel.rate := by
    by_cases h : f.d1.1 0 < a
    · exact (lt_div_iff₀ (sub_pos.mpr h)).mp (finite_writes f ode init h R rayClock ht)
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (le_of_not_gt h))) R.channel.rate_pos
  have factor : (modes D).temperature * power D * (g - currentLoad D Y j.succ 0) =
      (a - f.d1.1 0) * (a + f.d1.1 0) := by
    have e := minimal_load f g D Y ev pos active init j
    rw [initial_projection D f g Y ev init (Fin.succ_ne_zero j),neg_sq] at e
    have h : a ^ 2 = _ := Real.sq_sqrt p.le
    linarith
  rw [mul_assoc (R.count t : ℝ),factor]
  have m : (R.count t : ℝ) * (a - f.d1.1 0) * (a - f.d1.1 0) ≥ 0 := by
    rw [mul_assoc,← sq]
    positivity
  linarith only [m,mul_lt_mul_of_pos_left span ha]


/-- The measured excitation tensor at an arbitrary profile, before varying
the inverse metric. All directions, including timelike ones, enter here. -/
def rawResponse (c : ℝ) (x : Vec 4) : FrameTensor :=
  ((modes B).temperature * Real.exp (-2 * f.1 (x 0)) / ((modes B).κ * c)) • form B

def gateStress (c : ℝ) (x : Vec 4) := reverseTrace (rawResponse B f c x)

theorem profile_energy (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (x k : Vec 4) :
    Tendsto (gateEnergy B initial seed steps depth (Conformal.probe f x k)) (𝓝[≠] 0)
      (𝓝 (((modes B).κ * c) * (k ⬝ᵥ (rawResponse B f c x *ᵥ k)))) := by
  have e := gate_energy_limit B initial seed long deep (Conformal.probe f x k)
  rw [Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show -f.1 (x 0) + -f.1 (x 0) = -2*f.1 (x 0) by ring] at e
  rw [Conformal.probe,rawResponse,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  convert e using 2
  have := (modes B).kp
  field_simp

def GateSource (steps depth : ℝ → ℕ) (c : ℝ) (S : Vec 4 → FrameTensor) :=
  ∀ x, ∃ A : FrameTensor, A.IsSymm ∧
    (∀ k : Vec 4, Tendsto (gateEnergy B initial seed steps depth (Conformal.probe f x k))
      (𝓝[≠] 0) (𝓝 (((modes B).κ * c) * (k ⬝ᵥ (A *ᵥ k))))) ∧ Variation A (S x)

theorem profile_source (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (S : Vec 4 → FrameTensor) :
    GateSource B initial seed f steps depth c S ↔ S = gateStress B f c := by
  have sym (x : Vec 4) : (rawResponse B f c x).IsSymm := ((modes B).symmetric _).smul _
  constructor
  · intro test
    funext x
    obtain ⟨A,h,lim,var⟩ := test x
    have e : A = rawResponse B f c x := polarized h (sym x) fun k =>
      mul_left_cancel₀ (mul_pos (modes B).kp hc).ne' (tendsto_nhds_unique (lim k)
        (profile_energy B initial seed f long deep hc x k))
    rw [e] at var
    exact (variation_iff (sym x)).mp var
  · rintro rfl x
    exact ⟨_,sym x,profile_energy B initial seed f long deep hc x,(variation_iff (sym x)).mpr rfl⟩

def amplitude (c : ℝ) (x : Vec 4) :=
  (modes B).temperature * (Real.exp (-2 * f.1 (x 0)) * power B) / ((modes B).κ * c)

theorem stress_split (ev : FrameFlow B f g y) (pos : 0 < g) (c : ℝ) (x : Vec 4) :
    gateStress B f c x = (-(amplitude B f c x)/2) • minkowskiMatrix 4 +
      amplitude B f c x • e00 4 := by
  have h : rawResponse B f c x = amplitude B f c x • minkowskiMatrix 4 +
      amplitude B f c x • e00 4 := by
    rw [rawResponse,(frame_shape B f g y ev pos).1,smul_smul,spatialFrame,smul_add,amplitude]
    ring_nf
  rw [gateStress,reverseTrace,h,minkowskiTrace_comb]
  ext i j
  simp
  ring


theorem coupling_amplitude (he : 0 < η) (hc : 0 < c) (x : Vec 4) :
    couplingConstant (modes B).ħ η * amplitude B f c x =
      2 * Real.exp (-2 * f.1 (x 0)) * ContactGeometry.rate B η c ^ 2 := by
  rw [amplitude,couplingConstant,Response.ArrayData.temperature,
    ← ContactGeometry.square B he hc]
  have := (modes B).hp
  have := (modes B).kp
  field_simp

theorem profile_identity (ev : FrameFlow B f g y) (pos : 0 < g) (init : f.1 0 = 0)
    (he : 0 < η) (hc : 0 < c) (ode : Solves f (ContactGeometry.rate B η c)) (x : Vec 4) :
    einsteinL f (3 * (f.d1.1 0 ^ 2 - ContactGeometry.rate B η c ^ 2)) x =
      couplingConstant (modes B).ħ η • gateStress B f c x := by
  have link := coupling_amplitude B f he hc x
  have d := Conformal.TwoBranches.first_integral f ode init (x 0)
  rw [einsteinL,einstein_eq,stress_split B f g y ev pos,smul_add,smul_smul,smul_smul]
  norm_num at link d
  congr 2
  · norm_num
    linear_combination link / 2 - 3 * d + 2 * Real.exp (-(2 * f.1 (x 0))) * ode (x 0)
  · norm_num
    linear_combination -link + 2 * Real.exp (-(2 * f.1 (x 0))) * ode (x 0)

theorem profile_necessity (ev : FrameFlow B f g y) (pos : 0 < g)
    (he : 0 < η) (hc : 0 < c) (Λ : ℝ)
    (field : ∀ x : Vec 4, einsteinL f Λ x =
      couplingConstant (modes B).ħ η • gateStress B f c x) :
    Solves f (ContactGeometry.rate B η c) := by
  intro t
  let x : Vec 4 := fun _ => t
  have h := field x
  rw [einsteinL,einstein_eq,stress_split B f g y ev pos,smul_add,smul_smul,smul_smul,
    coupling_amplitude B f he hc x] at h
  have e := congrArg (fun A : FrameTensor => ray ⬝ᵥ (A *ᵥ ray)) h
  simp only [quad_comb,light.1,mul_zero,zero_add,ContactGeometry.normalized,
    one_pow,mul_one,x] at e
  norm_num at e
  exact e


def deficitTerm (j : Fin 3) :=
  -3 * ((modes D).temperature * power D) * (g - currentLoad D Y j.succ 0)

theorem deficit_field (initial : Fin 3 → LadderState ℕ) (seed : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (ev : FrameFlow D f g Y) (pos : 0 < g)
    (active : 0 < power D) (init : f.1 0 = 0) (j : Fin 3)
    {S : Vec 4 → FrameTensor} (obs : GateSource D initial seed f steps depth c S) (Λ : ℝ) :
    (∀ x : Vec 4, einsteinL f Λ x = couplingConstant (modes D).ħ η • S x) ↔
      (2 * η * c * (g * (modes D).temperature) = 1 ∧ Λ = deficitTerm g D Y j) := by
  rw [(profile_source D initial seed f long deep hc S).mp obs]
  have ok := (series_iff D initial seed long deep he hc f).symm.trans
    (flow_area_iff D initial seed f g Y long deep he hc ev pos active)
  have eq (ode : Solves f (ContactGeometry.rate D η c)) :
      3 * (f.d1.1 0 ^ 2 - ContactGeometry.rate D η c ^ 2) = deficitTerm g D Y j := by
    have e := minimal_load f g D Y ev pos active init j
    rw [initial_projection D f g Y ev init (Fin.succ_ne_zero j),neg_sq] at e
    have a := (frame_shape D f g Y ev pos).2 0
    rw [ode] at a
    rw [deficitTerm,e,a]
    ring
  constructor
  · intro h
    have ode := profile_necessity D f g Y ev pos he hc Λ h
    refine ⟨ok.mp ode,?_⟩
    have e := (h 0).trans (profile_identity D f g Y ev pos init he hc ode 0).symm
    rw [eq ode,einsteinL,einsteinL,add_right_inj] at e
    simpa [minkowskiMatrix] using congrArg (fun A : FrameTensor => A 0 0) e
  · rintro ⟨cal,rfl⟩ x
    rw [← eq (ok.mpr cal)]
    exact profile_identity D f g Y ev pos init he hc (ok.mpr cal) x

theorem term_clock (ev : FrameFlow D f g Y) (pos : 0 < g)
    (active : 0 < power D) (init : f.1 0 = 0) (j : Fin 3) :
    deficitTerm g D Y j ≤ 0 ∧
    (deficitTerm g D Y j = 0 ↔ HasClock f ∨ HasClock (Conformal.Affine.reverse f)) := by
  have temp := Conformal.Collective.temperature_pos (modes D)
  obtain ⟨load,iff,_⟩ := minimal_clock f g D Y ev pos active init j
  rw [deficitTerm,iff]
  have neg : -3 * ((modes D).temperature * power D) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (mul_pos temp active)
  exact ⟨mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr load),
    by rw [mul_eq_zero,or_iff_right neg.ne,sub_eq_zero,eq_comm]⟩


/-- A constant metric contribution is invisible to null rays and
shifts the cosmological term by exactly the corresponding amount. -/
theorem metric_shift (F : Profile) (S : Vec 4 → FrameTensor) (Λ α z : ℝ) :
    (∀ x : Vec 4, einsteinL F (Λ + α*z) x =
      α • (S x + z • minkowskiMatrix 4)) ↔
    (∀ x : Vec 4, einsteinL F Λ x = α • S x) := by
  simp only [einsteinL,add_smul,← add_assoc,smul_add,smul_smul,add_left_inj]

theorem finite_field_window (r : ℕ) (initial : Fin 3 → LadderState ℕ) (seed : Fin 3 → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (he : 0 < η) (hc : 0 < c) (pos : 0 < g)
    (cal : 2 * η * c * (g * (modes (triad r)).temperature) = 1) (N : ℕ) :
    let A := triad r
    ∃ (F : Profile) (Z : Fin 3 → Fin 4 → ℝ → ℝ) (S : Vec 4 → FrameTensor) (Λ : ℝ),
      FrameFlow A F g Z ∧ GateSource A initial seed F steps depth c S ∧
      (∀ x : Vec 4, einsteinL F Λ x = couplingConstant (modes A).ħ η • S x) ∧
      Λ < 0 ∧ (N : ℝ) * |Λ| < 6 * clockRate A g ∧
      ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F)) ∧
      ∃ R : Metatime.RegisteredClock, OnRay F R ∧ R.channel.rate = 1 ∧ N ≤ R.count N := by
  intro A
  obtain ⟨F,Z,init,ev,_,no,_,R,onRay,rate,count⟩ :=
    long_finite g r initial seed long deep he hc pos cal N
  have active := (triad_form r).2
  have obs := (profile_source A initial seed F long deep hc _).mpr rfl
  have field := (deficit_field F g A Z initial seed long deep he hc ev pos active init 0 obs
    (deficitTerm g A Z 0)).mpr ⟨cal,rfl⟩
  have h := term_clock F g A Z ev pos active init 0
  have neg := lt_of_le_of_ne h.1 (mt h.2.mp no)
  refine ⟨F,Z,_,_,ev,obs,field,neg,?_,no,R,onRay,rate,count⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (N : ℝ) ≤ R.count N by exact_mod_cast count) (abs_nonneg _))
  have b := writes_bound F g A Z ev pos active init 0 R onRay (Nat.cast_nonneg N)
  rw [rate,mul_one] at b
  rw [abs_of_neg neg,deficitTerm]
  linear_combination 3 * b


def invisible (z : Fin n → ℝ) := ∀ j : Fin 4, (∑ i, B.row i j * z i) = 0

def offsetCurrent (k : Fin 4) (i : Fin n) := y i k 0 - currents B f g i k 0

theorem current_split (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (k : Fin 4) :
    invisible B (offsetCurrent B f g y k) ∧
    ∀ i t, y i k t = currents B f g i k t + offsetCurrent B f g y k i := by
  obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
  have ref := flow_realization B f g pos active shape ode
  constructor
  · intro j
    simp only [offsetCurrent,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((ev.1 j k 0).unique (ref.1 j k 0))
  · intro i t
    have d (s : ℝ) : HasDerivAt (fun u => y i k u - currents B f g i k u) 0 s := by
      simpa only [sub_self] using! (ev.2 i k s).sub (ref.2 i k s)
    have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    exact (sub_eq_iff_eq_add'.mp h)

theorem shift_currents (ev : FrameFlow B f g y) {z : Fin 4 → Fin n → ℝ}
    (hz : ∀ k, invisible B (z k)) :
    FrameFlow B f g (fun i k t => y i k t + z k i) := by
  constructor
  · intro j k t
    simp only [mul_add,Finset.sum_add_distrib,hz k j,add_zero]
    exact ev.1 j k t
  · intro i k t
    exact (ev.2 i k t).add_const _

def hiddenLoad (k : Fin 4) :=
  ∑ i, (offsetCurrent B f g y k i)^2 / (modes B).energyWeight i

theorem load_split (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    {k : Fin 4} (hk : k ≠ 0) (t : ℝ) :
    currentLoad B y k t = hiddenLoad B f g y k +
      velocity f t ^ 2 / ((modes B).temperature * power B) := by
  obtain ⟨hz,split⟩ := current_split B f g y ev pos active k
  let z := offsetCurrent B f g y k
  let v := velocity f t
  let p := (modes B).temperature * power B
  have hp : 0 < p := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  have e (i : Fin n) :
      y i k t ^ 2 / (modes B).energyWeight i =
      z i ^ 2 / (modes B).energyWeight i + (v/p) * (B.row i k * y i k t) +
      (v/p) * (B.row i k * z i) := by
    have h : y i k t = (modes B).energyWeight i * B.row i k * (v/p) + z i := by
      rw [split]
      unfold currents v p z
      have temp := Conformal.Collective.temperature_pos (modes B)
      field_simp
    rw [h]
    have w := Conformal.Collective.energy_pos (modes B) i
    field_simp
    ring
  have eq : (∑ i, B.row i k * y i k t) = v := by
    have a := (ev.1 k k t).unique ((wave_deriv f t).mul_const (spatialFrame k k))
    simpa [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hk] using a
  change _ = (∑ i, z i ^ 2 / (modes B).energyWeight i) + v^2/p
  simp only [currentLoad,e,Finset.sum_add_distrib,← Finset.mul_sum,eq,
    show (∑ i, B.row i k * z i) = 0 from hz k]
  ring


def spatialRead : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.mulVecLin (Matrix.of fun j i => B.row i (Fin.succ j))

theorem hidden_dimension (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) :
    3 + Module.finrank ℝ (LinearMap.ker (spatialRead B)) = n := by
  have shape := (frame_shape B f g y ev pos).1
  have diag (j k : Fin 3) : form B j.succ k.succ = power B * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k := by
    rw [shape]
    by_cases h : j = k
    · subst k
      simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ]
    · simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,h]
  have onto : Function.Surjective (spatialRead B) := by
    intro w
    refine ⟨fun i => ∑ k : Fin 3, (modes B).entropyWeight i * B.row i k.succ *
      (w k / power B),?_⟩
    funext j
    change (∑ i, B.row i j.succ * ∑ k : Fin 3, (modes B).entropyWeight i * B.row i k.succ *
      (w k / power B)) = w j
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (k : Fin 3) :
        (∑ i, B.row i j.succ * ((modes B).entropyWeight i * B.row i k.succ *
          (w k / power B))) = form B j.succ k.succ * (w k / power B) := by
      rw [form,Response.ArrayData.form,Matrix.sum_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
      change _ = (modes B).entropyWeight i * (B.row i j.succ * B.row i k.succ) * _
      ring
    simp [h,diag,Matrix.one_apply]
    exact mul_div_cancel₀ _ active.ne'
  have rank := (spatialRead B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at rank
  simpa using rank

theorem extra_current (ev : FrameFlow B f g y) (pos : 0 < g) (many : 3 < n) :
    ∃ z, invisible B z ∧ z ≠ 0 := by
  have h : LinearMap.ker (spatialRead B) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using many)
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have shape := (frame_shape B f g y ev pos).1
  have rows : ∀ i, B.row i 0 = 0 := by
    apply (spatial_rows B).mp
    rw [shape]
    simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ]
  refine ⟨z,?_,nz⟩
  intro j
  cases j using Fin.cases with
  | zero => simp [rows]
  | succ k => exact congrFun (LinearMap.mem_ker.mp hz) k


theorem projected_load (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    (modes B).temperature * power B * (currentLoad B y k 0 - hiddenLoad B f g y k) =
      f.d1.1 0 ^ 2 := by
  rw [load_split B f g y ev pos active hk,add_sub_cancel_left,
    mul_div_cancel₀ _ (mul_pos (Conformal.Collective.temperature_pos (modes B)) active).ne']
  simp [velocity,wave,init]

theorem projected_clock (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (init : f.1 0 = 0) {k : Fin 4} (hk : k ≠ 0) :
    (HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ↔
      currentLoad B y k 0 - hiddenLoad B f g y k = g := by
  have p := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  rw [one_direction B f g y ev pos active init hk,initial_projection B f g y ev init hk,
    neg_sq,← projected_load B f g y ev pos active init hk,mul_assoc g,mul_comm g,
    mul_right_inj' p.ne']

theorem projected_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) (init : f.1 0 = 0)
    {k : Fin 4} (hk : k ≠ 0)
    {S : Vec 4 → FrameTensor} (obs : GateSource B initial seed f steps depth c S) (Λ : ℝ) :
    (∀ x : Vec 4, einsteinL f Λ x = couplingConstant (modes B).ħ η • S x) ↔
      (2 * η * c * (g * (modes B).temperature) = 1 ∧
       Λ = -3 * ((modes B).temperature * power B) *
        (g - (currentLoad B y k 0 - hiddenLoad B f g y k))) := by
  rw [(profile_source B initial seed f long deep hc S).mp obs]
  have ok := (series_iff B initial seed long deep he hc f).symm.trans
    (flow_area_iff B initial seed f g y long deep he hc ev pos active)
  have eq (ode : Solves f (ContactGeometry.rate B η c)) :
      3 * (f.d1.1 0 ^ 2 - ContactGeometry.rate B η c ^ 2) =
        -3 * ((modes B).temperature * power B) *
          (g - (currentLoad B y k 0 - hiddenLoad B f g y k)) := by
    have a := (frame_shape B f g y ev pos).2 0
    rw [ode] at a
    rw [← projected_load B f g y ev pos active init hk,a]
    ring
  constructor
  · intro h
    have ode := profile_necessity B f g y ev pos he hc Λ h
    refine ⟨ok.mp ode,?_⟩
    have e := (h 0).trans (profile_identity B f g y ev pos init he hc ode 0).symm
    rw [eq ode,einsteinL,einsteinL,add_right_inj] at e
    have z := congrArg (fun A : FrameTensor => A 0 0) e
    simp [minkowskiMatrix] at z
    linarith
  · rintro ⟨cal,rfl⟩ x
    rw [← eq (ok.mpr cal)]
    exact profile_identity B f g y ev pos init he hc (ok.mpr cal) x


/-- Any nonnegative extra squared load can be carried at the same profile
by adding a stationary mode in the kernel of the spatial readout. -/
theorem arbitrary_hidden (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (many : 3 < n) {L : ℝ} (nonneg : 0 ≤ L) :
    ∃ Y, FrameFlow B f g Y ∧ ∀ k, hiddenLoad B f g Y k = L := by
  obtain ⟨z,hz,nz⟩ := extra_current B f g y ev pos many
  let w := fun i => (modes B).energyWeight i
  let H := ∑ i, z i ^ 2 / w i
  have hp (i : Fin n) : 0 < w i := Conformal.Collective.energy_pos (modes B) i
  have posH : 0 < H := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (hp j).le)
      ⟨i,Finset.mem_univ _,div_pos (sq_pos_of_ne_zero hi) (hp i)⟩
  let a := Real.sqrt (L / H)
  have hidden : invisible B (fun i => a * z i) := by
    intro j
    simp only [mul_left_comm (B.row _ _) a,← Finset.mul_sum,hz j,mul_zero]
  obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
  have ref := flow_realization B f g pos active shape ode
  refine ⟨_,shift_currents B f g _ ref (z := fun _ i => a * z i) (fun _ => hidden),?_⟩
  intro k
  simp only [hiddenLoad,offsetCurrent,add_sub_cancel_left,mul_pow,mul_div_assoc,← Finset.mul_sum]
  change a^2 * H = L
  rw [show a^2 = L / H from Real.sq_sqrt (div_nonneg nonneg posH.le),div_mul_cancel₀ _ posH.ne']


/-- Rotate two spatial columns of the current remaining after subtracting
the profile-driven part. The time column and the third axis are unchanged. -/
def turnPair (a : ℝ) (z : Fin 4 → Fin n → ℝ) (k : Fin 4) (i : Fin n) :=
  if k = 1 then Real.cos a * z 1 i - Real.sin a * z 2 i
  else if k = 2 then Real.sin a * z 1 i + Real.cos a * z 2 i
  else z k i

theorem turn_add (a b : ℝ) (z : Fin 4 → Fin n → ℝ) :
    turnPair b (turnPair a z) = turnPair (a+b) z := by
  funext k i
  fin_cases k <;> norm_num [turnPair,Real.cos_add,Real.sin_add] <;> ring

theorem turn_undo (a : ℝ) (z : Fin 4 → Fin n → ℝ) :
    turnPair (-a) (turnPair a z) = z := by
  rw [turn_add,add_neg_cancel]
  funext k i
  fin_cases k <;> norm_num [turnPair]

theorem turn_invisible {z : Fin 4 → Fin n → ℝ} (hz : ∀ k, invisible B (z k))
    (a : ℝ) (k : Fin 4) : invisible B (turnPair a z k) := by
  intro j
  have e (b : ℝ) (l : Fin 4) : (∑ i, B.row i j * (b * z l i)) = 0 := by
    simp only [mul_left_comm (B.row _ _) b,← Finset.mul_sum,hz l j,mul_zero]
  by_cases h : k = 1
  · simp [turnPair,h,mul_sub,Finset.sum_sub_distrib,e]
  by_cases l : k = 2
  · simp [turnPair,l,mul_add,Finset.sum_add_distrib,e]
  simpa [turnPair,h,l] using hz k j

def spin (θ : ℝ → ℝ) (z : Fin 4 → Fin n → ℝ) (i : Fin n) (k : Fin 4) (t : ℝ) :=
  currents B f g i k t + turnPair (θ t) z k i

def visibleCurrent (j k : Fin 4) (t : ℝ) := ∑ i, B.row i j * y i k t

variable (θ : ℝ → ℝ) (z : Fin 4 → Fin n → ℝ)

theorem spin_readout (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (hz : ∀ k, invisible B (z k)) :
    visibleCurrent B (spin B f g θ z) = visibleCurrent B y := by
  funext j k t
  obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
  have ref := flow_realization B f g pos active shape ode
  simp only [visibleCurrent,spin,mul_add,Finset.sum_add_distrib,turn_invisible B hz (θ t) k j,
    add_zero]
  exact (ref.1 j k t).unique (ev.1 j k t)

theorem spin_load (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (hz : ∀ k, invisible B (z k)) {k : Fin 4} (hk : k ≠ 0) (t : ℝ) :
    currentLoad B (spin B f g θ z) k t =
      (∑ i, (turnPair (θ t) z k i)^2 / (modes B).energyWeight i) +
      velocity f t ^ 2 / ((modes B).temperature * power B) := by
  obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
  have ref := flow_realization B f g pos active shape ode
  have frozen := shift_currents B f g _ ref (turn_invisible B hz (θ t))
  have e := load_split B f g _ frozen pos active hk t
  simpa only [currentLoad,spin,hiddenLoad,offsetCurrent,add_sub_cancel_left] using e


theorem pair_load (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (hz : ∀ k, invisible B (z k)) (t : ℝ) :
    currentLoad B (spin B f g θ z) 1 t + currentLoad B (spin B f g θ z) 2 t =
      (∑ i, (z 1 i ^ 2 + z 2 i ^ 2) / (modes B).energyWeight i) +
      2 * (velocity f t ^ 2 / ((modes B).temperature * power B)) := by
  rw [spin_load B f g y θ z ev pos active hz (by decide : (1 : Fin 4) ≠ 0),
    spin_load B f g y θ z ev pos active hz (by decide : (2 : Fin 4) ≠ 0),
    add_add_add_comm,← Finset.sum_add_distrib,← two_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_div]
  congr 1
  norm_num [turnPair]
  linear_combination (z 1 i ^ 2 + z 2 i ^ 2) * Real.sin_sq_add_cos_sq (θ t)

/-- The added drive is the angular velocity times the quarter-turn
of the instantaneous offset from the canonical currents. -/
def torque (i : Fin n) (k : Fin 4) (t : ℝ) :=
  if k = 1 then -(y i 2 t - currents B f g i 2 t)
  else if k = 2 then y i 1 t - currents B f g i 1 t
  else 0

def DrivenFrame (ω : ℝ → ℝ) :=
  (∀ j k t, HasDerivAt (fun s => wave f s * spatialFrame j k) (visibleCurrent B y j k t) t) ∧
  ∀ i k t, HasDerivAt (y i k) (g * (modes B).energyWeight i * B.row i k * wave f t +
    ω t * torque B f g y i k t) t

theorem spin_law (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (hz : ∀ k, invisible B (z k)) {ω : ℝ → ℝ} (rate : ∀ t, HasDerivAt θ (ω t) t) :
    DrivenFrame B f g (spin B f g θ z) ω := by
  constructor
  · rw [spin_readout B f g y θ z ev pos active hz]
    exact ev.1
  intro i k t
  obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
  have ref := flow_realization B f g pos active shape ode
  have d : HasDerivAt (fun s => turnPair (θ s) z k i)
      (ω t * torque B f g (spin B f g θ z) i k t) t := by
    fin_cases k
    · simp [turnPair,torque]; exact hasDerivAt_const _ _
    · convert (((rate t).cos.mul_const (z 1 i)).sub ((rate t).sin.mul_const (z 2 i))) using 1
      · ext s; simp [turnPair]
      · norm_num [torque,spin,turnPair]; ring
    · convert (((rate t).sin.mul_const (z 1 i)).add ((rate t).cos.mul_const (z 2 i))) using 1
      · ext s; norm_num [turnPair]
      · norm_num [torque,spin,turnPair]; ring
    · norm_num [turnPair,torque]; exact hasDerivAt_const _ _
  exact (ref.2 i k t).add d


theorem stationary_iff (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (hz : ∀ k, invisible B (z k)) :
    FrameFlow B f g (spin B f g θ z) ↔
      ∀ t, turnPair (θ t) z = turnPair (θ 0) z := by
  constructor
  · intro old t
    funext k i
    have e := (current_split B f g _ old pos active k).2 i t
    simpa only [spin,offsetCurrent,add_sub_cancel_left,add_right_inj] using e
  · intro fixed
    obtain ⟨shape,ode⟩ := frame_shape B f g y ev pos
    have ref := flow_realization B f g pos active shape ode
    have eq : spin B f g θ z = fun i k t => currents B f g i k t + turnPair (θ 0) z k i := by
      funext i k t
      rw [spin,fixed t]
    rw [eq]
    exact shift_currents B f g _ ref (turn_invisible B hz (θ 0))

theorem hidden_oscillator (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (many : 3 < n) (mode : Fin n) :
    let w := (modes B).ω mode
    ∃ Z, DrivenFrame B f g Z (fun _ => w) ∧ visibleCurrent B Z = visibleCurrent B y ∧
      ¬ FrameFlow B f g Z ∧
      ∀ t, currentLoad B Z 1 t + currentLoad B Z 2 t =
        currentLoad B Z 1 0 + currentLoad B Z 2 0 +
          2 * g * (wave f t ^ 2 - wave f 0 ^ 2) := by
  intro w
  have hw : 0 < w := (modes B).wp mode
  obtain ⟨u,hu,ne⟩ := extra_current B f g y ev pos many
  let l := fun t => w * t
  let b := fun _ : Fin 4 => u
  have ok : ∀ k, invisible B (b k) := fun _ => hu
  have rate : ∀ t, HasDerivAt l w t := fun t => by simpa using (hasDerivAt_id' t).const_mul w
  refine ⟨spin B f g l b,spin_law B f g y l b ev pos active ok rate,
    spin_readout B f g y l b ev pos active ok,?_,?_⟩
  · intro old
    have h := (stationary_iff B f g y l b ev pos active ok).mp old (Real.pi / w)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have ueq := congrFun (congrFun h 1) i
    simp [l,mul_div_cancel₀ _ hw.ne',turnPair,b] at ueq
    exact hi (by simp; linarith)
  · intro t
    have e := pair_load B f g y l b ev pos active ok
    rw [e t,e 0]
    have h := current_change B f g y ev (by decide : (1 : Fin 4) ≠ 0) t
    rw [load_split B f g y ev pos active (by decide : (1 : Fin 4) ≠ 0) t,
        load_split B f g y ev pos active (by decide : (1 : Fin 4) ≠ 0) 0] at h
    linarith


theorem rotating_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B) (init : f.1 0 = 0)
    (hz : ∀ k, invisible B (z k)) {k : Fin 4} (hk : k ≠ 0)
    {S : Vec 4 → FrameTensor} (obs : GateSource B initial seed f steps depth c S) (Λ : ℝ) :
    let Z := spin B f g θ z
    ((HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ↔
      initialCurrent B Z k ^ 2 = g * (modes B).temperature * power B) ∧
    ((∀ x : Vec 4, einsteinL f Λ x = couplingConstant (modes B).ħ η • S x) ↔
      (2 * η * c * (g * (modes B).temperature) = 1 ∧
        Λ = 3 * (initialCurrent B Z k ^ 2 - g * (modes B).temperature * power B))) := by
  intro Z
  have eq : initialCurrent B Z k = initialCurrent B y k :=
    congrFun (congrFun (congrFun (spin_readout B f g y θ z ev pos active hz) k) k) 0
  rw [eq,projected_field B initial seed f g y long deep he hc ev pos active init hk obs Λ]
  refine ⟨one_direction B f g y ev pos active init hk,?_⟩
  rw [initial_projection B f g y ev init hk,neg_sq,← projected_load B f g y ev pos active init hk]
  ring_nf


/-- Weighted reflection for a single column of initial data. -/
def pairing (u v : Fin n → ℝ) :=
  ∑ i, u i * v i / (modes B).energyWeight i

def reflectColumn (v u : Fin n → ℝ) :=
  u - (2 * pairing B u v / pairing B v v) • v

theorem pair_sub (u v w : Fin n → ℝ) (a : ℝ) :
    pairing B (u - a • v) w = pairing B u w - a * pairing B v w := by
  simp only [pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sub_div,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,mul_div_assoc]

theorem pair_sym (u v : Fin n → ℝ) : pairing B u v = pairing B v u := by
  unfold pairing
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem pair_pos {v : Fin n → ℝ} (ne : v ≠ 0) : 0 < pairing B v v := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have p := Conformal.Collective.energy_pos (modes B)
  exact Finset.sum_pos' (fun j _ => div_nonneg (mul_self_nonneg _) (p j).le)
    ⟨i,Finset.mem_univ _,div_pos (mul_self_pos.mpr h) (p i)⟩

theorem reflect_twice (v : Fin n → ℝ) : Function.Involutive (reflectColumn B v) := by
  intro u
  by_cases hv : v = 0
  · simp [reflectColumn,hv]
  have p := pair_pos B hv
  unfold reflectColumn
  rw [pair_sub,div_mul_cancel₀ _ p.ne']
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflect_load (v u : Fin n → ℝ) :
    pairing B (reflectColumn B v u) (reflectColumn B v u) = pairing B u u := by
  by_cases hv : v = 0
  · simp [reflectColumn,hv]
  have p := pair_pos B hv
  unfold reflectColumn
  rw [pair_sub,pair_sym B u,pair_sym B v (u - _),pair_sub,pair_sub,pair_sym B v u]
  field_simp
  ring

theorem reflect_target (u v : Fin n → ℝ) (same : pairing B u u = pairing B v v) :
    reflectColumn B (u-v) u = v := by
  by_cases eq : u = v
  · simp [eq,reflectColumn]
  have p := pair_pos B (sub_ne_zero.mpr eq)
  have diff (x w z : Fin n → ℝ) : pairing B (x-w) z = pairing B x z - pairing B w z := by
    simpa using pair_sub B x w z 1
  have step : 2 * pairing B u (u-v) = pairing B (u-v) (u-v) := by
    rw [diff,pair_sym B u (u-v),pair_sym B v (u-v),diff,diff,pair_sym B v u,same]
    ring
  rw [reflectColumn,step,div_self p.ne',one_smul,sub_sub_cancel]


def frameStart (k : Fin 4) (i : Fin n) := y i k 0

def switchColumns (v u : Fin 4 → Fin n → ℝ) (k : Fin 4) :=
  if k = 0 then u k else reflectColumn B (v k) (u k)

theorem switch_laws (v : Fin 4 → Fin n → ℝ) :
    Function.Involutive (switchColumns B v) ∧
    ∀ u k, pairing B (switchColumns B v u k) (switchColumns B v u k) =
        pairing B (u k) (u k) := by
  constructor
  · intro u
    funext k
    by_cases h : k = 0
    · simp [switchColumns,h]
    · simpa [switchColumns,h] using reflect_twice B (v k) (u k)
  · intro u k
    by_cases h : k = 0
    · simp [switchColumns,h]
    · simpa [switchColumns,h] using reflect_load B (v k) (u k)

theorem switch_neg (v u : Fin 4 → Fin n → ℝ) :
    switchColumns B v (-u) = -switchColumns B v u := by
  funext k i
  by_cases h : k = 0
  · simp [switchColumns,h]
  · have e : pairing B (-u k) (v k) = -pairing B (u k) (v k) := by simp [pairing,neg_div]
    simp [switchColumns,h,reflectColumn,e]
    ring

/-- Boundary data only. The reflection is chosen from the two endpoint
states. It is not a continuous evolution under FrameFlow. -/
theorem boundary_exchange (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (many : 3 < n) :
    let a := clockRate B g
    let F := Conformal.Affine.symmetric a
    let G := Conformal.linear a
    let Y := currents B G g
    ∃ Z v, FrameFlow B F g Z ∧ FrameFlow B G g Y ∧
      (∀ k, k ≠ 0 → invisible B (frameStart Z k) ∧
        currentLoad B Z k 0 = g ∧ currentLoad B Y k 0 = g) ∧
      switchColumns B v (frameStart Z) = frameStart Y ∧
      switchColumns B v (-frameStart Z) = -frameStart Y ∧
      ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F)) ∧ HasClock G := by
  intro a F G Y
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < a := Real.sqrt_pos.mpr p
  have scaleSq : a^2 = g * (modes B).temperature * power B := Real.sq_sqrt p.le
  have shape := (frame_shape B f g y ev pos).1
  have zero : F.1 0 = 0 := by simp [F,Conformal.Affine.symmetric]
  have rest : F.d1.1 0 = 0 := by simp [F,symmetric_first]
  have z0 : G.1 0 = 0 := by simp [G,Conformal.linear]
  have moving : Solves G a := by intro t; simp [G,Conformal.first,Conformal.second]
  have run : FrameFlow B G g Y :=
    flow_realization B G g pos active shape fun t => (moving t).trans scaleSq
  have start := flow_realization B F g pos active shape fun t => (symmetric_solves a t).trans scaleSq
  obtain ⟨W,hw,load⟩ := arbitrary_hidden B F g _ start pos active many pos.le
  let z := fun k : Fin 4 => if k = 0 then (0 : Fin n → ℝ) else offsetCurrent B F g W k
  have hz (k : Fin 4) : invisible B (z k) := by
    by_cases h : k = 0
    · simp [z,h,invisible]
    · simpa [z,h] using (current_split B F g W hw pos active k).1
  let Z := fun i k t => currents B F g i k t + z k i
  have old : FrameFlow B F g Z := shift_currents B F g _ start hz
  have before (k : Fin 4) : frameStart Z k = z k := by
    funext i
    simp [frameStart,Z,currents,velocity,rest]
  have equal (k : Fin 4) (hk : k ≠ 0) : currentLoad B Z k 0 = g ∧ currentLoad B Y k 0 = g := by
    constructor
    · rw [load_split B F g Z old pos active hk]
      simpa [hiddenLoad,offsetCurrent,Z,z,hk,velocity,rest] using load k
    · rw [load_split B G g Y run pos active hk]
      have h : hiddenLoad B G g Y k = 0 := by simp [hiddenLoad,offsetCurrent,Y]
      rw [h,zero_add,velocity,wave,z0,neg_zero,Real.exp_zero,mul_one,neg_sq,
        show G.d1.1 0 = a from Conformal.first a 0,scaleSq,mul_assoc,
        mul_div_cancel_right₀ _ (mul_pos (Conformal.Collective.temperature_pos (modes B)) active).ne']
  let v := frameStart Z - frameStart Y
  have hit : switchColumns B v (frameStart Z) = frameStart Y := by
    funext k
    by_cases hk : k = 0
    · subst k
      have rows := (spatial_rows B).mp (by
        rw [shape]; simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ])
      funext i
      simp [switchColumns,z,Y,frameStart,currents,rows,Z,velocity,rest]
    · simp only [switchColumns,hk,↓reduceIte,v,Pi.sub_apply]
      apply reflect_target
      simpa only [pairing,frameStart,currentLoad,sq] using (equal k hk).1.trans (equal k hk).2.symm
  refine ⟨Z,v,old,run,fun k hk => ⟨by rw [before]; exact hz k,equal k hk⟩,hit,
    by rw [switch_neg,hit],?_,(selection G ha moving z0).mpr rfl⟩
  rw [HasClock,HasClock,selection F ha (symmetric_solves a) zero,past F ha (symmetric_solves a) zero]
  rintro (e|e) <;> rw [e,Conformal.first] at rest <;> linarith


/-- The gate source and a single cosmological term constrain a change
of initial data even when both branches separately solve the frame law. -/
theorem fixed_term_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (pos : 0 < g) (active : 0 < power B) (Λ : ℝ)
    {S : Vec 4 → FrameTensor} (obs : GateSource B initial seed f steps depth c S)
    (ev : FrameFlow B f g y) (init : f.1 0 = 0)
    (field : ∀ x : Vec 4, einsteinL f Λ x = couplingConstant (modes B).ħ η • S x) :
    (HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ↔ Λ = 0 := by
  have eq := ((projected_field B initial seed f g y long deep he hc ev pos active init
    (by decide : (1 : Fin 4) ≠ 0) obs Λ).mp field).2
  rw [projected_clock B f g y ev pos active init (by decide : (1 : Fin 4) ≠ 0),eq]
  have p := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  rw [mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) p.ne'),sub_eq_zero,eq_comm]

theorem switch_obstruction (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (pos : 0 < g) (active : 0 < power B) (Λ : ℝ)
    {F G : Profile} {Z Y : Fin n → Fin 4 → ℝ → ℝ}
    (old : FrameFlow B F g Z) (new : FrameFlow B G g Y)
    (initF : F.1 0 = 0) (initG : G.1 0 = 0)
    (no : ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F))) (yes : HasClock G)
    {S T : Vec 4 → FrameTensor} (left : GateSource B initial seed F steps depth c S)
    (right : GateSource B initial seed G steps depth c T) :
    ¬ ((∀ x : Vec 4, einsteinL F Λ x = couplingConstant (modes B).ħ η • S x) ∧
       (∀ x : Vec 4, einsteinL G Λ x = couplingConstant (modes B).ħ η • T x)) := by
  rintro ⟨hF,hG⟩
  apply no
  apply (fixed_term_clock B initial seed F g Z long deep he hc pos active Λ left old initF hF).mpr
  exact (fixed_term_clock B initial seed G g Y long deep he hc pos active Λ right new initG hG).mp
    (Or.inl yes)


/-- For a fixed cosmological term, the two metric offsets must pay
exactly for the change in squared initial slope. -/
theorem offset_required (he : 0 < η) (hc : 0 < c) (pos : 0 < g)
    {F G : Profile} {Z Y : Fin n → Fin 4 → ℝ → ℝ}
    (old : FrameFlow B F g Z) (new : FrameFlow B G g Y)
    (initF : F.1 0 = 0) (initG : G.1 0 = 0)
    (odeF : Solves F (ContactGeometry.rate B η c)) (odeG : Solves G (ContactGeometry.rate B η c))
    (z w : ℝ) :
    let α := couplingConstant (modes B).ħ η
    (∃ Λ : ℝ, (∀ x : Vec 4, einsteinL F Λ x = α • (gateStress B F c x + z • minkowskiMatrix 4)) ∧
      ∀ x : Vec 4, einsteinL G Λ x = α • (gateStress B G c x + w • minkowskiMatrix 4)) ↔
      α * (z-w) = 3 * (G.d1.1 0 ^ 2 - F.d1.1 0 ^ 2) := by
  intro α
  let L := fun (H : Profile) (u : ℝ) =>
    3 * (H.d1.1 0 ^ 2 - ContactGeometry.rate B η c ^ 2) + α*u
  have a := (metric_shift F (gateStress B F c) _ α z).mpr (profile_identity B F g Z old pos initF he hc odeF)
  have b := (metric_shift G (gateStress B G c) _ α w).mpr (profile_identity B G g Y new pos initG he hc odeG)
  have unique (H : Profile) {l m : ℝ} (h : einsteinL H l (0 : Vec 4) = einsteinL H m 0) :
      l = m := by
    rw [einsteinL,einsteinL,add_right_inj] at h
    simpa [minkowskiMatrix] using congrArg (fun A : FrameTensor => A 0 0) h
  constructor
  · rintro ⟨l,u,v⟩
    have e := unique F ((u 0).trans (a 0).symm)
    have h := unique G ((v 0).trans (b 0).symm)
    linarith
  · intro h
    have eq : L F z = L G w := by unfold L; linarith
    exact ⟨L F z,a,by rw [eq]; exact b⟩


/-- Proposed exchange law on the scalar frame velocity and one hidden
amplitude. The angular speed depends only on the current inverse scale. -/
def ExchangeLaw (a : ℝ) (h : ℝ → ℝ) :=
  (∀ t, HasDerivAt (velocity f) (a^2 * wave f t - 2*a*wave f t*h t) t) ∧
  ∀ t, HasDerivAt h (2*a*wave f t*velocity f t) t

variable {a : ℝ} {h : ℝ → ℝ}

def exchangeBalance (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  velocity f t ^ 2 + h t ^ 2 - a^2 * wave f t ^ 2

theorem exchange_conserved (law : ExchangeLaw f a h) (t : ℝ) :
    exchangeBalance f a h t = exchangeBalance f a h 0 := by
  have d (s : ℝ) : HasDerivAt (exchangeBalance f a h) 0 s := by
    convert (((law.1 s).pow 2).add ((law.2 s).pow 2)).sub
      (((wave_deriv f s).pow 2).const_mul (a^2)) using 1
    · rfl
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0

theorem exchange_reverse (law : ExchangeLaw f a h) :
    ExchangeLaw (Conformal.Affine.reverse f) a (fun t => h (-t)) := by
  have e : velocity (Conformal.Affine.reverse f) = fun t => -velocity f (-t) := by
    funext t
    rw [velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]
  constructor
  · intro t
    rw [e]
    simpa [wave,Conformal.Affine.reverse,Function.comp_def] using!
      ((law.1 (-t)).comp t (hasDerivAt_id' t).neg).neg
  · intro t
    rw [e]
    simpa [wave,Conformal.Affine.reverse,Function.comp_def] using!
      (law.2 (-t)).comp t (hasDerivAt_id' t).neg

def bounce (a : ℝ) : Profile :=
  ⟨fun t => -(Conformal.Affine.symmetric a).1 t,(Conformal.Affine.symmetric a).2.neg⟩

theorem bounce_first (a t : ℝ) :
    (bounce a).d1.1 t = -(Conformal.Affine.symmetric a).d1.1 t :=
  ((Conformal.Affine.symmetric a).differentiable t).hasDerivAt.neg.deriv

theorem bounce_square (a t : ℝ) :
    (bounce a).d1.1 t ^ 2 = a^2 * (1 - wave (bounce a) t ^ 2) := by
  rw [bounce_first,symmetric_first,wave]
  have z : (bounce a).1 t = Real.log (Real.cosh (a*t)) := neg_neg _
  rw [z,Real.exp_neg,Real.exp_log (Real.cosh_pos _)]
  field_simp
  linear_combination -a^2 * Real.cosh_sq_sub_sinh_sq (a*t)

theorem bounce_law (a : ℝ) :
    ExchangeLaw (bounce a) a (fun t => a * wave (bounce a) t ^ 2) := by
  constructor
  · intro t
    have d : (bounce a).d1.d1.1 t = -(Conformal.Affine.symmetric a).d1.d1.1 t := by
      change deriv (bounce a).d1.1 t = _
      rw [funext (bounce_first a)]
      exact ((Conformal.Affine.symmetric a).d1.differentiable t).hasDerivAt.neg.deriv
    have ode := symmetric_solves a t
    have z := bounce_square a t
    rw [bounce_first,neg_sq] at z
    apply (velocity_deriv (bounce a) t).congr_deriv
    rw [Conformal.Inference.acceleration,d,bounce_first,neg_sq]
    linear_combination 2 * wave (bounce a) t * z - wave (bounce a) t * ode
  · intro t
    convert ((wave_deriv (bounce a) t).pow 2).const_mul a using 1
    ring


def exchangeFlux (a : ℝ) (h : ℝ → ℝ) (t : ℝ) := -4*a*wave f t^2*h t

/-- Stress correction in units absorbing the gravitational coupling. -/
def exchangeStress (a : ℝ) (h : ℝ → ℝ) (x : Vec 4) :=
  (exchangeFlux f a h (x 0) + 3 * h (x 0)^2) • minkowskiMatrix 4 +
    exchangeFlux f a h (x 0) • e00 4

theorem exchange_continuity (law : ExchangeLaw f a h) (t : ℝ) :
    HasDerivAt (fun s => -3 * h s ^ 2)
      (-3 * f.d1.1 t * exchangeFlux f a h t) t := by
  convert ((law.2 t).pow 2).const_mul (-3) using 1
  unfold velocity exchangeFlux
  ring

theorem exchange_equation (law : ExchangeLaw f a h) (t : ℝ) :
    f.d1.1 t ^ 2 - f.d1.d1.1 t = a^2 - 2*a*h t := by
  have e := (velocity_deriv f t).unique (law.1 t)
  rw [Conformal.Inference.acceleration] at e
  apply mul_right_cancel₀ (show wave f t ≠ 0 from (Real.exp_pos _).ne')
  linear_combination e

theorem exchange_field (he : 0 < η) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (law : ExchangeLaw f a h)
    (scale : a = ContactGeometry.rate B η c) (x : Vec 4) :
    einsteinL f (3 * exchangeBalance f a h 0) x =
      couplingConstant (modes B).ħ η • gateStress B f c x + exchangeStress f a h x := by
  have split : gateStress B f c x = (-(amplitude B f c x)/2) • minkowskiMatrix 4 +
      amplitude B f c x • e00 4 := by
    have eq : rawResponse B f c x = amplitude B f c x • minkowskiMatrix 4 +
        amplitude B f c x • e00 4 := by
      rw [rawResponse,shape,smul_smul,spatialFrame,smul_add,amplitude]
      ring_nf
    rw [gateStress,reverseTrace,eq,minkowskiTrace_comb]
    ext i j
    simp
    ring
  have sqw : Real.exp (-2*f.1 (x 0)) = wave f (x 0) ^ 2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  have link := coupling_amplitude B f he hc x
  rw [← scale,sqw] at link
  have e := exchange_equation f law (x 0)
  rw [← exchange_conserved f law (x 0),einsteinL,einstein_eq,split,smul_add,smul_smul,
    smul_smul,exchangeStress,add_add_add_comm,← add_smul,← add_smul,exchangeBalance,
    velocity,exchangeFlux,sqw]
  norm_num
  congr 2
  · linear_combination link / 2 + 2 * wave f (x 0) ^ 2 * e
  · linear_combination -link + 2 * wave f (x 0) ^ 2 * e


theorem bounce_clocks (a : ℝ) :
    HasClock (bounce a) ∧ HasClock (Conformal.Affine.reverse (bounce a)) := by
  have even : Conformal.Affine.reverse (bounce a) = bounce a := by
    apply Subtype.ext
    funext t
    simp [Conformal.Affine.reverse,bounce,Conformal.Affine.symmetric]
  rw [even,and_self]
  let F := bounce a
  have mono : Monotone (fun s => affineClock F s - s) := by
    have d (t : ℝ) := (clock_rate F t).sub (hasDerivAt_id' t)
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    change 0 ≤ deriv (affineClock F - (fun x => x)) t
    rw [(d t).deriv]
    have p : 0 ≤ F.1 t := by
      simpa [F,bounce,Conformal.Affine.symmetric] using Real.log_nonneg (Real.one_le_cosh (a*t))
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨registrar F ⟨1,one_pos⟩,ray_registrar _ _,fun n =>
    ⟨n,by positivity,Nat.le_floor ?_⟩⟩
  apply le_trans _ (le_max_right _ _)
  have e := mono (Nat.cast_nonneg (α := ℝ) n)
  simpa [Conformal.Affine.origin] using e

theorem bounce_stress (he : 0 < η) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (scale : a = ContactGeometry.rate B η c)
    (x : Vec 4) :
    einsteinL (bounce a) 0 x =
      couplingConstant (modes B).ħ η • gateStress B (bounce a) c x +
        (-a^2 * wave (bounce a) (x 0)^4) • (minkowskiMatrix 4 + (4 : ℝ) • e00 4) := by
  have e := exchange_field B (bounce a) he hc shape (bounce_law a) scale x
  have z : wave (bounce a) 0 = 1 := by simp [wave,bounce,Conformal.Affine.symmetric]
  have zero : exchangeBalance (bounce a) a (fun t => a * wave (bounce a) t ^ 2) 0 = 0 := by
    simp [exchangeBalance,velocity,z,bounce_first,symmetric_first]
  rw [zero,mul_zero] at e
  rw [e,add_right_inj,exchangeStress,exchangeFlux,smul_add,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem bounce_negative (ha : 0 < a) (hc : 0 < c) :
    Conformal.area c (bounce a) 0 ray < 0 := by
  rw [Conformal.focus _ _ _ _ light,exchange_equation _ (bounce_law a),
    ContactGeometry.normalized,Pi.zero_apply]
  have z : wave (bounce a) 0 = 1 := by simp [wave,bounce,Conformal.Affine.symmetric]
  rw [z]
  apply mul_neg_of_pos_of_neg hc
  apply mul_neg_of_neg_of_pos _ (by norm_num)
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)


/-- The extra source at the turn has negative energy density in the
chosen frame, in units absorbing the gravitational coupling. -/
theorem bounce_density (ha : 0 < a) :
    exchangeStress (bounce a) a (fun t => a * wave (bounce a) t ^ 2) 0 0 0 < 0 := by
  have z : wave (bounce a) 0 = 1 := by simp [wave,bounce,Conformal.Affine.symmetric]
  simp [exchangeStress,exchangeFlux,minkowskiMatrix,e00,ConformalFRW.δ,z]
  nlinarith


/-- The extra contribution to the null contraction is also the precise
shortfall in the area comparison with sign-gate correlations. -/
theorem exchange_area (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (law : ExchangeLaw f a h)
    (scale : a = ContactGeometry.rate B η c) (x k : Vec 4) (hk : IsNull k) :
    Tendsto (gateInfo B initial seed steps depth (Conformal.probe f x k)) (𝓝[≠] 0)
      (𝓝 (η * Conformal.area c f x k - η*c*(k ⬝ᵥ (exchangeStress f a h x *ᵥ k)))) := by
  have bal : ContactGeometry.Balanced B := ⟨power B,by rw [shape,spatialFrame,smul_add]⟩
  have lim := running_correlations initial B seed long deep (Conformal.probe f x k)
  change Tendsto _ _ (𝓝 (Conformal.probe f x k ⬝ᵥ (form B *ᵥ Conformal.probe f x k))) at lim
  rw [Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add,
    show -f.1 (x 0) + -f.1 (x 0) = -2*f.1 (x 0) by ring,(cone B).mp bal k hk] at lim
  have sqw : Real.exp (-2*f.1 (x 0)) = wave f (x 0) ^ 2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  rw [Conformal.focus _ _ _ _ hk,exchange_equation f law,exchangeStress,quad_comb,hk.1,
    exchangeFlux,sqw]
  rw [sqw,← ContactGeometry.square B he hc,← scale] at lim
  convert lim using 2
  · rfl
  ring


def responseScale := (modes B).temperature * power B

def columnMode (k : Fin 4) (i : Fin n) :=
  (modes B).energyWeight i * B.row i k / responseScale B

def unitHidden (u : Fin n → ℝ) :=
  invisible B u ∧ responseScale B * pairing B u u = 1

theorem unit_exists (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (many : 3 < n) : ∃ u, unitHidden B u := by
  obtain ⟨v,hv,ne⟩ := extra_current B f g y ev pos many
  have p := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  have w := pair_pos B ne
  let b := Real.sqrt ((responseScale B * pairing B v v)⁻¹)
  refine ⟨b • v,?_,?_⟩
  · intro j
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (B.row _ _) b,← Finset.mul_sum,hv j,mul_zero]
  · have eq : pairing B (b • v) (b • v) = b^2 * pairing B v v := by
      unfold pairing
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have q : 0 < responseScale B * pairing B v v := mul_pos p w
    rw [eq,show b^2 = _ from Real.sq_sqrt (inv_pos.mpr q).le,
      mul_left_comm,inv_mul_cancel₀ q.ne']

theorem mode_read (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (j k : Fin 4) :
    (∑ i, B.row i j * columnMode B k i) = spatialFrame j k := by
  have p := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  have e := frame_sum B 1 j k (responseScale B)⁻¹
  rw [shape,Matrix.smul_apply,smul_eq_mul,one_mul,← mul_assoc,mul_right_comm,
    show (modes B).temperature * power B = responseScale B from rfl,
    mul_inv_cancel₀ (show responseScale B ≠ 0 from p.ne'),one_mul] at e
  simpa only [one_mul,div_eq_mul_inv,columnMode] using e

theorem mode_pair (active : 0 < power B) (k : Fin 4) (v : Fin n → ℝ) :
    responseScale B * pairing B (columnMode B k) v = ∑ i, B.row i k * v i := by
  have p : 0 < responseScale B :=
    mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  rw [pairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := Conformal.Collective.energy_pos (modes B) i
  rw [columnMode]
  field_simp

variable {u : Fin n → ℝ}

def composeModes (u : Fin n → ℝ) (k : Fin 4) (v b : ℝ) (i : Fin n) :=
  v * columnMode B k i + b * u i

theorem visible_modes (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (j k : Fin 4) (v b : ℝ) :
    (∑ i, B.row i j * composeModes B u k v b i) = v * spatialFrame j k := by
  simp only [composeModes,mul_add,mul_left_comm (B.row _ _) v,mul_left_comm (B.row _ _) b,
    Finset.sum_add_distrib,← Finset.mul_sum,mode_read B active shape,unit.1 j,mul_zero,add_zero]

theorem hidden_modes (active : 0 < power B) (unit : unitHidden B u) (k : Fin 4) (v b : ℝ) :
    responseScale B * pairing B (composeModes B u k v b) u = b := by
  have e : pairing B (composeModes B u k v b) u =
      v * pairing B (columnMode B k) u + b * pairing B u u := by
    simp only [pairing,composeModes,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e,mul_add,mul_left_comm _ v,mul_left_comm _ b,mode_pair B active,unit.1 k,
    unit.2,mul_one,mul_zero,zero_add]


def hiddenRead (u : Fin n → ℝ) (t : ℝ) :=
  responseScale B * pairing B (fun i => y i 1 t) u

/-- Only the inverse scale and the array currents enter the right hand side.
The first spatial column supplies both scalar projections. -/
def ArrayExchange (a : ℝ) (u : Fin n → ℝ) :=
  (∀ j k t, HasDerivAt (fun s => wave f s * spatialFrame j k) (visibleCurrent B y j k t) t) ∧
  ∀ i k t, HasDerivAt (y i k)
    (composeModes B u k (a^2 * wave f t - 2*a*wave f t*hiddenRead B y u t)
      (2*a*wave f t*visibleCurrent B y 1 1 t) i) t

def liftExchange (u : Fin n → ℝ) (h : ℝ → ℝ) (i : Fin n) (k : Fin 4) (t : ℝ) :=
  composeModes B u k (velocity f t) (h t) i

theorem lift_law (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (law : ExchangeLaw f a h) :
    ArrayExchange B f (liftExchange B f u h) a u ∧ hiddenRead B (liftExchange B f u h) u = h := by
  have hide : hiddenRead B (liftExchange B f u h) u = h :=
    funext fun t => hidden_modes B active unit 1 (velocity f t) (h t)
  have read (j k t) : visibleCurrent B (liftExchange B f u h) j k t =
      velocity f t * spatialFrame j k := visible_modes B active shape unit j k _ _
  refine ⟨⟨?_,?_⟩,hide⟩
  · intro j k t
    rw [read]
    exact (wave_deriv f t).mul_const _
  · intro i k t
    rw [hide,read,show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one]
    exact ((law.1 t).mul_const (columnMode B k i)).add ((law.2 t).mul_const (u i))

theorem array_reduction (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u) :
    ExchangeLaw f a (hiddenRead B y u) := by
  have one : spatialFrame 1 1 = 1 := by norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ]
  have proj (t : ℝ) : visibleCurrent B y 1 1 t = velocity f t := by
    have e := (run.1 1 1 t).unique ((wave_deriv f t).mul_const (spatialFrame 1 1))
    rwa [one,mul_one] at e
  constructor
  · intro t
    rw [← funext proj]
    have d := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (run.2 i 1 t).const_mul (B.row i 1))
    rw [visible_modes B active shape unit 1 1,one,mul_one] at d
    exact d
  · intro t
    have d := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((run.2 i 1 t).mul_const (u i)).div_const ((modes B).energyWeight i))).const_mul
        (responseScale B)
    refine d.congr_deriv ?_
    exact (hidden_modes B active unit 1 _ _).trans (by rw [proj])


theorem lift_load (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (h : ℝ → ℝ) {k : Fin 4} (hk : k ≠ 0) (t : ℝ) :
    responseScale B * currentLoad B (liftExchange B f u h) k t =
      velocity f t ^ 2 + h t ^ 2 := by
  let m := composeModes B u k (velocity f t) (h t)
  have e : currentLoad B (liftExchange B f u h) k t =
      velocity f t * pairing B (columnMode B k) m + h t * pairing B m u := by
    simp only [currentLoad,pairing,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold m liftExchange composeModes
    ring
  have one : spatialFrame k k = 1 := by simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hk]
  rw [e,mul_add,mul_left_comm _ (velocity f t),mul_left_comm _ (h t),mode_pair B active,
    hidden_modes B active unit,visible_modes B active shape unit,one,mul_one,sq,sq]

theorem array_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u) (scale : a = ContactGeometry.rate B η c)
    {S : Vec 4 → FrameTensor} (obs : GateSource B initial seed f steps depth c S) :
    let H := hiddenRead B y u
    (∀ x : Vec 4, einsteinL f (3 * exchangeBalance f a H 0) x =
      couplingConstant (modes B).ħ η • S x + exchangeStress f a H x) ∧
    ∀ x k : Vec 4, IsNull k →
      Tendsto (gateInfo B initial seed steps depth (Conformal.probe f x k)) (𝓝[≠] 0)
        (𝓝 (η * Conformal.area c f x k - η*c*(k ⬝ᵥ (exchangeStress f a H x *ᵥ k)))) := by
  have law := array_reduction B f y active shape unit run
  rw [(profile_source B initial seed f long deep hc S).mp obs]
  exact ⟨exchange_field B f he hc shape law scale,
    exchange_area B initial seed f long deep he hc shape law scale⟩

theorem array_bounce (ev : FrameFlow B f g y) (pos : 0 < g) (active : 0 < power B)
    (many : 3 < n) :
    ∃ (u : Fin n → ℝ) (Y : Fin n → Fin 4 → ℝ → ℝ),
      unitHidden B u ∧ ArrayExchange B (bounce a) Y a u ∧
      (∀ t, hiddenRead B Y u t = a * wave (bounce a) t ^ 2) ∧
      (∀ k : Fin 4, k ≠ 0 → ∀ t, responseScale B * currentLoad B Y k t =
        a ^ 2 * wave (bounce a) t ^ 2) ∧
      ¬ FrameFlow B (bounce a) g Y := by
  obtain ⟨u,unit⟩ := unit_exists B f g y ev pos active many
  have shape := (frame_shape B f g y ev pos).1
  obtain ⟨run,read⟩ := lift_law B (bounce a) active shape unit (bounce_law a)
  refine ⟨u,_,unit,run,congrFun read,?_,?_⟩
  · intro k hk t
    rw [lift_load B (bounce a) active shape unit _ hk t,velocity,mul_pow,neg_sq,bounce_square]
    ring
  · intro old
    have e := (frame_shape B (bounce a) g _ old pos).2 0
    rw [exchange_equation _ (bounce_law a),show wave (bounce a) 0 = 1 by
      simp [wave,bounce,Conformal.Affine.symmetric]] at e
    nlinarith [mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active]

theorem exchange_offset (law : ExchangeLaw f a h) (t : ℝ) :
    h t - a * wave f t ^ 2 = h 0 - a * wave f 0 ^ 2 := by
  let G := fun s => h s - a * wave f s ^ 2
  have d (s : ℝ) : HasDerivAt G 0 s := by
    convert (law.2 s).sub (((wave_deriv f s).pow 2).const_mul a) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0

theorem exchange_bound (law : ExchangeLaw f a h) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, wave f t ^ 2 ≤ C := by
  let b := h 0 - a * wave f 0 ^ 2
  let C := (exchangeBalance f a h 0 + a^2 - 2*a*b) / a^2
  have bound (t : ℝ) : wave f t ^ 2 ≤ C := by
    apply (le_div_iff₀ (sq_pos_of_ne_zero ha)).mpr
    rw [← exchange_conserved f law t,exchangeBalance]
    have e : b = h t - a * wave f t ^ 2 := (exchange_offset f law t).symm
    rw [e]
    nlinarith only [sq_nonneg (velocity f t),sq_nonneg (h t - a)]
  exact ⟨C,lt_of_lt_of_le (by unfold wave; positivity) (bound 0),bound⟩

theorem bounded_clock {C : ℝ} (pos : 0 < C) (bound : ∀ t, wave f t ^ 2 ≤ C) :
    HasClock f := by
  have mono : Monotone (fun s => C * affineClock f s - s) := by
    have d (t : ℝ) := ((clock_rate f t).const_mul C).sub (hasDerivAt_id' t)
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv]
    apply sub_nonneg.mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right (bound t) (Real.exp_pos _).le)
    rw [wave,sq,← Real.exp_add,← Real.exp_add,show -f.1 t + -f.1 t + 2*f.1 t = 0 by ring,
      Real.exp_zero]
  refine ⟨registrar f ⟨1,one_pos⟩,ray_registrar _ _,fun n =>
    ⟨C*n,by positivity,Nat.le_floor ?_⟩⟩
  apply le_trans _ (le_max_right _ _)
  have e := mono (show 0 ≤ C*(n : ℝ) by positivity)
  simp only [Conformal.Affine.origin,mul_zero,sub_zero,sub_nonneg] at e
  simpa using le_of_mul_le_mul_left e pos

theorem exchange_clocks (law : ExchangeLaw f a h) (ha : a ≠ 0) :
    HasClock f ∧ HasClock (Conformal.Affine.reverse f) := by
  obtain ⟨_,pos,bound⟩ := exchange_bound f law ha
  exact ⟨bounded_clock f pos bound,bounded_clock _ pos (fun t => bound (-t))⟩

theorem array_clocks (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u) (ha : a ≠ 0) :
    HasClock f ∧ HasClock (Conformal.Affine.reverse f) :=
  exchange_clocks f (array_reduction B f y active shape unit run) ha

theorem bounded_slope (law : ExchangeLaw f a h) (ha : a ≠ 0)
    (conv : ∀ t, 2*a*h t < a^2) : velocity f 0 < 0 := by
  obtain ⟨C,pos,bound⟩ := exchange_bound f law ha
  have inc : StrictMono (velocity f) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(law.1 t).deriv]
    convert mul_pos (sub_pos.mpr (conv t)) (Real.exp_pos (-f.1 t)) using 1
    unfold wave
    ring
  by_contra! p
  have p1 := lt_of_le_of_lt p (inc zero_lt_one)
  let T := 1 + (C+1) / velocity f 1
  have ht : 1 < T := by unfold T; simp only [lt_add_iff_pos_right]; positivity
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope (wave f) (velocity f) ht
    (fun t _ => (wave_deriv f t).continuousAt.continuousWithinAt) (fun t _ => wave_deriv f t)
  have z := inc hs.1
  rw [e,lt_div_iff₀ (sub_pos.mpr ht)] at z
  rw [show velocity f 1 * (T-1) = C+1 by unfold T; rw [add_sub_cancel_left]; field_simp] at z
  have w : 0 < wave f 1 := Real.exp_pos _
  nlinarith [bound T,sq_nonneg (wave f T - 1)]

theorem exchange_turn (law : ExchangeLaw f a h) (ha : a ≠ 0) :
    ∃ t, a^2 ≤ 2*a*h t := by
  by_contra! conv
  have p := bounded_slope f law ha conv
  have q := bounded_slope _ (exchange_reverse f law) ha (fun t => conv (-t))
  have rev : velocity (Conformal.Affine.reverse f) 0 = -velocity f 0 := by
    rw [velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]
  rw [rev] at q
  linarith

theorem exchange_deficit (law : ExchangeLaw f a h) (ha : a ≠ 0) (hc : 0 < c) :
    ∃ x : Vec 4, exchangeStress f a h x 0 0 < 0 ∧
      ray ⬝ᵥ (exchangeStress f a h x *ᵥ ray) < 0 ∧ Conformal.area c f x ray ≤ 0 := by
  obtain ⟨t,e⟩ := exchange_turn f law ha
  have hp := lt_of_lt_of_le (sq_pos_of_ne_zero ha) e
  have hn : h t ≠ 0 := by intro z; rw [z,mul_zero] at hp; exact lt_irrefl _ hp
  refine ⟨fun _ => t,?_,?_,?_⟩
  · simp [exchangeStress,minkowskiMatrix,e00,ConformalFRW.δ]
    nlinarith [sq_pos_of_ne_zero hn]
  · rw [exchangeStress,quad_comb,light.1,ContactGeometry.normalized]
    simp only [mul_zero,zero_add,one_pow,mul_one,exchangeFlux]
    have w : 0 < wave f t := Real.exp_pos _
    nlinarith only [mul_pos hp (sq_pos_of_pos w)]
  · rw [Conformal.focus _ _ _ _ light,exchange_equation f law,ContactGeometry.normalized]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr e)) (by norm_num))

theorem array_gap (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (he : 0 < η) (hc : 0 < c)
    (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u) (scale : a = ContactGeometry.rate B η c)
    (ha : a ≠ 0) :
    ∃ (x : Vec 4) (L : ℝ), exchangeStress f a (hiddenRead B y u) x 0 0 < 0 ∧
      η * Conformal.area c f x ray ≤ 0 ∧ η * Conformal.area c f x ray < L ∧
      Tendsto (gateInfo B initial seed steps depth (Conformal.probe f x ray)) (𝓝[≠] 0) (𝓝 L) := by
  have law := array_reduction B f y active shape unit run
  obtain ⟨x,density,flux,area⟩ := exchange_deficit f law ha hc
  refine ⟨x,_,density,mul_nonpos_of_nonneg_of_nonpos he.le area,
    ?_,
    exchange_area B initial seed f long deep he hc shape law scale x ray light⟩
  linarith only [mul_neg_of_pos_of_neg (mul_pos he hc) flux]

/-- A time series of weak-drive limits, with no area target imposed. -/
def GateHistory (steps depth : ℝ → ℕ) (L : ℝ → ℝ) :=
  ∀ t, Tendsto (gateInfo B initial seed steps depth
    (Conformal.probe f (fun i => if i = 0 then t else 0) ray)) (𝓝[≠] 0) (𝓝 (L t))

variable {L : ℝ → ℝ}

def readWave (L : ℝ → ℝ) (t : ℝ) := Real.sqrt (L t / power B)
def readAccel (L : ℝ → ℝ) (t : ℝ) :=
  deriv (deriv (readWave B L)) t / readWave B L t

def readSquare (L : ℝ → ℝ) (s t : ℝ) :=
  (readAccel B L s - readAccel B L t) * power B / (2 * (L t - L s))

def readMode (L : ℝ → ℝ) (r t : ℝ) := (r^2 - readAccel B L t) / (2*r)

theorem history_iff (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    GateHistory B initial seed f steps depth L ↔ ∀ t, L t = wave f t ^ 2 * power B := by
  have lim (t : ℝ) :
      Tendsto (gateInfo B initial seed steps depth
        (Conformal.probe f (fun i => if i = 0 then t else 0) ray))
        (𝓝[≠] 0) (𝓝 (wave f t ^ 2 * power B)) := by
    have e := running_correlations initial B seed long deep
      (Conformal.probe f (fun i => if i = 0 then t else 0) ray)
    rw [Conformal.probe,show (if (0:Fin 4) = 0 then t else 0) = t by simp,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at e
    exact e
  exact ⟨fun obs t => tendsto_nhds_unique (obs t) (lim t),fun eq t => (eq t).symm ▸ lim t⟩

theorem history_wave (active : 0 < power B) (eq : ∀ t, L t = wave f t ^ 2 * power B) :
    readWave B L = wave f := by
  funext t
  rw [readWave,eq,mul_div_cancel_right₀ _ active.ne',wave,Real.sqrt_sq (Real.exp_pos _).le]

theorem history_accel (law : ExchangeLaw f a h) (recov : readWave B L = wave f) (t : ℝ) :
    readAccel B L t = a^2 - 2*a*h t := by
  have d : deriv (wave f) = velocity f := funext fun s => (wave_deriv f s).deriv
  rw [readAccel,recov,d,(law.1 t).deriv,div_eq_iff (show wave f t ≠ 0 from (Real.exp_pos _).ne')]
  ring

theorem history_square (active : 0 < power B) (law : ExchangeLaw f a h)
    (eq : ∀ t, L t = wave f t ^ 2 * power B) {s t : ℝ} (change : L s ≠ L t) :
    readSquare B L s t = a^2 := by
  have r := history_wave B f active eq
  rw [readSquare,history_accel B f law r,history_accel B f law r,
    div_eq_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr change.symm)),eq t,eq s]
  linear_combination 2*a*power B * (exchange_offset f law t - exchange_offset f law s)

theorem history_mode (law : ExchangeLaw f a h) (ha : a ≠ 0)
    (recov : readWave B L = wave f) : readMode B L a = h := by
  funext t
  rw [readMode,history_accel B f law recov,div_eq_iff (mul_ne_zero two_ne_zero ha)]
  ring

def readEta (L : ℝ → ℝ) (s t c : ℝ) := power B / (2*c*readSquare B L s t)

theorem history_calibration (active : 0 < power B) (law : ExchangeLaw f a h)
    (eq : ∀ t, L t = wave f t ^ 2 * power B) {s t : ℝ} (change : L s ≠ L t)
    (ha : 0 < a) (hc : 0 < c) :
    0 < readEta B L s t c ∧
    ∀ r : ℝ, 0 < r → (a = ContactGeometry.rate B r c ↔ r = readEta B L s t c) := by
  rw [readEta,history_square B f active law eq change]
  refine ⟨by positivity,fun r hr => ?_⟩
  have sqr := ContactGeometry.square B hr hc
  constructor
  · intro e
    rw [← e] at sqr
    rw [eq_div_iff (by positivity)]
    linear_combination sqr
  · intro e
    rw [eq_div_iff (by positivity)] at e
    have same : a^2 = ContactGeometry.rate B r c ^ 2 := by
      apply mul_left_cancel₀ (show 2*r*c ≠ 0 by positivity)
      linear_combination e - sqr
    rw [← Real.sqrt_sq ha.le,same,Real.sqrt_sq (by unfold ContactGeometry.rate; positivity)]

theorem history_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (ha : 0 < a)
    (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u)
    (obs : GateHistory B initial seed f steps depth L) {s t : ℝ} (change : L s ≠ L t) :
    let r := Real.sqrt (readSquare B L s t)
    let H := readMode B L r
    r = a ∧ H = hiddenRead B y u ∧
    ∀ x : Vec 4, einsteinL f (3 * exchangeBalance f r H 0) x =
      couplingConstant (modes B).ħ (readEta B L s t c) • gateStress B f c x +
        exchangeStress f r H x := by
  have law := array_reduction B f y active shape unit run
  have eq := (history_iff B initial seed f long deep).mp obs
  obtain ⟨pos,cal⟩ := history_calibration B f active law eq change ha hc
  dsimp only
  rw [history_square B f active law eq change,Real.sqrt_sq ha.le,
    history_mode B f law ha.ne' (history_wave B f active eq)]
  exact ⟨rfl,rfl,exchange_field B f pos hc shape law ((cal _ pos).mpr rfl)⟩

theorem history_reverse (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (law : ExchangeLaw f a h) (obs : GateHistory B initial seed f steps depth L)
    {s t : ℝ} (change : L s ≠ L t) :
    let R := fun z => L (-z)
    GateHistory B initial seed (Conformal.Affine.reverse f) steps depth R ∧
    readSquare B R (-s) (-t) = readSquare B L s t ∧
    ∀ z, deriv (readWave B R) z = -deriv (readWave B L) (-z) := by
  let R := fun z => L (-z)
  have eq := (history_iff B initial seed f long deep).mp obs
  have back : ∀ z, R z = wave (Conformal.Affine.reverse f) z ^ 2 * power B :=
    fun z => eq (-z)
  have diff : R (-s) ≠ R (-t) := by simpa [R] using change
  refine ⟨(history_iff B initial seed _ long deep).mpr back,?_,fun z => ?_⟩
  · exact (history_square B _ active (exchange_reverse f law) back diff).trans
      (history_square B f active law eq change).symm
  · change deriv (readWave B R) z = _
    rw [history_wave B _ active back,history_wave B _ active eq,
      (wave_deriv _ _).deriv,(wave_deriv _ _).deriv,velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]

/-- At fixed scale all rates are compatible with the same observations. -/
theorem history_static (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (unit : unitHidden B u) (r : ℝ) :
    GateHistory B initial seed (bounce 0) steps depth (fun _ => power B) ∧
    ∃ Y, ArrayExchange B (bounce 0) Y r u ∧ hiddenRead B Y u = fun _ => r / 2 := by
  have w (t : ℝ) : wave (bounce 0) t = 1 := by
    simp [wave,bounce,Conformal.Affine.symmetric]
  have v : velocity (bounce 0) = fun _ => 0 := by
    funext t
    rw [← (wave_deriv _ _).deriv,funext w,deriv_const]
  refine ⟨(history_iff B initial seed _ long deep).mpr (fun t => by rw [w,one_pow,one_mul]),
    liftExchange B (bounce 0) u (fun _ => r/2),lift_law B _ active shape unit ?_⟩
  constructor
  · intro t
    rw [v,show r^2 * wave (bounce 0) t - 2*r*wave (bounce 0) t*(r/2) = 0 by ring]
    exact hasDerivAt_const _ _
  · intro t
    rw [v,mul_zero]
    exact hasDerivAt_const _ _

def readLambda (L : ℝ → ℝ) (s t : ℝ) :=
  let r := Real.sqrt (readSquare B L s t)
  3 * (deriv (readWave B L) s ^ 2 + readMode B L r s ^ 2 - r^2 * readWave B L s ^ 2)

theorem history_lambda (active : 0 < power B) (law : ExchangeLaw f a h)
    (eq : ∀ t, L t = wave f t ^ 2 * power B) {s t : ℝ} (change : L s ≠ L t)
    (ha : 0 < a) :
    readLambda B L s t = 3 * exchangeBalance f a h 0 := by
  have recov := history_wave B f active eq
  unfold readLambda
  dsimp only
  rw [history_square B f active law eq change,Real.sqrt_sq ha.le,
    history_mode B f law ha.ne' recov,recov,(wave_deriv f s).deriv,
    ← exchange_conserved f law s]
  rfl

theorem history_prediction (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c) (ha : 0 < a)
    (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : ArrayExchange B f y a u)
    (obs : GateHistory B initial seed f steps depth L) {s t : ℝ} (change : L s ≠ L t) :
    let r := Real.sqrt (readSquare B L s t)
    ∀ x : Vec 4, einsteinL f (readLambda B L s t) x =
      couplingConstant (modes B).ħ (readEta B L s t c) • gateStress B f c x +
        exchangeStress f r (readMode B L r) x := by
  obtain ⟨rate_eq,mode_eq,field⟩ :=
    history_field B initial seed f y long deep hc ha active shape unit run obs change
  have law := array_reduction B f y active shape unit run
  have eq := (history_iff B initial seed f long deep).mp obs
  dsimp only at field ⊢
  rw [mode_eq,rate_eq] at field
  rw [history_lambda B f active law eq change ha,mode_eq,rate_eq]
  exact field

/-- Estimate squared rate from three squared scales and their signed slopes. -/
def energySlope (q v : ℝ → ℝ) (s t : ℝ) :=
  (v s ^ 2 - v t ^ 2) / (q s - q t)

def fitSquare (q v : ℝ → ℝ) (s t z : ℝ) :=
  (energySlope q v s t - energySlope q v t z) / (q z - q s)

def level (t : ℝ) := wave f t ^ 2

theorem energy_slope (law : ExchangeLaw f a h) {s t : ℝ} (sep : level f s ≠ level f t) :
    energySlope (level f) (velocity f) s t = a^2 - a*(h s + h t) := by
  rw [energySlope,div_eq_iff (sub_ne_zero.mpr sep)]
  have e := (exchange_conserved f law s).trans (exchange_conserved f law t).symm
  have d := (exchange_offset f law s).trans (exchange_offset f law t).symm
  unfold exchangeBalance at e
  unfold level
  linear_combination e - (h s + h t)*d

theorem three_levels (law : ExchangeLaw f a h) {s t z : ℝ}
    (st : level f s ≠ level f t) (tz : level f t ≠ level f z) (zs : level f z ≠ level f s) :
    fitSquare (level f) (velocity f) s t z = a^2 := by
  rw [fitSquare,energy_slope f law st,energy_slope f law tz,div_eq_iff (sub_ne_zero.mpr zs)]
  unfold level
  linear_combination a * (exchange_offset f law z - exchange_offset f law s)

variable {ι : Type} {F : Filter ι} {Q V : ι → ℝ → ℝ}

theorem slope_limit (q : ∀ t, Tendsto (fun i => Q i t) F (𝓝 (level f t)))
    (v : ∀ t, Tendsto (fun i => V i t) F (𝓝 (velocity f t))) {s t : ℝ}
    (sep : level f s ≠ level f t) :
    Tendsto (fun i => energySlope (Q i) (V i) s t) F
      (𝓝 (energySlope (level f) (velocity f) s t)) :=
  (((v s).pow 2).sub ((v t).pow 2)).div ((q s).sub (q t)) (sub_ne_zero.mpr sep)

theorem fit_limit (law : ExchangeLaw f a h)
    (q : ∀ t, Tendsto (fun i => Q i t) F (𝓝 (level f t)))
    (v : ∀ t, Tendsto (fun i => V i t) F (𝓝 (velocity f t))) {s t z : ℝ}
    (st : level f s ≠ level f t) (tz : level f t ≠ level f z) (zs : level f z ≠ level f s) :
    Tendsto (fun i => fitSquare (Q i) (V i) s t z) F (𝓝 (a^2)) := by
  rw [← three_levels f law st tz zs]
  exact ((slope_limit f q v st).sub (slope_limit f q v tz)).div
    ((q z).sub (q s)) (sub_ne_zero.mpr zs)

def sampleFilter : Filter (ℝ × ℝ) := (𝓝[≠] (0 : ℝ)).curry (𝓝[≠] (0 : ℝ))

def sampledWave (steps depth : ℝ → ℕ) (p : ℝ × ℝ) (t : ℝ) :=
  Real.sqrt (gateInfo B initial seed steps depth
    (Conformal.probe f (fun i => if i = 0 then t else 0) ray) p.2 / power B)

theorem sampled_wave (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B) (t d : ℝ) :
    Tendsto (fun b => sampledWave B initial seed f steps depth (d,b) t)
      (𝓝[≠] 0) (𝓝 (wave f t)) := by
  have obs := (history_iff B initial seed f (L := fun z => wave f z ^ 2 * power B)
    long deep).mpr (fun _ => rfl) t
  have lim := (obs.div_const (power B)).sqrt
  rw [mul_div_cancel_right₀ _ active.ne',wave,Real.sqrt_sq (Real.exp_pos _).le] at lim
  exact lim

def forwardRead (W : ℝ × ℝ → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) :=
  p.1⁻¹ * (W p (t + p.1) - W p t)

theorem sample_speed (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B) (t : ℝ) :
    Tendsto (fun p => forwardRead (sampledWave B initial seed f steps depth) p t)
      sampleFilter (𝓝 (velocity f t)) := by
  let W := sampledWave B initial seed f steps depth
  let exactD := fun d : ℝ => d⁻¹ * (wave f (t+d) - wave f t)
  have diff : Tendsto (fun p => forwardRead W p t - exactD p.1) sampleFilter (𝓝 0) := by
    refine Tendsto.curry (f := fun d b => forwardRead W (d,b) t - exactD d) ?_
    refine Eventually.of_forall fun d => ?_
    have l := sampled_wave B initial seed f long deep active
    have e := (((l (t+d) d).sub (l t d)).const_mul d⁻¹).sub_const (exactD d)
    change Tendsto _ _ (𝓝 (exactD d - exactD d)) at e
    rwa [sub_self] at e
  have fst : Tendsto Prod.fst sampleFilter (𝓝[≠] (0 : ℝ)) :=
    tendsto_fst.mono_left curry_le_prod
  have base : Tendsto (fun p => exactD p.1) sampleFilter (𝓝 (velocity f t)) :=
    (wave_deriv f t).tendsto_slope_zero.comp fst
  simpa only [sub_add_cancel,zero_add,W] using diff.add base

def sixSquare (W : ℝ × ℝ → ℝ → ℝ) (s t z : ℝ) (p : ℝ × ℝ) :=
  fitSquare (fun r => W p r ^ 2) (forwardRead W p) s t z

theorem noisy_samples (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (E : ℝ × ℝ → ℝ → ℝ)
    (small : ∀ t, Tendsto (fun p => E p t) sampleFilter (𝓝 0))
    (slow : ∀ t, Tendsto (fun p => forwardRead E p t) sampleFilter (𝓝 0)) :
    let W := sampledWave B initial seed f steps depth + E
    (∀ t, Tendsto (fun p => W p t ^ 2) sampleFilter (𝓝 (level f t))) ∧
    ∀ t, Tendsto (fun p => forwardRead W p t) sampleFilter (𝓝 (velocity f t)) := by
  let A := sampledWave B initial seed f steps depth
  constructor
  · intro t
    have lim : Tendsto (fun p => A p t) sampleFilter (𝓝 (wave f t)) :=
      Tendsto.curry (f := fun d b => A (d,b) t)
        (Eventually.of_forall (sampled_wave B initial seed f long deep active t))
    simpa only [add_zero,A,level,Pi.add_apply] using ((lim.add (small t)).pow 2)
  · intro t
    have e : (fun p => forwardRead (A + E) p t) =
        fun p => forwardRead A p t + forwardRead E p t := by
      funext p
      simp only [forwardRead,Pi.add_apply]
      ring
    rw [e]
    simpa only [add_zero] using (sample_speed B initial seed f long deep active t).add (slow t)

def sixMode (W : ℝ × ℝ → ℝ → ℝ) (s t z : ℝ) (p : ℝ × ℝ) :=
  let R := sixSquare W s t z p
  (R - energySlope (fun r => W p r ^ 2) (forwardRead W p) s t +
    R * (W p s ^ 2 - W p t ^ 2)) / (2 * Real.sqrt R)

def sixLambda (W : ℝ × ℝ → ℝ → ℝ) (s t z : ℝ) (p : ℝ × ℝ) :=
  3 * (forwardRead W p s ^ 2 + sixMode W s t z p ^ 2 - sixSquare W s t z p * W p s ^ 2)

theorem six_fit (law : ExchangeLaw f a h) (ha : 0 < a) {W : ℝ × ℝ → ℝ → ℝ}
    (q : ∀ t, Tendsto (fun p => W p t ^ 2) sampleFilter (𝓝 (level f t)))
    (v : ∀ t, Tendsto (fun p => forwardRead W p t) sampleFilter (𝓝 (velocity f t)))
    {s t z : ℝ} (st : level f s ≠ level f t) (tz : level f t ≠ level f z)
    (zs : level f z ≠ level f s) :
    Tendsto (sixSquare W s t z) sampleFilter (𝓝 (a^2)) ∧
    Tendsto (sixMode W s t z) sampleFilter (𝓝 (h s)) ∧
    Tendsto (sixLambda W s t z) sampleFilter (𝓝 (3 * exchangeBalance f a h 0)) := by
  have fit : Tendsto (sixSquare W s t z) sampleFilter (𝓝 (a^2)) :=
    fit_limit f law (Q := fun p r => W p r ^ 2) (V := forwardRead W) q v st tz zs
  have mode : Tendsto (sixMode W s t z) sampleFilter (𝓝 (h s)) := by
    have slope := slope_limit f (Q := fun p r => W p r ^ 2) (V := forwardRead W) q v st
    have root := fit.sqrt
    rw [Real.sqrt_sq ha.le] at root
    have e := ((fit.sub slope).add (fit.mul ((q s).sub (q t)))).div
      (root.const_mul 2) (by positivity)
    rw [energy_slope f law st] at e
    convert e using 2
    · rfl
    symm
    rw [div_eq_iff (by positivity)]
    unfold level
    linear_combination -a * (exchange_offset f law s - exchange_offset f law t)
  refine ⟨fit,mode,?_⟩
  rw [← exchange_conserved f law s]
  exact ((((v s).pow 2).add (mode.pow 2)).sub (fit.mul (q s))).const_mul 3

theorem six_gate (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (unit : unitHidden B u)
    (run : ArrayExchange B f y a u) (ha : 0 < a) (hc : 0 < c)
    (E : ℝ × ℝ → ℝ → ℝ)
    (small : ∀ t, Tendsto (fun p => E p t) sampleFilter (𝓝 0))
    (slow : ∀ t, Tendsto (fun p => forwardRead E p t) sampleFilter (𝓝 0))
    {s t z : ℝ} (st : level f s ≠ level f t) (tz : level f t ≠ level f z)
    (zs : level f z ≠ level f s) :
    let W := sampledWave B initial seed f steps depth + E
    Tendsto (fun p => Real.sqrt (sixSquare W s t z p)) sampleFilter (𝓝 a) ∧
    Tendsto (sixMode W s t z) sampleFilter (𝓝 (hiddenRead B y u s)) ∧
    Tendsto (sixLambda W s t z) sampleFilter (𝓝 (3 * exchangeBalance f a (hiddenRead B y u) 0)) ∧
    Tendsto (fun p => power B / (2*c*sixSquare W s t z p)) sampleFilter
      (𝓝 (power B / (2*c*a^2))) := by
  obtain ⟨q,v⟩ := noisy_samples B initial seed f long deep active E small slow
  obtain ⟨fit,mode,cosmo⟩ := six_fit f (array_reduction B f y active shape unit run) ha q v st tz zs
  have root := fit.sqrt
  rw [Real.sqrt_sq ha.le] at root
  exact ⟨root,mode,cosmo,tendsto_const_nhds.div (fit.const_mul (2*c)) (by positivity)⟩

theorem finite_gate (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (unit : unitHidden B u)
    (run : ArrayExchange B f y a u) (ha : 0 < a) (hc : 0 < c)
    (E : ℝ × ℝ → ℝ → ℝ)
    (small : ∀ t, Tendsto (fun p => E p t) sampleFilter (𝓝 0))
    (slow : ∀ t, Tendsto (fun p => forwardRead E p t) sampleFilter (𝓝 0))
    {s t z : ℝ} (st : level f s ≠ level f t) (tz : level f t ≠ level f z)
    (zs : level f z ≠ level f s) {ε : ℝ} (tol : 0 < ε) :
    let W := sampledWave B initial seed f steps depth + E
    ∀ᶠ d : ℝ in 𝓝[≠] 0, ∀ᶠ b : ℝ in 𝓝[≠] 0,
      let p := (d,b)
      let R := sixSquare W s t z p
      0 < R ∧ W p s ^ 2 ≠ W p t ^ 2 ∧ W p t ^ 2 ≠ W p z ^ 2 ∧ W p z ^ 2 ≠ W p s ^ 2 ∧
      |Real.sqrt R - a| < ε ∧ |sixMode W s t z p - hiddenRead B y u s| < ε ∧
      |sixLambda W s t z p - 3 * exchangeBalance f a (hiddenRead B y u) 0| < ε ∧
      |power B / (2*c*R) - power B / (2*c*a^2)| < ε := by
  obtain ⟨root,mode,cosmo,cal⟩ :=
    six_gate B initial seed f y long deep active shape unit run ha hc E small slow st tz zs
  obtain ⟨q,v⟩ := noisy_samples B initial seed f long deep active E small slow
  have fit := (six_fit f (array_reduction B f y active shape unit run) ha q v st tz zs).1
  have sep {i j : ℝ} (hij : level f i ≠ level f j) :=
    ((q i).sub (q j)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hij))
  have close {g : ℝ × ℝ → ℝ} {x : ℝ} (lim : Tendsto g sampleFilter (𝓝 x)) :
      ∀ᶠ p in sampleFilter, |g p - x| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp lim ε tol
  exact eventually_curry_iff.mp ((fit.eventually (lt_mem_nhds (sq_pos_of_pos ha))).and
    (((sep st).mono fun _ e => sub_ne_zero.mp e).and
    (((sep tz).mono fun _ e => sub_ne_zero.mp e).and
    (((sep zs).mono fun _ e => sub_ne_zero.mp e).and
    ((close root).and ((close mode).and ((close cosmo).and (close cal))))))))

/-- A test on the squared speed as a function of squared scale. -/
def energyCurve (W : ℝ → ℝ) (r b K : ℝ) :=
  ∀ t, deriv W t ^ 2 + (r * W t ^ 2 + b)^2 - r^2 * W t ^ 2 = K

def curveMode (W : ℝ → ℝ) (r b t : ℝ) := r * W t ^ 2 + b

theorem curve_forward (law : ExchangeLaw f a h) :
    energyCurve (wave f) a (h 0 - a * wave f 0 ^ 2) (exchangeBalance f a h 0) := by
  intro t
  rw [(wave_deriv f t).deriv,← exchange_offset f law t,add_sub_cancel,
    ← exchange_conserved f law t]
  rfl

variable {b K : ℝ}

theorem curve_mode_deriv (a b t : ℝ) :
    HasDerivAt (curveMode (wave f) a b) (2*a*wave f t*velocity f t) t := by
  convert (((wave_deriv f t).pow 2).const_mul a).add_const b using 1
  · rfl
  ring

def forceError (a b t : ℝ) := Conformal.Inference.acceleration f t -
  (a^2 * wave f t - 2*a*wave f t*curveMode (wave f) a b t)

theorem curve_product (test : energyCurve (wave f) a b K) (t : ℝ) :
    velocity f t * forceError f a b t = 0 := by
  have fixed : exchangeBalance f a (curveMode (wave f) a b) = fun _ => K := by
    funext s
    specialize test s
    rw [(wave_deriv f s).deriv] at test
    exact test
  have d := (((velocity_deriv f t).pow 2).add ((curve_mode_deriv f a b t).pow 2)).sub
    (((wave_deriv f t).pow 2).const_mul (a^2))
  have e := d.unique (show HasDerivAt (exchangeBalance f a (curveMode (wave f) a b)) 0 t by
    rw [fixed]; exact hasDerivAt_const _ _)
  unfold forceError
  linear_combination e / 2

theorem force_smooth (a b : ℝ) : Differentiable ℝ (forceError f a b) := by
  have w : Differentiable ℝ (wave f) := fun t => (wave_deriv f t).differentiableAt
  have m : Differentiable ℝ (curveMode (wave f) a b) :=
    fun t => (curve_mode_deriv f a b t).differentiableAt
  exact (((f.d1.differentiable.pow 2).sub f.d1.d1.differentiable).mul w).sub
    ((w.const_mul _).sub ((w.const_mul _).mul m))

theorem curve_flat (test : energyCurve (wave f) a b K) (t : ℝ)
    (ne : forceError f a b t ≠ 0) : deriv (forceError f a b) t = 0 := by
  have prod : velocity f * forceError f a b = fun _ => 0 :=
    funext (curve_product f test)
  have zero (s : ℝ) (p : forceError f a b s ≠ 0) : velocity f s = 0 :=
    (mul_eq_zero.mp (curve_product f test s)).resolve_right p
  have eq : Conformal.Inference.acceleration f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [((force_smooth f a b t).continuousAt.eventually_ne ne)] with s hs
    have d := (velocity_deriv f s).mul (force_smooth f a b s).hasDerivAt
    rw [prod] at d
    have e := d.unique (hasDerivAt_const _ _)
    rw [zero s hs,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hs
  have w := wave_deriv f t
  have m := curve_mode_deriv f a b t
  have acc := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq eq
  have d := acc.sub ((w.const_mul (a^2)).sub ((w.const_mul (2*a)).mul m))
  rw [zero t ne] at d
  exact (d.congr_deriv (by ring)).deriv

theorem curve_converse (test : energyCurve (wave f) a b K)
    {s t : ℝ} (change : wave f s ≠ wave f t) :
    ExchangeLaw f a (curveMode (wave f) a b) := by
  obtain ⟨z,hz⟩ : ∃ z, velocity f z ≠ 0 := by
    by_contra! hzero
    exact change (is_const_of_deriv_eq_zero (fun r => (wave_deriv f r).differentiableAt)
      (fun r => (wave_deriv f r).deriv.trans (hzero r)) s t)
  have anchor := (mul_eq_zero.mp (curve_product f test z)).resolve_left hz
  have flat (r : ℝ) : HasDerivAt (fun x => forceError f a b x ^ 2) 0 r := by
    apply ((force_smooth f a b r).hasDerivAt.pow 2).congr_deriv
    by_cases e : forceError f a b r = 0
    · simp [e]
    simp [curve_flat f test r e]
  refine ⟨fun r => ?_,curve_mode_deriv f a b⟩
  have e := is_const_of_deriv_eq_zero (fun x => (flat x).differentiableAt)
    (fun x => (flat x).deriv) r z
  rw [anchor,zero_pow (by decide : 2 ≠ 0)] at e
  exact (velocity_deriv f r).congr_deriv (sub_eq_zero.mp (sq_eq_zero_iff.mp e))

theorem curve_balance (test : energyCurve (wave f) a b K) (t : ℝ) :
    exchangeBalance f a (curveMode (wave f) a b) t = K := by
  specialize test t
  rw [(wave_deriv f t).deriv] at test
  exact test

theorem curve_array (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (unit : unitHidden B u)
    (obs : GateHistory B initial seed f steps depth L) {s t : ℝ} (change : L s ≠ L t) :
    (∃ b K, energyCurve (readWave B L) a b K) ↔
    ∃ Y, ArrayExchange B f Y a u := by
  have eq := (history_iff B initial seed f long deep).mp obs
  rw [history_wave B f active eq]
  constructor
  · rintro ⟨b,K,test⟩
    have move : wave f s ≠ wave f t := by
      intro e
      exact change (by rw [eq s,eq t,e])
    exact ⟨_,(lift_law B f active shape unit (curve_converse f test move)).1⟩
  · rintro ⟨Y,run⟩
    exact ⟨_,_,curve_forward f (array_reduction B f Y active shape unit run)⟩

theorem curve_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (obs : GateHistory B initial seed f steps depth L)
    {s t : ℝ} (change : L s ≠ L t) (ha : 0 < a) (hc : 0 < c)
    (test : energyCurve (readWave B L) a b K) :
    ∀ x : Vec 4, einsteinL f (3*K) x =
      couplingConstant (modes B).ħ (power B / (2*c*a^2)) • gateStress B f c x +
        exchangeStress f a (curveMode (readWave B L) a b) x := by
  have eq := (history_iff B initial seed f long deep).mp obs
  rw [history_wave B f active eq] at test ⊢
  have move : wave f s ≠ wave f t := fun e => change (by rw [eq s,eq t,e])
  have law := curve_converse f test move
  obtain ⟨pos,cal⟩ := history_calibration B f active law eq change ha hc
  have e := exchange_field B f pos hc shape law ((cal _ pos).mpr rfl)
  rw [curve_balance f test,readEta,history_square B f active law eq change] at e
  exact e

def fittedRate (W : ℝ → ℝ) (s t z : ℝ) :=
  Real.sqrt (fitSquare (fun r => W r ^ 2) (deriv W) s t z)

def fittedOffset (W : ℝ → ℝ) (s t a : ℝ) :=
  (a^2 - energySlope (fun r => W r ^ 2) (deriv W) s t - a^2*(W s ^ 2 + W t ^ 2)) / (2*a)

def fittedBalance (W : ℝ → ℝ) (s a b : ℝ) :=
  deriv W s ^ 2 + (a * W s ^ 2 + b)^2 - a^2 * W s ^ 2

theorem curve_fit (law : ExchangeLaw f a h) (ha : 0 < a) {s t z : ℝ}
    (st : level f s ≠ level f t) (tz : level f t ≠ level f z) (zs : level f z ≠ level f s) :
    fittedRate (wave f) s t z = a ∧
    fittedOffset (wave f) s t a = h 0 - a * wave f 0 ^ 2 ∧
    fittedBalance (wave f) s a (h 0 - a * wave f 0 ^ 2) = exchangeBalance f a h 0 := by
  have d : deriv (wave f) = velocity f := funext fun r => (wave_deriv f r).deriv
  refine ⟨?_,?_,curve_forward f law s⟩
  · rw [fittedRate,d,show (fun r => wave f r ^ 2) = level f from rfl,
      three_levels f law st tz zs,Real.sqrt_sq ha.le]
  · rw [fittedOffset,d,show (fun r => wave f r ^ 2) = level f from rfl,
      energy_slope f law st,div_eq_iff (by positivity)]
    linear_combination a * (exchange_offset f law s + exchange_offset f law t)

/-- No supplied rate, amplitude, calibration or cosmological term. -/
def passesCurve (W : ℝ → ℝ) (s t z : ℝ) :=
  let r := fittedRate W s t z
  let d := fittedOffset W s t r
  0 < r ∧ energyCurve W r d (fittedBalance W s r d)

theorem gate_criterion (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (unit : unitHidden B u)
    (obs : GateHistory B initial seed f steps depth L) {s t z : ℝ}
    (st : L s ≠ L t) (tz : L t ≠ L z) (zs : L z ≠ L s) :
    passesCurve (readWave B L) s t z ↔ ∃ r, 0 < r ∧ ∃ Y, ArrayExchange B f Y r u := by
  constructor
  · intro test
    exact ⟨_,test.1,(curve_array B initial seed f long deep active shape unit obs st).mp
      ⟨_,_,test.2⟩⟩
  · rintro ⟨r,pos,Y,run⟩
    have eq := (history_iff B initial seed f long deep).mp obs
    have sep {i j : ℝ} (ne : L i ≠ L j) : level f i ≠ level f j := by
      intro e
      unfold level at e
      exact ne (by rw [eq i,eq j,e])
    have law := array_reduction B f Y active shape unit run
    obtain ⟨rate,offset,bal⟩ := curve_fit f law pos (sep st) (sep tz) (sep zs)
    rw [history_wave B f active eq]
    unfold passesCurve
    dsimp only
    rw [rate,offset,bal]
    exact ⟨pos,curve_forward f law⟩

theorem gate_prediction (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (obs : GateHistory B initial seed f steps depth L)
    {s t z : ℝ} (st : L s ≠ L t) (hc : 0 < c) (test : passesCurve (readWave B L) s t z) :
    let W := readWave B L
    let r := fittedRate W s t z
    let d := fittedOffset W s t r
    ∀ x : Vec 4, einsteinL f (3 * fittedBalance W s r d) x =
      couplingConstant (modes B).ħ (power B / (2*c*r^2)) • gateStress B f c x +
        exchangeStress f r (curveMode W r d) x :=
  curve_field B initial seed f long deep active shape obs st test.1 hc test.2

theorem frame_excluded (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (ev : FrameFlow B f g y) (pos : 0 < g) (obs : GateHistory B initial seed f steps depth L)
    {s t z : ℝ} (st : L s ≠ L t) : ¬ passesCurve (readWave B L) s t z := by
  have eq := (history_iff B initial seed f long deep).mp obs
  rw [history_wave B f active eq]
  intro test
  have move : wave f s ≠ wave f t := fun e => st (by rw [eq s,eq t,e])
  have law := curve_converse f test.2 move
  obtain ⟨x,hx⟩ := exchange_turn f law test.1.ne'
  have e := (frame_shape B f g y ev pos).2 x
  rw [exchange_equation f law] at e
  have hp := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  linarith

/-- The extra timelike reading resolves the trace ambiguity of the null scan. -/
def infoScan (steps depth : ℝ → ℕ) (p : ℝ) :=
  (∀ v ∈ fan (by decide : 3 ≤ 4), Tendsto (gateInfo B initial seed steps depth v)
    (𝓝[≠] 0) (𝓝 (p * v 0 ^ 2))) ∧
  Tendsto (gateInfo B initial seed steps depth (basisVec 0)) (𝓝[≠] 0) (𝓝 0)

variable {p : ℝ}

theorem scan_shape (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    infoScan B initial seed steps depth p ↔
      power B = p ∧ form B = power B • spatialFrame := by
  have rest : Tendsto (gateInfo B initial seed steps depth (basisVec 0)) (𝓝[≠] 0)
      (𝓝 (form B 0 0)) := by
    rw [← basisVec_dotProduct_mulVec (form B) 0 0]
    exact running_correlations initial B seed long deep _
  rw [infoScan,origin_balance B initial seed long deep]
  constructor
  · rintro ⟨⟨⟨d,h⟩,hp⟩,zero⟩
    have e := tendsto_nhds_unique rest zero
    rw [h] at e
    simp [minkowskiMatrix,e00,ConformalFRW.δ] at e
    have eq : d = power B := by linarith
    exact ⟨hp,by rw [h,eq,spatialFrame,smul_add]⟩
  · rintro ⟨hp,h⟩
    rw [spatialFrame,smul_add] at h
    refine ⟨⟨⟨_,h⟩,hp⟩,?_⟩
    have zero : form B 0 0 = 0 := by rw [h]; simp [minkowskiMatrix,e00,ConformalFRW.δ]
    rwa [zero] at rest

theorem shape_capacity (active : 0 < power B) (shape : form B = power B • spatialFrame) :
    3 + Module.finrank ℝ (LinearMap.ker (spatialRead B)) = n ∧
    ((∃ v, unitHidden B v) ↔ 3 < n) := by
  -- A reference flow witnesses the rank calculation on this design alone.
  let F := Conformal.linear (Real.sqrt (1 * (modes B).temperature * power B))
  have ev : FrameFlow B F 1 (currents B F 1) := by
    refine flow_realization B F 1 one_pos active shape ?_
    intro t
    unfold F
    rw [Conformal.first,Conformal.second,sub_zero,Real.sq_sqrt]
    exact (mul_pos (mul_pos one_pos (Conformal.Collective.temperature_pos _)) active).le
  have rank := hidden_dimension B F 1 _ ev one_pos active
  refine ⟨rank,?_,unit_exists B F 1 _ ev one_pos active⟩
  rintro ⟨v,hv⟩
  have mem : v ∈ LinearMap.ker (spatialRead B) :=
    LinearMap.mem_ker.mpr (funext fun j => hv.1 j.succ)
  have ne : v ≠ 0 := by
    intro eq
    have e := hv.2
    simp [eq,pairing] at e
  have pos : 0 < Module.finrank ℝ (LinearMap.ker (spatialRead B)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,mem⟩,fun e => ne (congrArg Subtype.val e)⟩
  omega

def scanWave (p : ℝ) (L : ℝ → ℝ) (t : ℝ) := Real.sqrt (L t / p)

theorem scan_criterion (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L) {s t z : ℝ}
    (st : L s ≠ L t) (tz : L t ≠ L z) (zs : L z ≠ L s) :
    (3 < n ∧ passesCurve (scanWave p L) s t z) ↔
      ∃ v, unitHidden B v ∧ ∃ r, 0 < r ∧ ∃ Y, ArrayExchange B f Y r v := by
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp scan
  have cap := (shape_capacity B hp shape).2
  constructor
  · rintro ⟨many,test⟩
    obtain ⟨v,hv⟩ := cap.mpr many
    exact ⟨v,hv,(gate_criterion B initial seed f long deep hp shape hv obs st tz zs).mp test⟩
  · rintro ⟨v,hv,run⟩
    exact ⟨cap.mp ⟨v,hv⟩,(gate_criterion B initial seed f long deep hp shape hv obs st tz zs).mpr run⟩

def scanResponse (L : ℝ → ℝ) (c : ℝ) (x : Vec 4) : FrameTensor :=
  ((modes B).temperature * L (x 0) / ((modes B).κ * c)) • spatialFrame

theorem scan_response (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L) :
    rawResponse B f c = scanResponse B L c := by
  have shape := ((scan_shape B initial seed long deep).mp scan).2
  have eq := (history_iff B initial seed f long deep).mp obs
  funext x
  have sq : Real.exp (-2*f.1 (x 0)) = wave f (x 0)^2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  rw [rawResponse,shape,smul_smul,scanResponse,eq,sq]
  congr 1
  ring

theorem scan_energy (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L) (x k : Vec 4) :
    Tendsto (gateEnergy B initial seed steps depth (Conformal.probe f x k)) (𝓝[≠] 0)
      (𝓝 ((modes B).temperature * L (x 0) * (k ⬝ᵥ (spatialFrame *ᵥ k)))) := by
  have e := profile_energy B initial seed f long deep one_pos x k
  rw [scan_response B initial seed f long deep scan obs,scanResponse,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (mul_pos (modes B).kp one_pos).ne'] at e
  exact e

theorem scan_source (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hc : 0 < c)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L) (S : Vec 4 → FrameTensor) :
    GateSource B initial seed f steps depth c S ↔
      S = fun x => reverseTrace (scanResponse B L c x) := by
  rw [profile_source B initial seed f long deep hc S]
  unfold gateStress
  rw [scan_response B initial seed f long deep scan obs]

def scanMatter (W : ℝ → ℝ) (r : ℝ) (x : Vec 4) : FrameTensor :=
  let m := W (x 0)^2 * r^2
  (-m) • minkowskiMatrix 4 + (2*m) • e00 4

def scanCorrection (W : ℝ → ℝ) (r d : ℝ) (x : Vec 4) : FrameTensor :=
  let H := curveMode W r d (x 0)
  let J := -4*r*W (x 0)^2*H
  (J + 3*H^2) • minkowskiMatrix 4 + J • e00 4

theorem scan_coupling (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p) (hc : 0 < c) (ha : 0 < a)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L)
    {S : Vec 4 → FrameTensor} (source : GateSource B initial seed f steps depth c S)
    (x : Vec 4) :
    couplingConstant (modes B).ħ (p / (2*c*a^2)) • S x = scanMatter (scanWave p L) a x := by
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp scan
  have eq := (history_iff B initial seed f long deep).mp obs
  have split : rawResponse B f c x = amplitude B f c x • minkowskiMatrix 4 +
      amplitude B f c x • e00 4 := by
    rw [rawResponse,shape,smul_smul,spatialFrame,smul_add,amplitude]
    ring_nf
  have link : couplingConstant (modes B).ħ (power B / (2*c*a^2)) * amplitude B f c x =
      2 * wave f (x 0)^2 * a^2 := by
    have sq : Real.exp (-2*f.1 (x 0)) = wave f (x 0)^2 := by
      rw [wave,sq,← Real.exp_add]; congr 1; ring
    rw [amplitude,sq,couplingConstant,Response.ArrayData.temperature]
    have := (modes B).hp
    have := (modes B).kp
    field_simp
  have recov : scanWave (power B) L = wave f := history_wave B f hp eq
  rw [(profile_source B initial seed f long deep hc S).mp source,gateStress,reverseTrace,
    split,minkowskiTrace_comb,recov,scanMatter,smul_sub,smul_add,smul_smul,smul_smul,link]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(3/2) * minkowskiMatrix 4 i j * link

theorem scan_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : infoScan B initial seed steps depth p)
    (obs : GateHistory B initial seed f steps depth L) {s t z : ℝ}
    (st : L s ≠ L t) (test : passesCurve (scanWave p L) s t z) :
    let W := scanWave p L
    let r := fittedRate W s t z
    let d := fittedOffset W s t r
    (∀ i, f.1 i = -Real.log (W i)) ∧
    ∀ x : Vec 4, einsteinL f (3 * fittedBalance W s r d) x =
      scanMatter W r x + scanCorrection W r d x := by
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp scan
  have eq := (history_iff B initial seed f long deep).mp obs
  have recov : scanWave (power B) L = wave f := history_wave B f hp eq
  have src := (profile_source B initial seed f long deep one_pos _).mpr rfl
  constructor
  · intro i
    rw [recov,wave,Real.log_exp,neg_neg]
  · intro x
    have pred := gate_prediction B initial seed f long deep hp shape obs st one_pos test x
    refine pred.trans (congrArg₂ (· + ·)
      (scan_coupling B initial seed f long deep hp one_pos test.1 scan obs src x) ?_)
    unfold exchangeStress exchangeFlux
    rw [← recov]
    rfl

open scoped ContDiff

def currentLevel (a : ℝ) (u : Fin n → ℝ) (t : ℝ) :=
  1 + (hiddenRead B y u t - hiddenRead B y u 0) / a

def currentWave (a : ℝ) (u : Fin n → ℝ) (t : ℝ) :=
  Real.sqrt (currentLevel B y a u t)

/-- Autonomous current equations with unit initial scale. Only the initial
visible readings must agree with the spatial frame. -/
def CurrentRun (a : ℝ) (u : Fin n → ℝ) :=
  (∀ t, 0 < currentLevel B y a u t) ∧
  (∀ j k, visibleCurrent B y j k 0 = visibleCurrent B y 1 1 0 * spatialFrame j k) ∧
  ∀ i k t, HasDerivAt (y i k)
    (composeModes B u k (a^2 * currentWave B y a u t -
      2*a*currentWave B y a u t*hiddenRead B y u t)
      (2*a*currentWave B y a u t*visibleCurrent B y 1 1 t) i) t

theorem current_projection (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) :
    let W := currentWave B y a u
    let V := visibleCurrent B y 1 1
    let H := hiddenRead B y u
    (∀ j k t, HasDerivAt (visibleCurrent B y j k)
      ((a^2 * W t - 2*a*W t*H t) * spatialFrame j k) t) ∧
    ∀ t, HasDerivAt H (2*a*W t*V t) t := by
  constructor
  · intro j k t
    have d := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (run.2.2 i k t).const_mul (B.row i j))
    rw [visible_modes B active shape unit] at d
    exact d
  · intro t
    have d := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((run.2.2 i 1 t).mul_const (u i)).div_const ((modes B).energyWeight i))).const_mul
        (responseScale B)
    exact d.congr_deriv (hidden_modes B active unit 1 _ _)

theorem current_dynamics (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0) :
    let W := currentWave B y a u
    let V := visibleCurrent B y 1 1
    let H := hiddenRead B y u
    (∀ t, HasDerivAt W (V t) t) ∧
    (∀ t, HasDerivAt V (a^2 * W t - 2*a*W t*H t) t) ∧
    ∀ t, HasDerivAt H (2*a*W t*V t) t := by
  obtain ⟨vis,hid⟩ := current_projection B y active shape unit run
  refine ⟨fun t => ?_,fun t => ?_,hid⟩
  · have dl := (((hid t).sub_const (hiddenRead B y u 0)).div_const a).const_add 1
    have d := dl.sqrt (run.1 t).ne'
    apply d.congr_deriv
    change 2*a*currentWave B y a u t*visibleCurrent B y 1 1 t / a /
      (2 * currentWave B y a u t) = _
    have w : 0 < currentWave B y a u t := Real.sqrt_pos.mpr (run.1 t)
    field_simp
  · have e := vis 1 1 t
    rwa [show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one] at e

theorem current_smooth (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0) :
    ContDiff ℝ ∞ (currentWave B y a u) := by
  obtain ⟨w,v,hid⟩ := current_dynamics B y active shape unit run ha
  have smooth (m : ℕ) : ContDiff ℝ m (currentWave B y a u) ∧
      ContDiff ℝ m (visibleCurrent B y 1 1) ∧ ContDiff ℝ m (hiddenRead B y u) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero,contDiff_zero]
      exact ⟨continuous_iff_continuousAt.mpr fun t => (w t).continuousAt,
        continuous_iff_continuousAt.mpr fun t => (v t).continuousAt,
        continuous_iff_continuousAt.mpr fun t => (hid t).continuousAt⟩
    | succ m ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,
        contDiff_succ_iff_deriv]
      refine ⟨⟨fun t => (w t).differentiableAt,by simp,?_⟩,
        ⟨fun t => (v t).differentiableAt,by simp,?_⟩,
        ⟨fun t => (hid t).differentiableAt,by simp,?_⟩⟩
      · rw [funext fun t => (w t).deriv]
        exact ih.2.1
      · rw [funext fun t => (v t).deriv]
        exact (contDiff_const.mul ih.1).sub ((contDiff_const.mul ih.1).mul ih.2.2)
      · rw [funext fun t => (hid t).deriv]
        exact (contDiff_const.mul ih.1).mul ih.2.1
  exact contDiff_infty.mpr fun m => (smooth m).1

theorem current_frame (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (j k : Fin 4) (t : ℝ) :
    visibleCurrent B y j k t = visibleCurrent B y 1 1 t * spatialFrame j k := by
  have vis := (current_projection B y active shape unit run).1
  let G := fun s => visibleCurrent B y j k s - visibleCurrent B y 1 1 s * spatialFrame j k
  have zero (s : ℝ) : HasDerivAt G 0 s := by
    have d := vis 1 1 s
    rw [show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one] at d
    exact ((vis j k s).sub (d.mul_const (spatialFrame j k))).congr_deriv (sub_self _)
  have e := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  unfold G at e
  rw [run.2.1 j k,sub_self] at e
  exact sub_eq_zero.mp e

theorem current_profile (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0) :
    ∃ F : Profile, F.1 0 = 0 ∧ wave F = currentWave B y a u ∧ ArrayExchange B F y a u := by
  have pos (s : ℝ) : 0 < currentWave B y a u s := Real.sqrt_pos.mpr (run.1 s)
  let F : Profile := ⟨fun s => -Real.log (currentWave B y a u s),
    ((current_smooth B y active shape unit run ha).log (fun s => (pos s).ne')).neg⟩
  have eq : wave F = currentWave B y a u := by
    funext s
    exact (by simp [wave,F,Real.exp_log (pos s)])
  refine ⟨F,by simp [F,currentWave,currentLevel],eq,?_,?_⟩
  · intro j k t
    rw [eq,current_frame B y active shape unit run]
    exact ((current_dynamics B y active shape unit run ha).1 t).mul_const _
  · rw [eq]
    exact run.2.2

theorem normalized_current (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (init : f.1 0 = 0) (ev : ArrayExchange B f y a u) (ha : a ≠ 0) :
    CurrentRun B y a u ∧ wave f = currentWave B y a u := by
  have law := array_reduction B f y active shape unit ev
  have sq (s : ℝ) : currentLevel B y a u s = wave f s ^ 2 := by
    have e := exchange_offset f law s
    rw [show wave f 0 = 1 by simp [wave,init]] at e
    unfold currentLevel
    field_simp
    linear_combination e
  have eq : wave f = currentWave B y a u := by
    funext s
    rw [currentWave,sq,wave,Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨⟨fun s => by rw [sq,wave]; positivity,?_,?_⟩,eq⟩
  · have proj (j k : Fin 4) := (ev.1 j k 0).unique ((wave_deriv f 0).mul_const (spatialFrame j k))
    intro j k
    rw [proj j k,proj 1 1,show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one]
  · rw [← eq]
    exact ev.2

theorem current_iff (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (ha : a ≠ 0) :
    CurrentRun B y a u ↔ ∃! F : Profile, F.1 0 = 0 ∧ ArrayExchange B F y a u := by
  constructor
  · intro run
    obtain ⟨F,init,eq,ev⟩ := current_profile B y active shape unit run ha
    refine ⟨F,⟨init,ev⟩,?_⟩
    rintro G ⟨start,other⟩
    have same := (normalized_current B G y active shape unit start other ha).2.trans eq.symm
    apply Subtype.ext
    funext t
    exact neg_injective (Real.exp_injective (congrFun same t))
  · rintro ⟨F,⟨init,ev⟩,_⟩
    exact (normalized_current B F y active shape unit init ev ha).1

/-- Spatial changes are driven by the current matrix. The temporal component
is constrained only by the null cone and the initial time orientation. -/
def transports (k : Vec 4) (P : ℝ → Vec 4) :=
  P 0 = k ∧ (∀ t, IsNull (P t) ∧ 0 ≤ P t 0 * k 0) ∧
  ∀ j : Fin 4, j ≠ 0 → ∀ t, HasDerivAt (fun s => P s j)
    (∑ l, visibleCurrent B y j l t * k l) t

theorem spatial_drive (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (k : Vec 4) {j : Fin 4}
    (hj : j ≠ 0) (t : ℝ) :
    (∑ l, visibleCurrent B y j l t * k l) = visibleCurrent B y 1 1 t * k j := by
  have row (l : Fin 4) : spatialFrame j l = if l = j then 1 else 0 := by
    by_cases h : j = l
    · subst l; simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hj]
    simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hj,h,Ne.symm h]
  simp_rw [current_frame B y active shape unit run j,row]
  simp

theorem transport_iff (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0)
    {k : Vec 4} (hk : IsNull k) (P : ℝ → Vec 4) :
    transports B y k P ↔ P = fun t => currentWave B y a u t • k := by
  let W := currentWave B y a u
  have pos (s : ℝ) : 0 < W s := Real.sqrt_pos.mpr (run.1 s)
  have init : W 0 = 1 := by simp [W,currentWave,currentLevel]
  have target : transports B y k (fun t => W t • k) := by
    refine ⟨by simp [init],fun t => ⟨⟨?_,smul_ne_zero (pos t).ne' hk.2⟩,?_⟩,?_⟩
    · simp [minkowskiForm,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
        show k ⬝ᵥ (minkowskiMatrix 4 *ᵥ k) = 0 from hk.1]
    · change 0 ≤ W t * k 0 * k 0
      rw [mul_assoc]
      exact mul_nonneg (pos t).le (mul_self_nonneg _)
    · intro j hj t
      rw [spatial_drive B y active shape unit run k hj]
      exact ((current_dynamics B y active shape unit run ha).1 t).mul_const _
  refine ⟨fun ev => ?_,fun e => e.symm ▸ target⟩
  funext t j
  have spatial (i : Fin 4) (hi : i ≠ 0) : P t i = (W t • k) i := by
    have d (s : ℝ) := (ev.2.2 i hi s).sub (target.2.2 i hi s)
    have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv.trans (sub_self _)) t 0
    simpa [Pi.sub_apply,ev.1,init,sub_eq_zero] using e
  by_cases hj : j = 0
  · subst j
    have e := (ev.2.1 t).1.1
    have r := (target.2.1 t).1.1
    rw [minkowskiForm_eq] at e r
    have sum : (∑ i ∈ Finset.univ.erase (0 : Fin 4), P t i * P t i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin 4), (W t • k) i * (W t • k) i := by
      exact Finset.sum_congr rfl fun i hi => by rw [spatial i (Finset.mem_erase.mp hi).1]
    rw [sum] at e
    have sign := mul_nonneg (pos t).le (ev.2.1 t).2
    change P t 0 = W t * k 0
    simp only [Pi.smul_apply,smul_eq_mul] at e r
    have sq : (P t 0 - W t * k 0)^2 ≤ 0 := by nlinarith only [sign,e,r]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm sq (sq_nonneg _)))
  exact spatial j hj

theorem current_spine (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : infoScan B initial seed steps depth p) (unit : unitHidden B u)
    (run : CurrentRun B y a u) (ha : 0 < a) :
    let W := currentWave B y a u
    let H := hiddenRead B y u
    let L := fun t => W t ^ 2 * p
    ∃ F : Profile, F.1 0 = 0 ∧ wave F = W ∧ ArrayExchange B F y a u ∧
      (∀ P, transports B y ray P → ∀ t,
        Tendsto (gateInfo B initial seed steps depth (P t)) (𝓝[≠] 0) (𝓝 (L t))) ∧
      (∀ k, IsNull k → ∀ P, transports B y k P → ∀ t,
        Tendsto (gateEnergy B initial seed steps depth (P t)) (𝓝[≠] 0)
          (𝓝 ((modes B).temperature * L t * (k ⬝ᵥ (spatialFrame *ᵥ k))))) ∧
      ∀ x : Vec 4, einsteinL F (3 * (visibleCurrent B y 1 1 0 ^ 2 + H 0 ^ 2 - a^2)) x =
        scanMatter W a x + scanCorrection W a (H 0 - a) x := by
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp scan
  obtain ⟨F,init,eq,ev⟩ := current_profile B y hp shape unit run ha.ne'
  let L := fun t => currentWave B y a u t ^ 2 * power B
  have hist : GateHistory B initial seed F steps depth L :=
    (history_iff B initial seed F long deep).mpr (by rw [eq]; exact fun _ => rfl)
  have law := array_reduction B F y hp shape unit ev
  refine ⟨F,init,eq,ev,?_,?_,?_⟩
  · intro P tr t
    rw [(transport_iff B y hp shape unit run ha.ne' light P).mp tr,← eq]
    simpa [Conformal.probe,L,← eq,wave] using hist t
  · intro k hk P tr t
    rw [(transport_iff B y hp shape unit run ha.ne' hk P).mp tr,← eq]
    simpa only [L,← eq,Conformal.probe,wave] using scan_energy B initial seed F long deep scan hist (fun _ => t) k
  · intro x
    have pos : 0 < power B / (2*1*a^2) := by positivity
    have scale : a = ContactGeometry.rate B (power B / (2*1*a^2)) 1 := by
      rw [ContactGeometry.rate,show power B / (2 * (power B / (2*1*a^2)) * 1) = a^2 by
        field_simp,Real.sqrt_sq ha.le]
    have src := (profile_source B initial seed F long deep one_pos _).mpr rfl
    have matter := scan_coupling B initial seed F long deep hp one_pos ha scan hist src x
    have recov : scanWave (power B) L = currentWave B y a u :=
      (history_wave B F hp ((history_iff B initial seed F long deep).mp hist)).trans eq
    rw [recov] at matter
    have pred := exchange_field B F pos one_pos shape law scale x
    have w0 : wave F 0 = 1 := by simp [wave,init]
    have v0 : velocity F 0 = visibleCurrent B y 1 1 0 := by
      have d := wave_deriv F 0
      rw [eq] at d
      exact d.unique ((current_dynamics B y hp shape unit run ha.ne').1 0)
    rw [exchangeBalance,w0,v0,one_pow,mul_one,matter] at pred
    refine pred.trans (congrArg (_ + ·) ?_)
    have h := exchange_offset F law (x 0)
    rw [w0,one_pow,mul_one,eq] at h
    unfold exchangeStress exchangeFlux scanCorrection curveMode
    rw [eq,← h,add_sub_cancel]

/-- Four individual axes and their six distinct pair sums. No null test
enters the calibration. Axis zero is the specified reference channel. -/
def axisScan (steps depth : ℝ → ℕ) (p : ℝ) :=
  let D := fun i : Fin 4 => if i = 0 then 0 else p
  (∀ i, Tendsto (gateInfo B initial seed steps depth (basisVec i))
    (𝓝[≠] 0) (𝓝 (D i))) ∧
  ∀ i j, i ≠ j → Tendsto (gateInfo B initial seed steps depth (basisVec i + basisVec j))
    (𝓝[≠] 0) (𝓝 (D i + D j))

def matched (steps depth : ℝ → ℕ) (p : ℝ) (k : Vec 4) :=
  k ≠ 0 ∧ Tendsto (gateInfo B initial seed steps depth k)
    (𝓝[≠] 0) (𝓝 (p * k 0 ^ 2))

theorem axis_shape (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    axisScan B initial seed steps depth p ↔ form B = p • spatialFrame := by
  let D := fun i : Fin 4 => if i = 0 then 0 else p
  have diag (i : Fin 4) : (p • spatialFrame) i i = D i := by
    by_cases h : i = 0 <;> simp [D,spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,h]
  have off (i j : Fin 4) (ne : i ≠ j) : (p • spatialFrame) i j = 0 := by
    by_cases hi : i = 0
    · subst i
      simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,ne,Ne.symm ne]
    simp [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ,hi,ne]
  have axis (i : Fin 4) : Tendsto (gateInfo B initial seed steps depth (basisVec i))
      (𝓝[≠] 0) (𝓝 (form B i i)) := by
    rw [← basisVec_dotProduct_mulVec (form B) i i]
    exact running_correlations initial B seed long deep _
  have pair (i j : Fin 4) : Tendsto (gateInfo B initial seed steps depth (basisVec i + basisVec j))
      (𝓝[≠] 0) (𝓝 (form B i i + 2 * form B i j + form B j j)) := by
    have d := running_correlations initial B seed long deep (basisVec i + basisVec j)
    change Tendsto _ _ (𝓝 ((basisVec i + basisVec j) ⬝ᵥ (form B *ᵥ (basisVec i + basisVec j)))) at d
    rw [symm_quad_add (show (form B).IsSymm from (modes B).symmetric _),basisVec_dotProduct_mulVec,
      basisVec_dotProduct_mulVec,basisVec_dotProduct_mulVec] at d
    exact d
  constructor
  · intro test
    have e (i : Fin 4) : form B i i = D i := tendsto_nhds_unique (axis i) (test.1 i)
    ext i j
    by_cases h : i = j
    · subst j; rw [diag,e]
    have z : form B i i + 2 * form B i j + form B j j = D i + D j :=
      tendsto_nhds_unique (pair i j) (test.2 i j h)
    rw [off i j h]
    linarith [e i,e j]
  · intro shape
    constructor
    · intro i
      have l := axis i
      rw [shape,diag] at l
      exact l
    · intro i j h
      have l := pair i j
      rw [shape,diag,diag,off i j h,mul_zero,add_zero] at l
      exact l

theorem axis_scan (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    axisScan B initial seed steps depth p ↔ infoScan B initial seed steps depth p := by
  rw [axis_shape B initial seed long deep,scan_shape B initial seed long deep]
  constructor
  · intro e
    have h : power B = p := by
      rw [power,e,spatialFrame,smul_add,quad_comb,light.1,ContactGeometry.normalized]
      ring
    exact ⟨h,by rw [h,e]⟩
  · rintro ⟨rfl,h⟩
    exact h

theorem match_cone (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (k : Vec 4) :
    matched B initial seed steps depth p k ↔ IsNull k := by
  have lim : Tendsto (gateInfo B initial seed steps depth k) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ (form B *ᵥ k))) := running_correlations initial B seed long deep _
  rw [(axis_shape B initial seed long deep).mp scan,spatialFrame,smul_add,quad_comb] at lim
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨(mul_eq_zero.mp (add_eq_right.mp (tendsto_nhds_unique lim h))).resolve_left hp.ne',ne⟩
  · intro hk
    rw [hk.1,mul_zero,zero_add] at lim
    exact ⟨hk.2,lim⟩

theorem match_metric (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (A : FrameTensor) (sym : A.IsSymm) :
    (∀ k, matched B initial seed steps depth p k → k ⬝ᵥ (A *ᵥ k) = 0) ↔
      A = (-A 0 0) • minkowskiMatrix 4 := by
  constructor
  · intro test
    obtain ⟨r,eq,_⟩ := symm_eq_smul_minkowski_of_null_vanish (by decide : 3 ≤ 4) A sym
      (fun k hk => test k ((match_cone B initial seed long deep hp scan k).mpr hk))
    have h : -A 0 0 = r := by simp [eq,minkowskiMatrix]
    rwa [h]
  · intro eq k hk
    have lightK := (match_cone B initial seed long deep hp scan k).mp hk
    rw [eq,Matrix.smul_mulVec,dotProduct_smul,
      show k ⬝ᵥ (minkowskiMatrix 4 *ᵥ k) = 0 from lightK.1,smul_zero]

theorem null_clock {k : Vec 4} (hk : IsNull k) : k 0 ≠ 0 := by
  intro zero
  have eq := hk.1
  rw [minkowskiForm_eq,zero,zero_mul,neg_zero,zero_add] at eq
  have vanish := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ.erase (0 : Fin 4)) => mul_self_nonneg (k i))).mp eq
  apply hk.2
  funext i
  by_cases h : i = 0
  · exact h.symm ▸ zero
  exact mul_self_eq_zero.mp (vanish i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩))

theorem orientation_from_continuity {P : ℝ → Vec 4} (cont : Continuous fun t => P t 0)
    (rays : ∀ t, IsNull (P t)) (t : ℝ) : 0 < P t 0 * P 0 0 := by
  by_contra! h
  have c := cont.mul (continuous_const (y := P 0 0))
  obtain ⟨s,e⟩ := intermediate_value_univ t 0 c
    (show (0 : ℝ) ∈ Set.Icc (P t 0 * P 0 0) (P 0 0 * P 0 0) from ⟨h,mul_self_nonneg _⟩)
  exact (mul_ne_zero (null_clock (rays s)) (null_clock (rays 0))) e

def matchedPath (steps depth : ℝ → ℕ) (p : ℝ) (k : Vec 4) (P : ℝ → Vec 4) :=
  P 0 = k ∧ Continuous (fun t => P t 0) ∧
  (∀ t, matched B initial seed steps depth p (P t)) ∧
  ∀ j : Fin 4, j ≠ 0 → ∀ t, HasDerivAt (fun s => P s j)
    (∑ l, visibleCurrent B y j l t * k l) t

theorem matched_transport (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) {k : Vec 4} {P : ℝ → Vec 4}
    (path : matchedPath B initial seed y steps depth p k P) :
    matched B initial seed steps depth p k ∧ transports B y k P := by
  have rays (t : ℝ) := (match_cone B initial seed long deep hp scan _).mp (path.2.2.1 t)
  refine ⟨path.1 ▸ path.2.2.1 0,path.1,fun t => ⟨rays t,?_⟩,path.2.2.2⟩
  have e := orientation_from_continuity path.2.1 rays t
  rw [path.1] at e
  exact e.le

theorem matched_path_iff (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0)
    (k : Vec 4) (P : ℝ → Vec 4) :
    matchedPath B initial seed y steps depth p k P ↔
      matched B initial seed steps depth p k ∧ P = fun t => currentWave B y a u t • k := by
  have cone := match_cone B initial seed long deep hp scan
  have trans := matched_transport B initial seed y long deep hp scan (k := k) (P := P)
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp
    ((axis_scan B initial seed long deep).mp scan)
  constructor
  · intro path
    obtain ⟨m,tr⟩ := trans path
    exact ⟨m,(transport_iff B y hp shape unit run ha ((cone k).mp m) P).mp tr⟩
  · rintro ⟨m,e⟩
    have tr := (transport_iff B y hp shape unit run ha ((cone k).mp m) P).mpr e
    refine ⟨tr.1,?_,fun t => (cone _).mpr (tr.2.1 t).1,tr.2.2⟩
    rw [e]
    exact (current_smooth B y hp shape unit run ha).continuous.mul continuous_const

/-- Normalize the reference component by the signal of a transported
unit-reference ray. The cone alone does not specify this normalization. -/
def fitsReadings (steps depth : ℝ → ℕ) (p l : ℝ) (A : FrameTensor) :=
  A.IsSymm ∧ -A 0 0 * l = p ∧
  ∀ k, matched B initial seed steps depth p k → k ⬝ᵥ (A *ᵥ k) = 0

theorem readings_metric (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (x : Vec 4) (A : FrameTensor) :
    fitsReadings B initial seed steps depth p (wave f (x 0)^2 * p) A ↔
      A = atPoint x (ConformalTime.metric f).g := by
  have coord : atPoint x (ConformalTime.metric f).g =
      Real.exp (2 * f.1 (x 0)) • minkowskiMatrix 4 := by
    ext i j
    rfl
  have norm : Real.exp (2 * f.1 (x 0)) * (wave f (x 0)^2 * p) = p := by
    rw [wave,sq,← mul_assoc,← Real.exp_add,← Real.exp_add,
      show 2 * f.1 (x 0) + (-f.1 (x 0) + -f.1 (x 0)) = 0 by ring,Real.exp_zero,one_mul]
  rw [coord]
  constructor
  · rintro ⟨sym,scale,nulls⟩
    have e := (match_metric B initial seed long deep hp scan A sym).mp nulls
    have coeff := mul_right_cancel₀ (show wave f (x 0)^2 * p ≠ 0 by unfold wave; positivity)
      (scale.trans norm.symm)
    rwa [coeff] at e
  · rintro rfl
    refine ⟨(minkowskiMatrix_isSymm _).smul _,?_,?_⟩
    · simpa [minkowskiMatrix] using norm
    · apply (match_metric B initial seed long deep hp scan _ ((minkowskiMatrix_isSymm _).smul _)).mpr
      simp [minkowskiMatrix]

theorem measured_spine (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (unit : unitHidden B u)
    (run : CurrentRun B y a u) (ha : 0 < a) :
    let W := currentWave B y a u
    let H := hiddenRead B y u
    let L := fun t => W t ^ 2 * p
    ∃ F : Profile, F.1 0 = 0 ∧ wave F = W ∧
      (∃! P, matchedPath B initial seed y steps depth p ray P) ∧
      (∀ P, matchedPath B initial seed y steps depth p ray P → ∀ t,
        Tendsto (gateInfo B initial seed steps depth (P t)) (𝓝[≠] 0) (𝓝 (L t))) ∧
      (∀ k P, matchedPath B initial seed y steps depth p k P → ∀ t,
        Tendsto (gateEnergy B initial seed steps depth (P t)) (𝓝[≠] 0)
          (𝓝 ((modes B).temperature * L t * k 0 ^ 2))) ∧
      (∀ x : Vec 4, ∀ A, fitsReadings B initial seed steps depth p (L (x 0)) A ↔
        A = atPoint x (ConformalTime.metric F).g) ∧
      ∀ x : Vec 4, einsteinL F (3 * (visibleCurrent B y 1 1 0 ^ 2 + H 0 ^ 2 - a^2)) x =
        scanMatter W a x + scanCorrection W a (H 0 - a) x := by
  obtain ⟨F,start,eq,_,info,energy,field⟩ := current_spine B initial seed y long deep hp
    ((axis_scan B initial seed long deep).mp scan) unit run ha
  have cone := match_cone B initial seed long deep hp scan
  refine ⟨F,start,eq,?_,?_,?_,?_,field⟩
  · have iffP := matched_path_iff B initial seed y long deep hp scan unit run ha.ne' ray
    exact ⟨_,(iffP _).mpr ⟨(cone ray).mpr light,rfl⟩,fun P hP => ((iffP P).mp hP).2⟩
  · intro P path
    exact info P (matched_transport B initial seed y long deep hp scan path).2
  · intro k P path t
    obtain ⟨m,tr⟩ := matched_transport B initial seed y long deep hp scan path
    have hk := (cone k).mp m
    have e : k ⬝ᵥ (spatialFrame *ᵥ k) = k 0 ^ 2 := by
      simpa [spatialFrame,hk.1] using quad_comb 1 1 k
    simpa only [e] using energy k hk P tr t
  · intro x A
    rw [← eq]
    exact readings_metric B initial seed F long deep hp scan x A

/-- Parallel transport along the coordinate line (t,0,0,0).
The ray is a vector carried along this line. -/
def alongReference (G : Metric 4) (P : ℝ → Vec 4) :=
  ∀ t i, HasDerivAt (fun s => P s i)
    (-(∑ j, ev (t • basisVec 0) (gamma G i 0 j) * P t j)) t

theorem reference_connection (t : ℝ) (i j : Fin 4) :
    ev (t • basisVec 0) (gamma (ConformalTime.metric f) i 0 j) =
      ConformalFRW.δ i j * f.d1.1 t := by
  rw [ConformalTime.gamma_eq,map_mul,ev_lift]
  change ConformalFRW.γr i 0 j * f.d1.1 ((t • basisVec (0 : Fin 4)) 0) = _
  have e : ConformalFRW.γr i 0 j = ConformalFRW.δ i j := by
    by_cases h : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; norm_num [ConformalFRW.γr,minkowskiMatrix]
      simp [ConformalFRW.γr,minkowskiMatrix,ConformalFRW.δ,hj,Ne.symm hj]
    simp [ConformalFRW.γr,ConformalFRW.δ,h]
  rw [e]
  simp [basisVec]

theorem reference_iff (P : ℝ → Vec 4) :
    alongReference (ConformalTime.metric f) P ↔
      ∀ t i, HasDerivAt (fun s => P s i) (-f.d1.1 t * P t i) t := by
  unfold alongReference
  simp_rw [reference_connection f,mul_assoc]
  simp [ConformalFRW.δ]

theorem reference_scale (P : ℝ → Vec 4) :
    alongReference (ConformalTime.metric f) P ↔
      ∀ t, P t = Real.exp (f.1 0 - f.1 t) • P 0 := by
  rw [reference_iff]
  constructor
  · intro par t
    funext i
    have d (r : ℝ) : HasDerivAt (fun s => Real.exp (f.1 s) * P s i) 0 r := by
      have df : HasDerivAt f.1 (f.d1.1 r) r := (f.differentiable r).hasDerivAt
      exact (df.exp.mul (par r i)).congr_deriv (by ring)
    have e := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
      (fun r => (d r).deriv) t 0
    rw [Pi.smul_apply,smul_eq_mul,Real.exp_sub]
    apply mul_left_cancel₀ (Real.exp_pos (f.1 t)).ne'
    rw [e]
    field_simp
  · intro eq t i
    have df : HasDerivAt f.1 (f.d1.1 t) t := (f.differentiable t).hasDerivAt
    have e : (fun s => P s i) = fun s => Real.exp (f.1 0 - f.1 s) * P 0 i :=
      funext fun s => congrFun (eq s) i
    rw [e,eq t,Pi.smul_apply,smul_eq_mul]
    exact ((df.const_sub (f.1 0)).exp.mul_const (P 0 i)).congr_deriv (by ring)

theorem matched_parallel (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P) :
    alongReference (ConformalTime.metric f) P ↔
      ∀ t, Real.exp (f.1 0 - f.1 t) = currentWave B y a u t := by
  obtain ⟨m,e⟩ := (matched_path_iff B initial seed y long deep hp scan unit run ha k P).mp path
  have ne := null_clock ((match_cone B initial seed long deep hp scan k).mp m)
  rw [reference_scale]
  constructor
  · intro par t
    have d := congrFun ((par t).symm.trans (congrFun e t)) 0
    rw [path.1,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at d
    exact mul_right_cancel₀ ne d
  · intro eq t
    rw [path.1,eq]
    exact congrFun e t

theorem affine_ratio (t : ℝ) :
    deriv (affineClock f) t * Real.exp (f.1 0 - f.1 t)^2 = deriv (affineClock f) 0 := by
  rw [(clock_rate f t).deriv,(clock_rate f 0).deriv,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem clock_flux_iff (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P) :
    alongReference (ConformalTime.metric f) P ↔
      ∀ t, Tendsto (fun b => deriv (affineClock f) t * gateEnergy B initial seed steps depth (P t) b)
        (𝓝[≠] 0) (𝓝 (deriv (affineClock f) 0 * ((modes B).temperature * p * k 0 ^ 2))) := by
  obtain ⟨_,_,_,_,_,energy,_,_⟩ := measured_spine B initial seed y long deep hp scan unit run ha
  have ne := null_clock ((match_cone B initial seed long deep hp scan k).mp
    (matched_transport B initial seed y long deep hp scan path).1)
  have lim (t : ℝ) := (energy k P path t).const_mul (deriv (affineClock f) t)
  rw [matched_parallel B initial seed f y long deep hp scan unit run ha.ne' path]
  constructor
  · intro eq t
    have e := lim t
    dsimp only at e
    rw [← eq] at e
    rw [← affine_ratio f t]
    convert e using 2
    ring
  · intro test t
    have e := tendsto_nhds_unique (test t) (lim t)
    rw [← affine_ratio f t] at e
    have temp := Conformal.Collective.temperature_pos (modes B)
    have pos : 0 < deriv (affineClock f) t := by rw [(clock_rate f t).deriv]; positivity
    have sqr : Real.exp (f.1 0 - f.1 t)^2 = currentWave B y a u t ^ 2 := by
      apply mul_left_cancel₀ (show deriv (affineClock f) t * (modes B).temperature * p * k 0 ^ 2 ≠ 0
        by positivity)
      linear_combination e
    exact (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp sqr

def fluxClock (steps depth : ℝ → ℕ) (p : ℝ) (P : ℝ → Vec 4) (C : ℝ → ℝ) :=
  C 0 = 0 ∧ Differentiable ℝ C ∧
  ∀ t, Tendsto (fun b => deriv C t * gateEnergy B initial seed steps depth (P t) b)
    (𝓝[≠] 0) (𝓝 ((modes B).temperature * p * P 0 0 ^ 2))

theorem flux_unique (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u) (C : ℝ → ℝ) :
    fluxClock B initial seed steps depth p P C ↔ C = affineClock f := by
  have par := (matched_parallel B initial seed f y long deep hp scan unit run ha.ne' path).mpr
    (fun t => by rw [init,zero_sub,← eq]; rfl)
  have flux := (clock_flux_iff B initial seed f y long deep hp scan unit run ha path).mp par
  have base : deriv (affineClock f) 0 = 1 := by rw [(clock_rate f 0).deriv,init,mul_zero,Real.exp_zero]
  have ok : fluxClock B initial seed steps depth p P (affineClock f) := by
    refine ⟨Conformal.Affine.origin _,fun t => (clock_rate f t).differentiableAt,fun t => ?_⟩
    simpa only [base,one_mul,path.1] using flux t
  refine ⟨?_,fun e => e.symm ▸ ok⟩
  rintro ⟨origin,diff,test⟩
  obtain ⟨_,_,_,_,_,energy,_,_⟩ := measured_spine B initial seed y long deep hp scan unit run ha
  have ne := null_clock ((match_cone B initial seed long deep hp scan k).mp
    (matched_transport B initial seed y long deep hp scan path).1)
  have d (t : ℝ) : HasDerivAt (C - affineClock f) 0 t := by
    have e := (tendsto_nhds_unique ((energy k P path t).const_mul (deriv C t)) (test t)).trans
      (tendsto_nhds_unique (ok.2.2 t)
        ((energy k P path t).const_mul (deriv (affineClock f) t)))
    have temp := Conformal.Collective.temperature_pos (modes B)
    have w : 0 < currentWave B y a u t := Real.sqrt_pos.mpr (run.1 t)
    have slope := mul_right_cancel₀ (show (modes B).temperature *
      (currentWave B y a u t ^ 2 * p) * k 0 ^ 2 ≠ 0 by positivity) e
    exact ((diff t).hasDerivAt.sub (ok.2.1 t).hasDerivAt).congr_deriv (sub_eq_zero.mpr slope)
  funext t
  have e := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t 0
  simpa [Pi.sub_apply,origin,ok.1,sub_eq_zero] using e

theorem reference_unique (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : a ≠ 0)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (eq : wave f = currentWave B y a u) (G : Profile) :
    alongReference (ConformalTime.metric G) P ↔ ∀ t, G.1 t = f.1 t + G.1 0 := by
  rw [matched_parallel B initial seed G y long deep hp scan unit run ha path]
  apply forall_congr'
  intro t
  rw [← eq,wave,Real.exp_injective.eq_iff]
  constructor <;> intro e <;> linarith

theorem clock_metric (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (x : Vec 4) (A : FrameTensor) :
    (A.IsSymm ∧ -A 0 0 = deriv (affineClock f) (x 0) ∧
      ∀ k, matched B initial seed steps depth p k → k ⬝ᵥ (A *ᵥ k) = 0) ↔
      A = atPoint x (ConformalTime.metric f).g := by
  have coord : atPoint x (ConformalTime.metric f).g =
      Real.exp (2 * f.1 (x 0)) • minkowskiMatrix 4 := by ext i j; rfl
  rw [coord,(clock_rate f _).deriv]
  constructor
  · rintro ⟨sym,e,nulls⟩
    exact ((match_metric B initial seed long deep hp scan A sym).mp nulls).trans (by rw [e])
  · rintro rfl
    refine ⟨(minkowskiMatrix_isSymm _).smul _,by simp [minkowskiMatrix],?_⟩
    apply (match_metric B initial seed long deep hp scan _ ((minkowskiMatrix_isSymm _).smul _)).mpr
    simp [minkowskiMatrix]

theorem flux_spine (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (unit : unitHidden B u)
    (run : CurrentRun B y a u) (ha : 0 < a) :
    let W := currentWave B y a u
    let H := hiddenRead B y u
    ∃ F : Profile, F.1 0 = 0 ∧ wave F = W ∧
      (∃! P, matchedPath B initial seed y steps depth p ray P) ∧
      (∀ k P, matchedPath B initial seed y steps depth p k P →
        (∀ G : Profile, alongReference (ConformalTime.metric G) P ↔
          ∀ t, G.1 t = F.1 t + G.1 0) ∧
        ∀ C, fluxClock B initial seed steps depth p P C ↔ C = affineClock F) ∧
      (∀ x : Vec 4, ∀ A : FrameTensor, (A.IsSymm ∧ -A 0 0 = deriv (affineClock F) (x 0) ∧
        ∀ k, matched B initial seed steps depth p k → k ⬝ᵥ (A *ᵥ k) = 0) ↔
        A = atPoint x (ConformalTime.metric F).g) ∧
      ∀ x : Vec 4, einsteinL F (3 * (visibleCurrent B y 1 1 0 ^ 2 + H 0 ^ 2 - a^2)) x =
        scanMatter W a x + scanCorrection W a (H 0 - a) x := by
  obtain ⟨F,start,eq,path,_,_,_,field⟩ := measured_spine B initial seed y long deep hp scan unit run ha
  exact ⟨F,start,eq,path,fun _ _ tr =>
    ⟨reference_unique B initial seed F y long deep hp scan unit run ha.ne' tr eq,
      flux_unique B initial seed F y long deep hp scan unit run ha tr start eq⟩,
    clock_metric B initial seed F long deep hp scan,field⟩

/-- At drive b the unscaled expected excitation of a single gate is
b² times its response. The budget counts identical copies additively. -/
def batchCount (budget : ℝ) (E : ℝ → ℝ) (b : ℝ) : ℕ :=
  ⌊budget / (b^2 * E b)⌋₊

def batchRate (N : ℝ → ℕ) (b : ℝ) := b^2 * (N b : ℝ)
def batchTotal (N : ℝ → ℕ) (E : ℝ → ℝ) (b : ℝ) := (N b : ℝ) * (b^2 * E b)

variable {E : ℝ → ℝ} {cost budget : ℝ}

theorem batch_affordable (fund : 0 < budget) (pos : 0 < cost)
    (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), ∀ m : ℕ,
      (m : ℝ) * (b^2 * E b) ≤ budget ↔ m ≤ batchCount budget E b := by
  filter_upwards [lim.eventually (lt_mem_nhds pos),self_mem_nhdsWithin] with b hb ne
  have nz : b ≠ 0 := ne
  have price := mul_pos (sq_pos_of_ne_zero nz) hb
  intro m
  rw [batchCount,Nat.le_floor_iff (div_pos fund price).le,le_div_iff₀ price]

theorem batch_remainder (fund : 0 < budget) (pos : 0 < cost)
    (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      0 ≤ budget - batchTotal (batchCount budget E) E b ∧
      budget - batchTotal (batchCount budget E) E b < b^2 * E b := by
  filter_upwards [batch_affordable fund pos lim] with b ok
  have too := not_le.mp (mt (ok (batchCount budget E b + 1)).mp (Nat.not_succ_le_self _))
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at too
  exact ⟨sub_nonneg.mpr ((ok _).mpr le_rfl),by unfold batchTotal; linarith⟩

theorem batch_spend (fund : 0 < budget) (pos : 0 < cost)
    (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) :
    Tendsto (batchTotal (batchCount budget E) E) (𝓝[≠] 0) (𝓝 budget) := by
  have price : Tendsto (fun b => b^2 * E b) (𝓝[≠] 0) (𝓝 0) := by
    have b : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (b.pow 2).mul lim
  have bounds := batch_remainder fund pos lim
  have low := tendsto_const_nhds (x := budget) |>.sub price
  rw [sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (bounds.mono fun _ h => by linarith [h.2])
    (bounds.mono fun _ h => sub_nonneg.mp h.1)

theorem spend_rate (pos : 0 < cost) (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) (N : ℝ → ℕ) :
    Tendsto (batchTotal N E) (𝓝[≠] 0) (𝓝 budget) ↔
      Tendsto (batchRate N) (𝓝[≠] 0) (𝓝 (budget / cost)) := by
  have eq : batchTotal N E = fun b => batchRate N b * E b := by
    funext b
    unfold batchTotal batchRate
    ring
  rw [eq]
  constructor
  · intro l
    apply (l.div lim pos.ne').congr'
    filter_upwards [lim.eventually (lt_mem_nhds pos)] with b hb
    exact mul_div_cancel_right₀ _ (ne_of_gt hb)
  · intro l
    simpa only [div_mul_cancel₀ _ pos.ne'] using l.mul lim

def referenceBudget (p : ℝ) (P : ℝ → Vec 4) :=
  (modes B).temperature * p * P 0 0 ^ 2

def gateCount (steps depth : ℝ → ℕ) (p : ℝ) (P : ℝ → Vec 4) (t : ℝ) :=
  batchCount (referenceBudget B p P) (gateEnergy B initial seed steps depth (P t))

theorem matched_limits (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) {k : Vec 4} {P : ℝ → Vec 4}
    (path : matchedPath B initial seed y steps depth p k P) (t : ℝ) :
    0 < referenceBudget B p P ∧ 0 < p * P t 0 ^ 2 ∧
    Tendsto (gateInfo B initial seed steps depth (P t)) (𝓝[≠] 0) (𝓝 (p * P t 0 ^ 2)) ∧
    Tendsto (gateEnergy B initial seed steps depth (P t)) (𝓝[≠] 0)
      (𝓝 ((modes B).temperature * (p * P t 0 ^ 2))) := by
  have temp := Conformal.Collective.temperature_pos (modes B)
  have ne (s : ℝ) := null_clock ((match_cone B initial seed long deep hp scan _).mp
    (path.2.2.1 s))
  have info := (path.2.2.1 t).2
  refine ⟨mul_pos (mul_pos temp hp) (sq_pos_of_ne_zero (ne 0)),
    mul_pos hp (sq_pos_of_ne_zero (ne t)),info,?_⟩
  have lim : Tendsto (gateInfo B initial seed steps depth (P t)) (𝓝[≠] 0)
      (𝓝 (P t ⬝ᵥ (form B *ᵥ P t))) := running_correlations initial B seed long deep _
  rw [← tendsto_nhds_unique lim info]
  exact gate_energy_limit B initial seed long deep _

theorem batch_information (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) {k : Vec 4} {P : ℝ → Vec 4}
    (path : matchedPath B initial seed y steps depth p k P) (t : ℝ) (N : ℝ → ℕ) :
    Tendsto (batchTotal N (gateEnergy B initial seed steps depth (P t))) (𝓝[≠] 0)
      (𝓝 (referenceBudget B p P)) ↔
    Tendsto (batchTotal N (gateInfo B initial seed steps depth (P t))) (𝓝[≠] 0)
      (𝓝 (p * P 0 0 ^ 2)) := by
  obtain ⟨_,pos,info,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have temp := Conformal.Collective.temperature_pos (modes B)
  rw [spend_rate (mul_pos temp pos) energy,spend_rate pos info,referenceBudget,
    mul_assoc,mul_div_mul_left _ _ temp.ne']

theorem batch_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u) (t : ℝ) (N : ℝ → ℕ) :
    Tendsto (batchTotal N (gateEnergy B initial seed steps depth (P t))) (𝓝[≠] 0)
      (𝓝 (referenceBudget B p P)) ↔
    Tendsto (batchRate N) (𝓝[≠] 0) (𝓝 (deriv (affineClock f) t)) := by
  obtain ⟨_,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have price := mul_pos (Conformal.Collective.temperature_pos (modes B)) pos
  have clock := (flux_unique B initial seed f y long deep hp scan unit run ha path init eq _).mpr rfl
  have e : referenceBudget B p P / ((modes B).temperature * (p * P t 0 ^ 2)) =
      deriv (affineClock f) t := (div_eq_iff price.ne').mpr
    (tendsto_nhds_unique (clock.2.2 t) (energy.const_mul _))
  rw [spend_rate price energy,e]

theorem packing_ratio {D : ℝ → ℝ} {base : ℝ}
    (fund : 0 < budget) (pos : 0 < cost) (start : 0 < base)
    (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) (ref : Tendsto D (𝓝[≠] 0) (𝓝 base)) :
    Tendsto (fun b => (batchCount budget E b : ℝ) / batchCount budget D b)
      (𝓝[≠] 0) (𝓝 (base / cost)) := by
  have e := (spend_rate pos lim _).mp (batch_spend fund pos lim)
  have d := (spend_rate start ref _).mp (batch_spend fund start ref)
  have q := e.div d (div_pos fund start).ne'
  rw [show budget / cost / (budget / base) = base / cost by field_simp] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (show b ≠ 0 from hb))

def countRatio (steps depth : ℝ → ℕ) (budget : ℝ) (P : ℝ → Vec 4) (t b : ℝ) :=
  (batchCount budget (gateEnergy B initial seed steps depth (P t)) b : ℝ) /
    batchCount budget (gateEnergy B initial seed steps depth (P 0)) b

theorem ratio_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u)
    (fund : 0 < budget) (t : ℝ) :
    Tendsto (countRatio B initial seed steps depth budget P t) (𝓝[≠] 0)
      (𝓝 (deriv (affineClock f) t)) := by
  obtain ⟨_,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  obtain ⟨_,start,_,ref⟩ := matched_limits B initial seed y long deep hp scan path 0
  have temp := Conformal.Collective.temperature_pos (modes B)
  have lim := packing_ratio fund (mul_pos temp pos) (mul_pos temp start) energy ref
  have clock := (flux_unique B initial seed f y long deep hp scan unit run ha path init eq _).mpr rfl
  have e := tendsto_nhds_unique (clock.2.2 t) (energy.const_mul _)
  rw [mul_assoc (modes B).temperature p] at e
  rw [(div_eq_iff (mul_pos temp pos).ne').mpr e] at lim
  exact lim

theorem packing_spine (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p) (unit : unitHidden B u)
    (run : CurrentRun B y a u) (ha : 0 < a) :
    let W := currentWave B y a u
    let H := hiddenRead B y u
    ∃ F : Profile, F.1 0 = 0 ∧ wave F = W ∧
      (∃! P, matchedPath B initial seed y steps depth p ray P) ∧
      (∀ k P, matchedPath B initial seed y steps depth p k P → ∀ t,
        (∀ q : ℝ, 0 < q → Tendsto (countRatio B initial seed steps depth q P t)
          (𝓝[≠] 0) (𝓝 (deriv (affineClock F) t))) ∧
        Tendsto (batchTotal (gateCount B initial seed steps depth p P t)
          (gateInfo B initial seed steps depth (P t))) (𝓝[≠] 0) (𝓝 (p * P 0 0 ^ 2))) ∧
      ∀ x : Vec 4, einsteinL F (3 * (visibleCurrent B y 1 1 0 ^ 2 + H 0 ^ 2 - a^2)) x =
        scanMatter W a x + scanCorrection W a (H 0 - a) x := by
  obtain ⟨F,start,eq,path,_,_,_,field⟩ := measured_spine B initial seed y long deep hp scan unit run ha
  refine ⟨F,start,eq,path,?_,field⟩
  intro k P tr t
  obtain ⟨fund,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan tr t
  refine ⟨fun _ hq => ratio_clock B initial seed F y long deep hp scan unit run ha tr start eq hq t,
    (batch_information B initial seed y long deep hp scan tr t _).mp ?_⟩
  exact batch_spend fund (mul_pos (Conformal.Collective.temperature_pos _) pos) energy

theorem batch_growth (fund : 0 < budget) (pos : 0 < cost)
    (lim : Tendsto E (𝓝[≠] 0) (𝓝 cost)) :
    Tendsto (batchCount budget E) (𝓝[≠] 0) atTop := by
  have full := (spend_rate pos lim _).mp (batch_spend fund pos lim)
  have b : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_atTop.2
  intro m
  have small : Tendsto (fun x => x^2 * (m : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (b.pow 2).mul_const (m : ℝ)
  filter_upwards [small.eventually_lt full (div_pos fund pos)] with x hx
  by_contra! h
  exact (not_le_of_gt hx) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (sq_nonneg _))

open ThermalDigits.Response

/-- Separate clearing of each contact address, including its undriven price. -/
def addressPrice (steps depth : ℝ → ℕ) (bath : ThermalBath) (k : Vec 4) (b : ℝ) :=
  ∑ i, threshold (contactRun (initial i) ((running B seed (steps b)).valid i).1
    (depth b) (B.row i) b) bath k

def addressBase (bath : ThermalBath) :=
  ∑ i, bath.kT * Real.binEntropy (excited ((modes B).base i))

def extraPrice (steps depth : ℝ → ℕ) (bath : ThermalBath) (k : Vec 4) (b : ℝ) :=
  excessSignal (running B seed (steps b)) initial bath depth k b

variable (bath : ThermalBath)

theorem address_positive (many : 0 < n) : 0 < addressBase B bath := by
  apply Finset.sum_pos _ ⟨⟨0,many⟩,Finset.mem_univ _⟩
  intro i _
  have pos := ((modes B).valid i).1
  apply mul_pos bath.kT_pos
  apply Real.binEntropy_pos
  · unfold excited; positivity
  · exact (div_lt_iff₀ (by positivity : 0 < 1+(modes B).base i)).mpr (by linarith)

theorem address_limit (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4) :
    Tendsto (addressPrice B initial seed steps depth bath k) (𝓝[≠] 0) (𝓝 (addressBase B bath)) := by
  unfold addressPrice addressBase
  apply tendsto_finsetSum
  intro i _
  have hx := moving_last (initial i) ((modes B).valid i).1
    (fun t => ((running B seed (steps t)).valid i).1) ((modes B).valid i).2
    (running_base B seed long i) deep
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy : Tendsto (fun t => pop (last (initial i) ((running B seed (steps t)).valid i).1
      (depth t)) (t * (B.row i ⬝ᵥ k))) (𝓝[≠] 0) (𝓝 (excited ((modes B).base i))) := by
    simpa [pop] using hx.add (((hx.const_mul 2).const_sub 1).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp (ht.mul_const (B.row i ⬝ᵥ k))).pow 2))
  simp only [threshold,contact_load]
  exact (Real.binEntropy_continuous.continuousAt.tendsto.comp hy).const_mul bath.kT

theorem address_split (k : Vec 4) (b : ℝ) (ne : b ≠ 0) :
    addressPrice B initial seed steps depth bath k b =
      addressPrice B initial seed steps depth bath 0 b +
        b^2 * extraPrice B initial seed steps depth bath k b := by
  unfold addressPrice extraPrice excessSignal
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
  simp only [threshold,contact_load,running,dotProduct_zero,mul_zero,zero_mul,add_sub_cancel]

/-- Additive accounting assumes that the contact clear is a separate charge. -/
def fullPrice (steps depth : ℝ → ℕ) (bath : ThermalBath) (k : Vec 4) (b : ℝ) :=
  b^2 * gateEnergy B initial seed steps depth k b + addressPrice B initial seed steps depth bath k b

def fullCount (steps depth : ℝ → ℕ) (bath : ThermalBath) (budget : ℝ) (k : Vec 4) (b : ℝ) :=
  ⌊budget / fullPrice B initial seed steps depth bath k b⌋₊

def extraResponse (steps depth : ℝ → ℕ) (bath : ThermalBath) (k : Vec 4) (b : ℝ) :=
  gateEnergy B initial seed steps depth k b + extraPrice B initial seed steps depth bath k b

theorem full_limit (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4) :
    Tendsto (fullPrice B initial seed steps depth bath k) (𝓝[≠] 0) (𝓝 (addressBase B bath)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold fullPrice
  simpa using ((ht.pow 2).mul (gate_energy_limit B initial seed long deep k)).add
    (address_limit B initial seed bath long deep k)

theorem full_rate (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (fund : 0 < budget) (k : Vec 4) :
    Tendsto (batchRate (fullCount B initial seed steps depth bath budget k)) (𝓝[≠] 0) (𝓝 0) := by
  have base := address_positive B bath many
  have lim := full_limit B initial seed bath long deep k
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have upper := (ht.pow 2).mul ((tendsto_const_nhds (x := budget)).div lim base.ne')
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [lim.eventually (lt_mem_nhds base)] with b hb
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (div_pos fund hb).le) (sq_nonneg b)

theorem full_plateau (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (k : Vec 4) {m : ℕ}
    (low : (m : ℝ) * addressBase B bath < budget)
    (high : budget < ((m : ℝ)+1) * addressBase B bath) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), fullCount B initial seed steps depth bath budget k b = m := by
  have base := address_positive B bath many
  have lim := (tendsto_const_nhds (x := budget)).div (full_limit B initial seed bath long deep k) base.ne'
  filter_upwards [lim.eventually (lt_mem_nhds ((lt_div_iff₀ base).mpr low)),
    lim.eventually (gt_mem_nhds ((div_lt_iff₀ base).mpr high))] with b l h
  exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) l.le) |>.mpr ⟨l.le,h⟩

theorem extra_limit (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) {k : Vec 4}
    (m : matched B initial seed steps depth p k) :
    Tendsto (extraResponse B initial seed steps depth bath k) (𝓝[≠] 0)
      (𝓝 (((modes B).temperature + bath.kT) * (p * k 0 ^ 2))) := by
  have info : Tendsto (gateInfo B initial seed steps depth k) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ (form B *ᵥ k))) := running_correlations initial B seed long deep _
  rw [← tendsto_nhds_unique info m.2,add_mul]
  exact (gate_energy_limit B initial seed long deep k).add
    (running_reset initial B seed bath long deep k)

theorem full_information (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (fund : 0 < budget) (k : Vec 4) :
    Tendsto (batchTotal (fullCount B initial seed steps depth bath budget k)
      (gateInfo B initial seed steps depth k)) (𝓝[≠] 0) (𝓝 0) := by
  have info : Tendsto (gateInfo B initial seed steps depth k) (𝓝[≠] 0)
      (𝓝 (k ⬝ᵥ (form B *ᵥ k))) := running_correlations initial B seed long deep _
  have e := (full_rate B initial seed bath long deep many fund k).mul info
  rw [zero_mul] at e
  apply e.congr'
  filter_upwards with b
  unfold batchRate batchTotal
  ring

def extraRatio (steps depth : ℝ → ℕ) (bath : ThermalBath) (budget : ℝ)
    (P : ℝ → Vec 4) (t b : ℝ) :=
  (batchCount budget (extraResponse B initial seed steps depth bath (P t)) b : ℝ) /
    batchCount budget (extraResponse B initial seed steps depth bath (P 0)) b

theorem extra_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u)
    (fund : 0 < budget) (t : ℝ) :
    Tendsto (extraRatio B initial seed steps depth bath budget P t) (𝓝[≠] 0)
      (𝓝 (deriv (affineClock f) t)) := by
  have lim (s : ℝ) := extra_limit B initial seed bath long deep (path.2.2.1 s)
  have pos (s : ℝ) := (matched_limits B initial seed y long deep hp scan path s).2.1
  have temp := Conformal.Collective.temperature_pos (modes B)
  have price (s : ℝ) := mul_pos (add_pos temp bath.kT_pos) (pos s)
  have e := packing_ratio fund (price t) (price 0) (lim t) (lim 0)
  rw [mul_div_mul_left _ _ (add_pos temp bath.kT_pos).ne'] at e
  have energy (s : ℝ) := (matched_limits B initial seed y long deep hp scan path s).2.2.2
  have d := packing_ratio fund (mul_pos temp (pos t)) (mul_pos temp (pos 0)) (energy t) (energy 0)
  rw [mul_div_mul_left _ _ temp.ne'] at d
  have r := ratio_clock B initial seed f y long deep hp scan unit run ha path init eq fund t
  rwa [← tendsto_nhds_unique d r]

theorem reset_comparison (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u)
    {m : ℕ} (hm : 0 < m)
    (low : (m : ℝ) * addressBase B bath < budget)
    (high : budget < ((m : ℝ)+1) * addressBase B bath) (t : ℝ) :
    Tendsto (extraRatio B initial seed steps depth bath budget P t) (𝓝[≠] 0)
      (𝓝 (deriv (affineClock f) t)) ∧
    ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      (fullCount B initial seed steps depth bath budget (P t) b : ℝ) /
      fullCount B initial seed steps depth bath budget (P 0) b = 1 := by
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp
    ((axis_scan B initial seed long deep).mp scan)
  have rank := (shape_capacity B hp shape).1
  have many : 0 < n := by omega
  have fund := lt_trans (mul_pos (Nat.cast_pos.mpr hm) (address_positive B bath many)) low
  refine ⟨extra_clock B initial seed f y bath long deep hp scan unit run ha path init eq fund t,?_⟩
  filter_upwards [full_plateau B initial seed bath long deep many (P t) low high,
    full_plateau B initial seed bath long deep many (P 0) low high] with b l r
  rw [l,r,div_self (Nat.cast_ne_zero.mpr hm.ne')]

open ThermalDigits.ContactRecovery

/-- The measured pointer of the actual finite feedback gate. -/
def pointerLaw (steps depth : ℝ → ℕ) (k : Vec 4) (b : ℝ) (i : Fin n) :=
  label (initial i) ((running B seed (steps b)).valid i).1 (B.extra i + 2)
    (depth b) (b * (B.row i ⬝ᵥ k))

theorem pointer_observed (k : Vec 4) (b : ℝ) (i : Fin n) :
    pointerLaw B initial seed steps depth k b i =
    observed (initial i) ((running B seed (steps b)).valid i).1
      (depth b) (b * (B.row i ⬝ᵥ k)) := by
  rw [pointerLaw,label,(moved_state _).2]
  ext j
  simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
  exact congrArg Complex.re (sign_diag ((running B seed (steps b)).valid i).1 (B.extra i + 2)
    (unitaryConj (rotate (b * (B.row i ⬝ᵥ k)))
      (classicalState (pair (initial i) ((running B seed (steps b)).valid i).1 (depth b))).mat) j)

theorem pointer_price (k : Vec 4) (b : ℝ) :
    (∑ i, bath.kT * shannonEntropy (pointerLaw B initial seed steps depth k b i)) =
      addressPrice B initial seed steps depth bath k b := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pointer_observed,Response.binary,ContactField.born,threshold,contact_load]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def clearNow (p : ProbDist (Fin 2)) (keep : Fin 2 → Y) :=
  bath.kT * (shannonEntropy p - shannonEntropy (pushDist keep p))

def clearLater (p : ProbDist (Fin 2)) (keep : Fin 2 → Y) :=
  bath.kT * shannonEntropy (pushDist keep p)

theorem pointer_clear (p : ProbDist (Fin 2)) (keep : Fin 2 → Y) (Q : ℝ) :
    RecordRecovery.ClearGiven bath p id keep 0 Q ↔ clearNow bath p keep ≤ Q := by
  have inj : Function.Injective (fun i => (id i,keep i)) := fun _ _ e => congrArg Prod.fst e
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn]
  rfl

theorem retained_clear (p : ProbDist (Fin 2)) (keep : Fin 2 → Y) (Q : ℝ) :
    RecordRecovery.ClearGiven bath p keep (fun _ => ()) (keep 0) Q ↔
      clearLater bath p keep ≤ Q := by
  have inj : Function.Injective (fun i : Y => (i,())) := fun _ _ e => congrArg Prod.fst e
  have eq := (shannonEntropy_push_eq_iff_injOn _ (pushDist keep p)).mpr inj.injOn
  rw [pushDist_pushDist,Function.comp_def] at eq
  rw [RecordRecovery.clear_given_iff,eq,pushDist_const,shannonEntropy_pointMass,sub_zero]
  rfl

theorem joint_clear (p : ProbDist (Fin 2)) (keep : Fin 2 → Y) (Q : ℝ) :
    (∃ A D : ℝ, RecordRecovery.ClearGiven bath p id keep 0 A ∧
      RecordRecovery.ClearGiven bath p keep (fun _ => ()) (keep 0) D ∧ A + D ≤ Q) ↔
    bath.kT * shannonEntropy p ≤ Q := by
  simp only [pointer_clear,retained_clear,clearNow,clearLater]
  constructor
  · rintro ⟨A,D,h,g,paid⟩
    linarith
  · intro paid
    exact ⟨_,_,le_rfl,le_rfl,by linarith⟩

def immediate (steps depth : ℝ → ℕ) (k : Vec 4) (keep : Fin n → Fin 2 → Y) (b : ℝ) :=
  ∑ i, clearNow bath (pointerLaw B initial seed steps depth k b i) (keep i)

def deferred (steps depth : ℝ → ℕ) (k : Vec 4) (keep : Fin n → Fin 2 → Y) (b : ℝ) :=
  ∑ i, clearLater bath (pointerLaw B initial seed steps depth k b i) (keep i)

theorem pointer_ledger (k : Vec 4) (keep : Fin n → Fin 2 → Y) (b : ℝ) :
    immediate B initial seed bath steps depth k keep b +
      deferred B initial seed bath steps depth k keep b =
      addressPrice B initial seed steps depth bath k b := by
  rw [immediate,deferred,← Finset.sum_add_distrib,← pointer_price]
  apply Finset.sum_congr rfl
  intro i _
  unfold clearNow clearLater
  ring

theorem copy_ledger (k : Vec 4) (b : ℝ) :
    immediate B initial seed bath steps depth k (fun _ => id) b = 0 ∧
    deferred B initial seed bath steps depth k (fun _ => id) b =
      addressPrice B initial seed steps depth bath k b := by
  have e : immediate B initial seed bath steps depth k (fun _ => id) b = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [clearNow,(shannonEntropy_push_eq_iff_injOn id _).mpr Function.injective_id.injOn,
      sub_self,mul_zero]
  exact ⟨e,by simpa only [e,zero_add] using
    pointer_ledger B initial seed (steps := steps) (depth := depth) bath k (fun _ => id) b⟩

theorem finite_clearance (k : Vec 4) (keep : Fin n → Fin 2 → Y) (b Q : ℝ) :
    (∃ A D : Fin n → ℝ, (∀ i, RecordRecovery.ClearGiven bath
        (pointerLaw B initial seed steps depth k b i) id (keep i) 0 (A i)) ∧
      (∀ i, RecordRecovery.ClearGiven bath (pointerLaw B initial seed steps depth k b i)
        (keep i) (fun _ => ()) (keep i 0) (D i)) ∧ (∑ i, A i) + (∑ i, D i) ≤ Q) ↔
      addressPrice B initial seed steps depth bath k b ≤ Q := by
  simp only [pointer_clear,retained_clear]
  rw [← pointer_ledger B initial seed bath k keep b]
  constructor
  · rintro ⟨A,D,h,g,paid⟩
    exact (add_le_add (Finset.sum_le_sum (fun i _ => h i))
      (Finset.sum_le_sum (fun i _ => g i))).trans paid
  · intro paid
    exact ⟨_,_,fun _ => le_rfl,fun _ => le_rfl,paid⟩

theorem reset_growth (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (k : Vec 4)
    {N : ℝ → ℕ} (grow : Tendsto N (𝓝[≠] 0) atTop) :
    Tendsto (fun b => (N b : ℝ) * addressPrice B initial seed steps depth bath k b)
      (𝓝[≠] 0) atTop := by
  have copies : Tendsto (fun b => (N b : ℝ)) (𝓝[≠] 0) atTop :=
    tendsto_natCast_atTop_iff.mpr grow
  exact copies.atTop_mul_pos (address_positive B bath many)
    (address_limit B initial seed bath long deep k)

theorem bit_growth (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4) (i : Fin n)
    {N : ℝ → ℕ} (grow : Tendsto N (𝓝[≠] 0) atTop) :
    Tendsto (fun b => (N b : ℝ) * (bath.kT *
      shannonEntropy (pointerLaw B initial seed steps depth k b i))) (𝓝[≠] 0) atTop := by
  have copies : Tendsto (fun b => (N b : ℝ)) (𝓝[≠] 0) atTop := tendsto_natCast_atTop_iff.mpr grow
  have pos := ((modes B).valid i).1
  have cost : 0 < bath.kT * Real.binEntropy (excited ((modes B).base i)) :=
    mul_pos bath.kT_pos (Real.binEntropy_pos (by unfold excited; positivity)
      ((div_lt_iff₀ (by positivity : 0 < 1+(modes B).base i)).mpr (by linarith)))
  apply copies.atTop_mul_pos cost
  have hx := moving_last (initial i) ((modes B).valid i).1
    (fun t => ((running B seed (steps t)).valid i).1) ((modes B).valid i).2
    (running_base B seed long i) deep
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy : Tendsto (fun t => pop (last (initial i) ((running B seed (steps t)).valid i).1
      (depth t)) (t * (B.row i ⬝ᵥ k))) (𝓝[≠] 0) (𝓝 (excited ((modes B).base i))) := by
    simpa [pop] using hx.add (((hx.const_mul 2).const_sub 1).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp (ht.mul_const (B.row i ⬝ᵥ k))).pow 2))
  simp only [pointer_observed,Response.binary,ContactField.born]
  exact (Real.binEntropy_continuous.continuousAt.tendsto.comp hy).const_mul bath.kT

theorem retain_bit (p : ProbDist (Fin 2)) (keep : Fin 2 → Y)
    (cheap : clearNow bath p keep < bath.kT * shannonEntropy p) : Function.Injective keep := by
  by_contra h
  have eq : keep 0 = keep 1 := by
    by_contra ne
    apply h
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]
  have const : keep = fun _ => keep 0 := by
    funext i
    fin_cases i
    · rfl
    · exact eq.symm
  rw [clearNow,const,pushDist_const,shannonEntropy_pointMass,sub_zero] at cheap
  exact lt_irrefl _ cheap

theorem retention_required (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4)
    {N : ℝ → ℕ} (grow : Tendsto N (𝓝[≠] 0) atTop)
    (keep : ℝ → Fin n → Fin 2 → Y)
    (paid : ∀ᶠ b in 𝓝[≠] (0 : ℝ), (N b : ℝ) *
      immediate B initial seed bath steps depth k (keep b) b ≤ budget) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), ∀ i, Function.Injective (keep b i) := by
  rw [eventually_all]
  intro i
  filter_upwards [paid,(bit_growth B initial seed bath long deep k i grow).eventually
    (eventually_gt_atTop budget)] with b bound large
  apply retain_bit bath (pointerLaw B initial seed steps depth k b i)
  by_contra! h
  have nonneg (j : Fin n) (_ : j ∈ Finset.univ) :
      0 ≤ clearNow bath (pointerLaw B initial seed steps depth k b j) (keep b j) :=
    mul_nonneg bath.kT_pos.le (sub_nonneg.mpr (shannonEntropy_push_le _ _))
  exact (not_le_of_gt large) ((mul_le_mul_of_nonneg_left
    (h.trans (Finset.single_le_sum nonneg (Finset.mem_univ i))) (Nat.cast_nonneg (N b))).trans bound)

theorem retention_cost (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (k : Vec 4)
    {N : ℝ → ℕ} (grow : Tendsto N (𝓝[≠] 0) atTop)
    (keep : ℝ → Fin n → Fin 2 → Y)
    (paid : ∀ᶠ b in 𝓝[≠] (0 : ℝ), (N b : ℝ) *
      immediate B initial seed bath steps depth k (keep b) b ≤ budget) :
    Tendsto (fun b => (N b : ℝ) * deferred B initial seed bath steps depth k (keep b) b)
      (𝓝[≠] 0) atTop := by
  apply (reset_growth B initial seed bath long deep many k grow).congr'
  filter_upwards [retention_required B initial seed bath long deep k grow keep paid] with b inj
  rw [← pointer_price,deferred]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [clearLater,(shannonEntropy_push_eq_iff_injOn _ _).mpr (inj i).injOn]

theorem retained_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u)
    (fund : 0 < budget) (t : ℝ) (keep : ℝ → Fin n → Fin 2 → Y) (Q : ℝ) :
    let N := batchCount budget (gateEnergy B initial seed steps depth (P t))
    Tendsto (countRatio B initial seed steps depth budget P t) (𝓝[≠] 0)
      (𝓝 (deriv (affineClock f) t)) ∧
    ((∀ᶠ b in 𝓝[≠] (0 : ℝ), (N b : ℝ) *
      immediate B initial seed bath steps depth (P t) (keep b) b ≤ Q) →
      (∀ᶠ b in 𝓝[≠] (0 : ℝ), ∀ i, Function.Injective (keep b i)) ∧
      Tendsto (fun b => (N b : ℝ) * deferred B initial seed bath steps depth (P t) (keep b) b)
        (𝓝[≠] 0) atTop) := by
  obtain ⟨_,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have grow := batch_growth fund (mul_pos (Conformal.Collective.temperature_pos _) pos) energy
  refine ⟨ratio_clock B initial seed f y long deep hp scan unit run ha path init eq fund t,?_⟩
  intro paid
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp
    ((axis_scan B initial seed long deep).mp scan)
  have rank := (shape_capacity B hp shape).1
  exact ⟨retention_required B initial seed bath long deep _ grow keep paid,
    retention_cost B initial seed bath long deep (by omega) _ grow keep paid⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Joint encoding may mix all modes and all repetitions. -/
def jointNow (law : ProbDist X) (encode : X → Y) :=
  bath.kT * (shannonEntropy law - shannonEntropy (pushDist encode law))

def jointLater (law : ProbDist X) (encode : X → Y) :=
  bath.kT * shannonEntropy (pushDist encode law)

theorem joint_ledger (law : ProbDist X) (encode : X → Y) (blank : X) (A D : ℝ) :
    (RecordRecovery.ClearGiven bath law id encode blank A ∧
      RecordRecovery.ClearGiven bath law encode (fun _ => ()) (encode blank) D) ↔
    jointNow bath law encode ≤ A ∧ jointLater bath law encode ≤ D := by
  have inj : Function.Injective (fun i => (id i,encode i)) := fun _ _ e => congrArg Prod.fst e
  have emb : Function.Injective (fun i : Y => (i,())) := fun _ _ e => congrArg Prod.fst e
  have eq := (shannonEntropy_push_eq_iff_injOn _ (pushDist encode law)).mpr emb.injOn
  rw [pushDist_pushDist,Function.comp_def] at eq
  rw [RecordRecovery.clear_given_iff,RecordRecovery.clear_given_iff,
    (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,eq,pushDist_const,
    shannonEntropy_pointMass,sub_zero]
  rfl

omit [DecidableEq X] in
theorem joint_capacity (law : ProbDist X) (encode : X → Y) :
    bath.kT * shannonEntropy law =
      jointNow bath law encode + jointLater bath law encode ∧
    jointLater bath law encode ≤ bath.kT * Real.log (Fintype.card Y) := by
  refine ⟨?_,mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card _) bath.kT_pos.le⟩
  unfold jointNow jointLater
  ring

def independentCopies (m : ℕ) (law : ProbDist X) : ProbDist (Fin m → X) :=
  ProbDist.pi (fun _ => law)

def sharedCopies (m : ℕ) (law : ProbDist X) : ProbDist (Fin m → X) :=
  pushDist (fun x _ => x) law

theorem copy_marginals {m : ℕ} (law : ProbDist X) (i : Fin m) :
    pushDist (fun w => w i) (independentCopies m law) = law ∧
    pushDist (fun w => w i) (sharedCopies m law) = law := by
  constructor
  · ext x
    let g (j : Fin m) (z : X) := if j = i ∧ z ≠ x then (0 : ℝ) else law.prob z
    have e (w : Fin m → X) : (if w i = x then ∏ j, law.prob (w j) else 0) =
        ∏ j, g j (w j) := by
      split_ifs with h
      · apply Finset.prod_congr rfl
        intro j _
        by_cases eq : j = i
        · simp [eq,g,h]
        simp [g,eq]
      · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h])).symm
    simp only [pushDist,independentCopies,ProbDist.pi,Finset.sum_filter,e]
    rw [← Fintype.prod_sum g,Finset.prod_eq_single i]
    · simp [g,ite_not]
    · intro j _ ne
      simp [g,ne,law.sum_eq_one]
    · simp
  · rw [sharedCopies,pushDist_pushDist,Function.comp_def,pushDist_id']

theorem copy_prices {m : ℕ} (law : ProbDist X) (i : Fin m) :
    shannonEntropy (independentCopies m law) = m * shannonEntropy law ∧
    shannonEntropy (sharedCopies m law) = shannonEntropy law := by
  constructor
  · simp [independentCopies,shannonEntropy_pi]
  · have inj : Function.Injective (fun x : X => fun _ : Fin m => x) :=
      fun _ _ e => congrFun e i
    exact (shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn

theorem joint_threshold (law : ProbDist X) (encode : X → Y) (blank : X) (Q : ℝ) :
    (∃ A D : ℝ, RecordRecovery.ClearGiven bath law id encode blank A ∧
      RecordRecovery.ClearGiven bath law encode (fun _ => ()) (encode blank) D ∧ A + D ≤ Q) ↔
      bath.kT * shannonEntropy law ≤ Q := by
  have split := (joint_capacity bath law encode).1
  constructor
  · rintro ⟨A,D,h,g,paid⟩
    obtain ⟨l,r⟩ := (joint_ledger bath law encode blank A D).mp ⟨h,g⟩
    exact split.le.trans ((add_le_add l r).trans paid)
  · intro paid
    obtain ⟨l,r⟩ := (joint_ledger bath law encode blank _ _).mpr ⟨le_rfl,le_rfl⟩
    exact ⟨_,_,l,r,split.ge.trans paid⟩

def pointerArray (steps depth : ℝ → ℕ) (k : Vec 4) (b : ℝ) : ProbDist (Fin n → Fin 2) :=
  ProbDist.pi (pointerLaw B initial seed steps depth k b)

theorem array_entropy (k : Vec 4) (b : ℝ) :
    bath.kT * shannonEntropy (pointerArray B initial seed steps depth k b) =
      addressPrice B initial seed steps depth bath k b := by
  rw [pointerArray,shannonEntropy_pi,Finset.mul_sum,pointer_price]

theorem independent_price (k : Vec 4) (b : ℝ) (m : ℕ) :
    bath.kT * shannonEntropy (independentCopies m (pointerArray B initial seed steps depth k b)) =
      m * addressPrice B initial seed steps depth bath k b := by
  rw [independentCopies,shannonEntropy_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_left_comm,array_entropy]

theorem shared_price (k : Vec 4) (b : ℝ) {m : ℕ} (i : Fin m) :
    bath.kT * shannonEntropy (sharedCopies m (pointerArray B initial seed steps depth k b)) =
      addressPrice B initial seed steps depth bath k b := by
  rw [(copy_prices _ i).2,array_entropy]

variable {N : ℝ → ℕ} {Code : ℝ → Type} [∀ b, Fintype (Code b)] [∀ b, DecidableEq (Code b)]

theorem joint_growth (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : 0 < n) (k : Vec 4)
    (grow : Tendsto N (𝓝[≠] 0) atTop)
    (encode : ∀ b, (Fin (N b) → Fin n → Fin 2) → Code b)
    (paid : ∀ᶠ b in 𝓝[≠] (0 : ℝ), RecordRecovery.ClearGiven bath
      (independentCopies (N b) (pointerArray B initial seed steps depth k b)) id (encode b) 0 budget) :
    Tendsto (fun b => jointLater bath
      (independentCopies (N b) (pointerArray B initial seed steps depth k b)) (encode b))
        (𝓝[≠] 0) atTop ∧
    Tendsto (fun b => Real.log (Fintype.card (Code b))) (𝓝[≠] 0) atTop := by
  let J := fun b => independentCopies (N b) (pointerArray B initial seed steps depth k b)
  have bound : ∀ᶠ b in 𝓝[≠] (0 : ℝ), (N b : ℝ) * addressPrice B initial seed steps depth bath k b
      ≤ budget + jointLater bath (J b) (encode b) := by
    filter_upwards [paid] with b h
    have inj : Function.Injective (fun w => (id w,encode b w)) := fun _ _ e => congrArg Prod.fst e
    rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn] at h
    rw [← independent_price]
    change bath.kT * shannonEntropy (J b) ≤ _
    change bath.kT * (shannonEntropy (J b) - shannonEntropy (pushDist (encode b) (J b))) ≤ _ at h
    unfold jointLater
    linarith
  have div := reset_growth B initial seed bath long deep many k grow
  constructor
  · apply tendsto_atTop.2
    intro r
    filter_upwards [bound,div.eventually (eventually_ge_atTop (budget+r))] with b h l
    exact le_of_add_le_add_left (l.trans h)
  · apply tendsto_atTop.2
    intro r
    filter_upwards [bound,div.eventually (eventually_ge_atTop (budget+bath.kT*r))] with b h l
    exact (mul_le_mul_iff_right₀ bath.kT_pos).mp
      ((le_of_add_le_add_left (l.trans h)).trans (joint_capacity bath (J b) (encode b)).2)

theorem shared_limit (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4)
    (grow : Tendsto N (𝓝[≠] 0) atTop) :
    Tendsto (fun b => bath.kT * shannonEntropy
      (sharedCopies (N b) (pointerArray B initial seed steps depth k b)))
      (𝓝[≠] 0) (𝓝 (addressBase B bath)) := by
  apply (address_limit B initial seed bath long deep k).congr'
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with b hb
  exact (shared_price B initial seed bath k b (⟨0,hb⟩ : Fin (N b))).symm

theorem joint_scale (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4) {r : ℝ}
    (rate : Tendsto (batchRate N) (𝓝[≠] 0) (𝓝 r))
    (encode : ∀ b, (Fin (N b) → Fin n → Fin 2) → Code b)
    (paid : ∀ᶠ b in 𝓝[≠] (0 : ℝ), RecordRecovery.ClearGiven bath
      (independentCopies (N b) (pointerArray B initial seed steps depth k b)) id (encode b) 0 budget) :
    Tendsto (fun b => b^2 * jointLater bath
      (independentCopies (N b) (pointerArray B initial seed steps depth k b)) (encode b))
        (𝓝[≠] 0) (𝓝 (r * addressBase B bath)) := by
  let J := fun b => independentCopies (N b) (pointerArray B initial seed steps depth k b)
  have ht : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have vanish : Tendsto (fun b => b^2 * jointNow bath (J b) (encode b)) (𝓝[≠] 0) (𝓝 0) := by
    have cap : Tendsto (fun b => b^2 * budget) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (ht.pow 2).mul_const budget
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap ?_ ?_
    · exact Eventually.of_forall fun b => mul_nonneg (sq_nonneg _)
        (mul_nonneg bath.kT_pos.le (sub_nonneg.mpr (shannonEntropy_push_le _ _)))
    · filter_upwards [paid] with b h
      have inj : Function.Injective (fun w => (id w,encode b w)) := fun _ _ e => congrArg Prod.fst e
      rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn] at h
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have lim := (rate.mul (address_limit B initial seed bath long deep k)).sub vanish
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with b
  have e := (joint_capacity bath (J b) (encode b)).1
  unfold J at e
  rw [independent_price] at e
  unfold batchRate J
  linear_combination b^2 * e

theorem joint_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u) (t : ℝ)
    (encode : ∀ b, (Fin (gateCount B initial seed steps depth p P t b) → Fin n → Fin 2) → Code b)
    (paid : ∀ᶠ b in 𝓝[≠] (0 : ℝ), RecordRecovery.ClearGiven bath
      (independentCopies (gateCount B initial seed steps depth p P t b)
        (pointerArray B initial seed steps depth (P t) b)) id (encode b) 0 budget) :
    let N := gateCount B initial seed steps depth p P t
    let J := fun b => pointerArray B initial seed steps depth (P t) b
    Tendsto (fun b => b^2 * jointLater bath (independentCopies (N b) (J b)) (encode b))
      (𝓝[≠] 0) (𝓝 (deriv (affineClock f) t * addressBase B bath)) ∧
    Tendsto (fun b => Real.log (Fintype.card (Code b))) (𝓝[≠] 0) atTop ∧
    Tendsto (fun b => bath.kT * shannonEntropy (sharedCopies (N b) (J b)))
      (𝓝[≠] 0) (𝓝 (addressBase B bath)) := by
  obtain ⟨fund,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have price := mul_pos (Conformal.Collective.temperature_pos (modes B)) pos
  have grow := batch_growth fund price energy
  have rate := (batch_clock B initial seed f y long deep hp scan unit run ha path init eq t _).mp
    (batch_spend fund price energy)
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp
    ((axis_scan B initial seed long deep).mp scan)
  have rank := (shape_capacity B hp shape).1
  exact ⟨joint_scale B initial seed bath long deep _ rate encode paid,
    (joint_growth B initial seed bath long deep (by omega) _ grow encode paid).2,
    shared_limit B initial seed bath long deep _ grow⟩

/-- Keep the head, exchange each tail entry with its auxiliary slot, and
relabel blank and head on both sides. -/
def shareStep {m : ℕ} (blank : X)
    (s : (Fin (m+1) → X) × (Fin m → X)) : (Fin (m+1) → X) × (Fin m → X) :=
  let swap := Equiv.swap blank (s.1 0)
  (Fin.cons (s.1 0) (fun j => swap (s.2 j)),fun j => swap (s.1 j.succ))

omit [Fintype X] in
theorem share_involution (m : ℕ) (blank : X) :
    Function.Involutive (shareStep (m := m) blank) := by
  intro s
  apply Prod.ext
  · funext i
    cases i using Fin.cases with
    | zero => simp [shareStep]
    | succ j => simp [shareStep]
  · funext i
    simp [shareStep]

def shareOutput (m : ℕ) (blank : X) (w : Fin (m+1) → X) :=
  shareStep blank (w,fun _ => blank)

omit [Fintype X] in
theorem share_recovers (m : ℕ) (blank : X) :
    Function.Injective (shareOutput m blank) := by
  intro w v eq
  exact congrArg Prod.fst ((share_involution m blank).injective eq)

omit [Fintype X] in
theorem share_visible (m : ℕ) (blank : X) (w : Fin (m+1) → X) :
    (shareOutput m blank w).1 = fun _ => w 0 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [shareOutput,shareStep]
  | succ j => simp [shareOutput,shareStep]

theorem share_law (m : ℕ) (blank : X) (law : ProbDist X) :
    fstDist (pushDist (shareOutput m blank) (independentCopies (m+1) law)) =
      sharedCopies (m+1) law := by
  unfold fstDist sharedCopies
  have h := congrArg (pushDist (fun x : X => fun _ : Fin (m+1) => x))
    (copy_marginals law (0 : Fin (m+1))).1
  simp only [pushDist_pushDist,Function.comp_def,share_visible] at h ⊢
  exact h

theorem share_energy (m : ℕ) (blank : X) (law : ProbDist X) (cost : Fin (m+1) → X → ℝ) :
    let E := fun w : Fin (m+1) → X => ∑ i, cost i (w i)
    let input := independentCopies (m+1) law
    let output := fstDist (pushDist (shareOutput m blank) input)
    (∑ w, output.prob w * E w) = ∑ w, input.prob w * E w := by
  dsimp only
  rw [share_law]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun w i =>
    (independentCopies (m+1) law).prob w * cost i (w i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_pushDist_mul (fun w : Fin (m+1) → X => w i) _ (cost i),← sum_pushDist_mul (fun w : Fin (m+1) → X => w i) _ (cost i),
    (copy_marginals law i).1,(copy_marginals law i).2]

/-- A reversible encoder may choose any auxiliary representation. -/
theorem hidden_entropy (m : ℕ) (law : ProbDist X)
    (F : (Fin (m+1) → X) → (Fin (m+1) → X) × Y)
    (inj : Function.Injective F)
    (visible : fstDist (pushDist F (independentCopies (m+1) law)) = sharedCopies (m+1) law) :
    let J := pushDist F (independentCopies (m+1) law)
    RegistrationCore.condEntropy J = m * shannonEntropy law ∧
    m * shannonEntropy law ≤ Real.log (Fintype.card Y) := by
  let J := pushDist F (independentCopies (m+1) law)
  have e := RegistrationCore.shannonEntropy_eq_add_condEntropy J
  have full : shannonEntropy J = ((m+1 : ℕ) : ℝ) * shannonEntropy law := by
    unfold J
    rw [(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn]
    exact (copy_prices law (0 : Fin (m+1))).1
  have small : shannonEntropy (fstDist J) = shannonEntropy law := by
    rw [show fstDist J = _ from visible]
    exact (copy_prices law (0 : Fin (m+1))).2
  rw [full,small,Nat.cast_add,Nat.cast_one] at e
  have eq : RegistrationCore.condEntropy J = m * shannonEntropy law := by linarith
  exact ⟨eq,eq.ge.trans ((RegistrationCore.condEntropy_le J).trans
    (shannonEntropy_le_log_card _))⟩

theorem auxiliary_reset (m : ℕ) (law : ProbDist X)
    (F : (Fin (m+1) → X) → (Fin (m+1) → X) × Y)
    (inj : Function.Injective F)
    (visible : fstDist (pushDist F (independentCopies (m+1) law)) = sharedCopies (m+1) law)
    (blank : Y) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (pushDist F (independentCopies (m+1) law))
      Prod.snd Prod.fst blank Q ↔ bath.kT * (m * shannonEntropy law) ≤ Q := by
  let J := pushDist F (independentCopies (m+1) law)
  have pair : Function.Injective (fun w : (Fin (m+1) → X) × Y => (w.2,w.1)) :=
    fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr pair.injOn]
  change bath.kT * (shannonEntropy J - shannonEntropy (fstDist J)) ≤ Q ↔ _
  rw [RegistrationCore.shannonEntropy_eq_add_condEntropy J,add_sub_cancel_left,
    (hidden_entropy m law F inj visible).1]

theorem sharing_price (m : ℕ) (k : Vec 4) (b Q : ℝ) :
    let law := pointerArray B initial seed steps depth k b
    RecordRecovery.ClearGiven bath (pushDist (shareOutput m 0) (independentCopies (m+1) law))
      Prod.snd Prod.fst 0 Q ↔
      (m : ℝ) * addressPrice B initial seed steps depth bath k b ≤ Q := by
  dsimp only
  rw [auxiliary_reset _ _ _ _ (share_recovers m 0) (share_law m 0 _),
    mul_left_comm,array_entropy]

def sharingCost (steps depth : ℝ → ℕ) (k : Vec 4) (N : ℝ → ℕ) (b : ℝ) :=
  ((N b - 1 : ℕ) : ℝ) * addressPrice B initial seed steps depth bath k b

theorem sharing_scale (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (k : Vec 4) {r : ℝ}
    (grow : Tendsto N (𝓝[≠] 0) atTop) (rate : Tendsto (batchRate N) (𝓝[≠] 0) (𝓝 r)) :
    Tendsto (fun b => b^2 * sharingCost B initial seed bath steps depth k N b)
      (𝓝[≠] 0) (𝓝 (r * addressBase B bath)) := by
  have ht : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e := (rate.sub (ht.pow 2)).mul (address_limit B initial seed bath long deep k)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at e
  apply e.congr'
  filter_upwards [grow.eventually (eventually_ge_atTop 1)] with b hb
  unfold sharingCost batchRate
  rw [Nat.cast_sub hb,Nat.cast_one]
  ring

theorem sharing_clock (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u) (t : ℝ) :
    let N := gateCount B initial seed steps depth p P t
    let cost := sharingCost B initial seed bath steps depth (P t) N
    (∀ᶠ b in 𝓝[≠] (0 : ℝ), N b - 1 + 1 = N b ∧ ∀ Q : ℝ,
      RecordRecovery.ClearGiven bath
        (pushDist (shareOutput (N b - 1) 0) (independentCopies (N b - 1 + 1)
          (pointerArray B initial seed steps depth (P t) b))) Prod.snd Prod.fst 0 Q ↔ cost b ≤ Q) ∧
    Tendsto cost (𝓝[≠] 0) atTop ∧
    Tendsto (fun b => b^2 * cost b) (𝓝[≠] 0) (𝓝 (deriv (affineClock f) t * addressBase B bath)) := by
  obtain ⟨fund,pos,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have price := mul_pos (Conformal.Collective.temperature_pos (modes B)) pos
  have grow := batch_growth fund price energy
  have rate := (batch_clock B initial seed f y long deep hp scan unit run ha path init eq t _).mp
    (batch_spend fund price energy)
  refine ⟨?_,?_,sharing_scale B initial seed bath long deep _ grow rate⟩
  · filter_upwards [grow.eventually (eventually_ge_atTop 1)] with b hb
    exact ⟨Nat.sub_add_cancel hb,fun Q => sharing_price B initial seed bath _ _ b Q⟩
  obtain ⟨rfl,shape⟩ := (scan_shape B initial seed long deep).mp
    ((axis_scan B initial seed long deep).mp scan)
  have rank := (shape_capacity B hp shape).1
  apply reset_growth B initial seed bath long deep (by omega) (P t)
    (N := fun b => gateCount B initial seed steps depth (power B) P t b - 1)
  apply tendsto_atTop.2
  intro j
  filter_upwards [grow.eventually (eventually_ge_atTop (j+1))] with b hb
  exact Nat.le_sub_one_of_lt hb

/-- With an initially correlated auxiliary, the missing visible entropy
must increase conditional entropy. A restored marginal can spend correlations. -/
theorem sharing_balance (m : ℕ) (law : ProbDist X)
    (J : ProbDist ((Fin (m+1) → X) × Y))
    (U : ((Fin (m+1) → X) × Y) ≃ ((Fin (m+1) → X) × Y))
    (before : fstDist J = independentCopies (m+1) law)
    (after : fstDist (pushDist U J) = sharedCopies (m+1) law) :
    RegistrationCore.condEntropy (pushDist U J) =
      RegistrationCore.condEntropy J + m * shannonEntropy law ∧
    (sndDist (pushDist U J) = sndDist J →
      RegistrationCore.mutualInfo J =
        RegistrationCore.mutualInfo (pushDist U J) + m * shannonEntropy law) := by
  have e := (shannonEntropy_push_eq_iff_injOn U J).mpr U.injective.injOn
  rw [RegistrationCore.shannonEntropy_eq_add_condEntropy (pushDist U J),
    RegistrationCore.shannonEntropy_eq_add_condEntropy J,before,after,
    (copy_prices law (0 : Fin (m+1))).1,(copy_prices law (0 : Fin (m+1))).2,
    Nat.cast_add,Nat.cast_one] at e
  constructor
  · linarith
  · intro same
    rw [RegistrationCore.mutualInfo,RegistrationCore.mutualInfo,same]
    linarith

theorem fresh_obstruction (m : ℕ) (many : 0 < m) (law : ProbDist X)
    (random : 0 < shannonEntropy law) (aux : ProbDist Y)
    (U : ((Fin (m+1) → X) × Y) ≃ ((Fin (m+1) → X) × Y)) :
    let J := (independentCopies (m+1) law).prod aux
    fstDist (pushDist U J) = sharedCopies (m+1) law →
    sndDist (pushDist U J) ≠ aux := by
  intro J after same
  have fresh : RegistrationCore.mutualInfo J = 0 := by
    rw [RegistrationCore.mutualInfo,RegistrationCore.condEntropy_prod,sndDist_prod,sub_self]
  have e := (sharing_balance m law J U (fstDist_prod _ _) after).2
    (same.trans (sndDist_prod _ _).symm)
  have gain := mul_pos (Nat.cast_pos.mpr many) random
  linarith [RegistrationCore.mutualInfo_nonneg (pushDist U J)]

/-- Battery levels are distinct energy differences relative to a ready
level. A common shift of all levels has no effect on the dynamics. -/
def chargeSet (F : X → X) (E : X → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image (fun s => E s - E (F s)))

def readyCharge (F : X → X) (E : X → ℝ) : ↥(chargeSet F E) :=
  ⟨0,Finset.mem_insert_self _ _⟩

def afterCharge (F : X → X) (E : X → ℝ) (s : X) : ↥(chargeSet F E) :=
  ⟨E s - E (F s),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s))⟩

def batteryStep (F : X → X) (E : X → ℝ) (s : X × ↥(chargeSet F E)) :=
  if s.2 = readyCharge F E then (F s.1,afterCharge F E s.1)
  else if s.2 = afterCharge F E (F s.1) then (F s.1,readyCharge F E)
  else s

def combinedEnergy (F : X → X) (E : X → ℝ) (s : X × ↥(chargeSet F E)) :=
  E s.1 + s.2.val

omit [DecidableEq X] in
theorem battery_ready (F : X → X) (E : X → ℝ) (s : X) :
    batteryStep F E (s,readyCharge F E) = (F s,afterCharge F E s) := by
  simp [batteryStep]

omit [DecidableEq X] in
theorem battery_involution {F : X → X} (rev : Function.Involutive F) (E : X → ℝ) :
    Function.Involutive (batteryStep F E) := by
  rintro ⟨s,c⟩
  by_cases r : c = readyCharge F E
  · subst c
    rw [battery_ready]
    by_cases h : afterCharge F E s = readyCharge F E
    · have h' : afterCharge F E (F s) = readyCharge F E := by
        apply Subtype.ext
        change E (F s) - E (F (F s)) = 0
        rw [rev]
        exact sub_eq_zero.mpr (sub_eq_zero.mp (show E s - E (F s) = 0 from
          congrArg Subtype.val h)).symm
      rw [h,battery_ready,h',rev]
    simp [batteryStep,h,rev s]
  · by_cases h : c = afterCharge F E (F s)
    · have step : batteryStep F E (s,c) = (F s,readyCharge F E) := by
        simp only [batteryStep,ite_eq_right r,ite_eq_left h]
      rw [step,battery_ready,rev,h]
    have step : batteryStep F E (s,c) = (s,c) := by simp [batteryStep,r,h]
    rw [step,step]

omit [DecidableEq X] in
theorem battery_energy {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (s : X × ↥(chargeSet F E)) :
    combinedEnergy F E (batteryStep F E s) = combinedEnergy F E s := by
  unfold batteryStep
  split
  · rename_i h
    simp [combinedEnergy,h,afterCharge,readyCharge]
  split
  · rename_i h
    simp [combinedEnergy,h,afterCharge,readyCharge,rev s.1]
  rfl

def basisMove (F : X → X) : Matrix X X ℂ :=
  Matrix.of fun i j => if i = F j then 1 else 0

theorem basis_unitary {F : X → X} (inj : Function.Injective F) :
    (basisMove F)ᴴ * basisMove F = 1 := by
  ext i j
  simp [Matrix.mul_apply,basisMove,Matrix.one_apply,inj.eq_iff,eq_comm]

theorem basis_conserves {F : X → X} (E : X → ℝ) (same : ∀ s, E (F s) = E s)
    :
    Matrix.diagonal (fun s => (E s : ℂ)) * basisMove F =
      basisMove F * Matrix.diagonal (fun s => (E s : ℂ)) := by
  ext i j
  by_cases h : i = F j
  · simp [Matrix.diagonal_mul,Matrix.mul_diagonal,basisMove,h,same]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,basisMove,h]

theorem basis_entry {F : X → X} (rev : Function.Involutive F) (R : Matrix X X ℂ) (i j : X) :
    unitaryConj (basisMove F) R i j = R (F i) (F j) := by
  have move (x y : X) : x = F y ↔ F x = y := by
    constructor
    · rintro rfl; exact rev _
    · rintro rfl; exact (rev _).symm
  simp [unitaryConj,Matrix.mul_apply,basisMove,move]

def readyInput (F : X → X) (E : X → ℝ) (R : Matrix X X ℂ) :
    Matrix (X × ↥(chargeSet F E)) (X × ↥(chargeSet F E)) ℂ :=
  Matrix.of fun s t => if s.2 = readyCharge F E ∧ t.2 = readyCharge F E then R s.1 t.1 else 0

def batteryRead (F : X → X) (E : X → ℝ) (R : Matrix X X ℂ) :=
  MeasurementAsErasure.partialTraceRight
    (unitaryConj (basisMove (batteryStep F E)) (readyInput F E R))

theorem battery_pinching {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (R : Matrix X X ℂ) :
    batteryRead F E R = pinch (afterCharge F E ∘ F) (unitaryConj (basisMove F) R) := by
  have r := battery_involution rev E
  have aux (i : X) (c : ↥(chargeSet F E)) :
      (batteryStep F E (i,c)).2 = readyCharge F E ↔ c = afterCharge F E (F i) := by
    constructor
    · intro h
      let x := (batteryStep F E (i,c)).1
      have e : (i,c) = (F x,afterCharge F E x) := by
        have step : batteryStep F E (i,c) = (x,readyCharge F E) := Prod.ext rfl h
        exact (r _).symm.trans ((congrArg (batteryStep F E) step).trans (battery_ready F E x))
      have l : i = F x := congrArg Prod.fst e
      rw [l,rev]
      exact congrArg Prod.snd e
    · rintro rfl
      have e := r (F i,readyCharge F E)
      rw [battery_ready,rev] at e
      exact congrArg Prod.snd e
  have hit (i : X) : batteryStep F E (i,afterCharge F E (F i)) = (F i,readyCharge F E) := by
    have e := r (F i,readyCharge F E)
    rwa [battery_ready,rev] at e
  ext i j
  rw [batteryRead,partialTraceRight_apply,pinch_apply,basis_entry rev]
  simp only [basis_entry r,readyInput,Matrix.of_apply,aux,Function.comp_apply]
  rw [Finset.sum_eq_single (afterCharge F E (F i))]
  · by_cases eq : afterCharge F E (F i) = afterCharge F E (F j)
    · rw [ite_eq_left ⟨rfl,eq⟩,ite_eq_left eq,hit i,eq,hit j]
    simp [eq]
  · intro c _ ne
    simp [ne]
  · simp

theorem battery_entropy {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (ρ : DensityMatrix X) :
    ∃ σ : DensityMatrix X, σ.mat = batteryRead F E ρ.mat ∧
      vonNeumannEntropy ρ ≤ vonNeumannEntropy σ ∧
      (vonNeumannEntropy ρ < vonNeumannEntropy σ ↔
        ∃ i j, E i - E (F i) ≠ E j - E (F j) ∧ ρ.mat i j ≠ 0) := by
  let τ := unitaryConjDensity (basis_unitary rev.injective) ρ
  let L := afterCharge F E ∘ F
  have eq : vonNeumannEntropy τ = vonNeumannEntropy ρ := vonNeumann_unitaryConj _ _
  refine ⟨pinchDensity L τ,(battery_pinching rev E ρ.mat).symm,?_,?_⟩
  · rw [← eq]
    exact vonNeumann_pinch_ge _ _
  rw [← eq,vonNeumann_pinch_gt_iff]
  have entry (i j : X) : τ.mat i j = ρ.mat (F i) (F j) := basis_entry rev _ _ _
  have diff (i j : X) : afterCharge F E i ≠ afterCharge F E j ↔
      E i - E (F i) ≠ E j - E (F j) := not_congr Subtype.ext_iff
  constructor
  · rintro ⟨i,j,h,ne⟩
    exact ⟨F i,F j,(diff _ _).mp h,by rwa [← entry]⟩
  · rintro ⟨i,j,h,ne⟩
    exact ⟨F i,F j,by simpa only [L,Function.comp_apply,rev i,rev j,diff] using h,
      by rwa [entry,rev,rev]⟩

theorem battery_average {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (w : X → ℂ) {d : ℕ} (hd : d ≠ 0)
    (unit : ∀ i, ‖w i‖ = 1) (period : ∀ i, w i ^ d = 1)
    (classes : ∀ i j, w i = w j ↔ E (F i) - E i = E (F j) - E j)
    (R : Matrix X X ℂ) :
    batteryRead F E R = PhaseOrbit.average w d (unitaryConj (basisMove F) R) := by
  rw [battery_pinching rev]
  symm
  apply PhaseOrbit.average_eq w hd unit period
  intro i j
  rw [classes,Subtype.ext_iff]
  simp only [Function.comp_apply,afterCharge,rev i,rev j]

def shareEnergy {m : ℕ} (e : X → ℝ) (s : (Fin (m+1) → X) × (Fin m → X)) :=
  ∑ i, e (s.1 i)

theorem share_unitary (m : ℕ) (blank : X)
    (E : ((Fin (m+1) → X) × (Fin m → X)) → ℝ) :
    let F := shareStep (m := m) blank
    let U := basisMove (batteryStep F E)
    let H := Matrix.diagonal (fun s => (combinedEnergy F E s : ℂ))
    Uᴴ * U = 1 ∧ H * U = U * H ∧
    ∀ w, batteryStep F E ((w,fun _ => blank),readyCharge F E) =
      (shareOutput m blank w,afterCharge F E (w,fun _ => blank)) := by
  exact ⟨basis_unitary (battery_involution (share_involution m blank) E).injective,
    basis_conserves _ (battery_energy (share_involution m blank) E),fun _ => battery_ready _ _ _⟩

omit [Fintype X] in
theorem sharing_transfer (m : ℕ) (blank : X) (e : X → ℝ) (w : Fin (m+1) → X) :
    shareEnergy e (w,fun _ => blank) - shareEnergy e (shareOutput m blank w) =
      ∑ i : Fin m, (e (w i.succ) - e (w 0)) := by
  unfold shareEnergy
  rw [share_visible,Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun _ : Fin (m+1) => e (w 0)),
    Finset.sum_sub_distrib]
  ring

omit [Fintype X] in
theorem transfer_extreme (m : ℕ) (blank : X) (e : X → ℝ) (x y : X) :
    ∃ w : Fin (m+1) → X, shareEnergy e (w,fun _ => blank) -
      shareEnergy e (shareOutput m blank w) = m * (e y - e x) := by
  refine ⟨Fin.cons x (fun _ => y),?_⟩
  rw [sharing_transfer]
  simp [mul_sub]

/- Capacity lower bound for any reservoir implementing every basis input
with energy-degenerate auxiliary slots and a common starting charge. -/
omit [Fintype X] in
theorem reservoir_span (m : ℕ) (blank : X) (e : X → ℝ) (lo hi : X)
    {start low high : ℝ} (out : (Fin (m+1) → X) → ℝ)
    (bounds : ∀ w, low ≤ out w ∧ out w ≤ high)
    (conserve : ∀ w, shareEnergy e (w,fun _ => blank) + start =
      shareEnergy e (shareOutput m blank w) + out w) :
    2 * m * (e hi - e lo) ≤ high - low := by
  obtain ⟨u,h⟩ := transfer_extreme m blank e lo hi
  obtain ⟨v,l⟩ := transfer_extreme m blank e hi lo
  linarith [(bounds u).2,(bounds v).1,conserve u,conserve v]

theorem charge_span (m : ℕ) (blank : X) (e : X → ℝ) (lo hi : X)
    (bound : ∀ x, e lo ≤ e x ∧ e x ≤ e hi)
    (q : ↥(chargeSet (shareStep (m := m) blank) (shareEnergy e))) :
    |q.val| ≤ m * (e hi - e lo) := by
  have pos := sub_nonneg.mpr (bound hi).1
  obtain ⟨q,hq⟩ := q
  change |q| ≤ _
  rcases Finset.mem_insert.mp hq with rfl | h
  · rw [abs_zero]; positivity
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
  unfold shareEnergy
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i =>
    e ((shareStep blank s).1 i)),show (shareStep blank s).1 0 = s.1 0 by simp [shareStep],
    add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have each (i : Fin m) : |e (s.1 i.succ) - e ((shareStep blank s).1 i.succ)| ≤ e hi - e lo := by
    have a := bound (s.1 i.succ)
    have b := bound ((shareStep blank s).1 i.succ)
    rw [abs_le]
    constructor <;> linarith
  simpa [mul_sub] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

theorem clock_span (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (hp : 0 < p)
    (scan : axisScan B initial seed steps depth p)
    (unit : unitHidden B u) (run : CurrentRun B y a u) (ha : 0 < a)
    {k : Vec 4} {P : ℝ → Vec 4} (path : matchedPath B initial seed y steps depth p k P)
    (init : f.1 0 = 0) (eq : wave f = currentWave B y a u) (t : ℝ)
    {gap : ℝ} (pos : 0 < gap) :
    let N := gateCount B initial seed steps depth p P t
    let span := fun b => 2 * ((N b - 1 : ℕ) : ℝ) * gap
    Tendsto span (𝓝[≠] 0) atTop ∧
    Tendsto (fun b => b^2 * span b) (𝓝[≠] 0) (𝓝 (2 * deriv (affineClock f) t * gap)) := by
  obtain ⟨fund,h,_,energy⟩ := matched_limits B initial seed y long deep hp scan path t
  have price := mul_pos (Conformal.Collective.temperature_pos (modes B)) h
  have grow := batch_growth fund price energy
  have rate := (batch_clock B initial seed f y long deep hp scan unit run ha path init eq t _).mp
    (batch_spend fund price energy)
  let N := gateCount B initial seed steps depth p P t
  have large : Tendsto (fun b => N b - 1) (𝓝[≠] 0) atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [grow.eventually (eventually_ge_atTop (j+1))] with b hb
    exact Nat.le_sub_one_of_lt hb
  have scale : Tendsto (fun b => ((N b - 1 : ℕ) : ℝ)) (𝓝[≠] 0) atTop :=
    tendsto_natCast_atTop_iff.mpr large
  constructor
  · exact (scale.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const pos
  · have ht : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have e := ((rate.sub (ht.pow 2)).const_mul 2).mul_const gap
    rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at e
    apply e.congr'
    filter_upwards [grow.eventually (eventually_ge_atTop 1)] with b hb
    change 2 * (b^2 * (N b : ℝ) - b^2) * gap = b^2 * (2 * ((N b - 1 : ℕ) : ℝ) * gap)
    rw [Nat.cast_sub (show 1 ≤ N b from hb),Nat.cast_one]
    ring

/-- Output-indexed change of energy, in units with ħ = 1. -/
def transfer (F : X → X) (E : X → ℝ) (i : X) := E (F i) - E i

def energyPhase (E : X → ℝ) (t : ℝ) (i : X) :=
  Complex.exp (((t * E i : ℝ) : ℂ) * Complex.I)

theorem energy_unitary (E : X → ℝ) (t : ℝ) :
    (PhaseOrbit.turn (energyPhase E t) 1)ᴴ * PhaseOrbit.turn (energyPhase E t) 1 = 1 :=
  PhaseOrbit.reversible _ (fun _ => Complex.norm_exp_ofReal_mul_I _) _

omit [Fintype X] [DecidableEq X] in
theorem phase_difference (E : X → ℝ) (t : ℝ) (i j : X) :
    energyPhase E t i * conj (energyPhase E t j) =
      Complex.exp (((t * (E i - E j) : ℝ) : ℂ) * Complex.I) := by
  unfold energyPhase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem transfer_echo {F : X → X} (rev : Function.Involutive F) (E : X → ℝ) (t : ℝ) :
    PhaseOrbit.turn (energyPhase (transfer F E) t) 1 =
      PhaseOrbit.turn (energyPhase E (-t)) 1 *
        (basisMove F * PhaseOrbit.turn (energyPhase E t) 1 * basisMove F) := by
  ext i j
  have move (x y : X) : x = F y ↔ F x = y := by
    constructor
    · rintro rfl; exact rev _
    · rintro rfl; exact (rev _).symm
  have herm : (basisMove F)ᴴ = basisMove F := by
    ext x y
    simp only [Matrix.conjTranspose_apply,basisMove,Matrix.of_apply]
    by_cases h : y = F x
    · simp [h,rev x]
    simp [h,Ne.symm (mt (move y x).mpr h)]
  have entry := basis_entry rev (PhaseOrbit.turn (energyPhase E t) 1) i j
  rw [unitaryConj,herm] at entry
  rw [PhaseOrbit.turn,PhaseOrbit.turn,Matrix.diagonal_mul,entry,PhaseOrbit.turn]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    simp only [pow_one,energyPhase,transfer,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp [h,rev.injective.eq_iff]

def halfRead (E : X → ℝ) (t : ℝ) (R : Matrix X X ℂ) :=
  (2 : ℂ)⁻¹ • (R + unitaryConj (PhaseOrbit.turn (energyPhase E t) 1) R)

def phaseReads (E : X → ℝ) : List ℝ → Matrix X X ℂ → Matrix X X ℂ
  | [], R => R
  | t :: ts, R => halfRead E t (phaseReads E ts R)

def gapTimes (E : X → ℝ) :=
  ((Finset.univ.image (fun ij : X × X => |E ij.1 - E ij.2|)).erase 0).toList.map
    (fun g => Real.pi / g)

theorem half_entry (E : X → ℝ) (t : ℝ) (R : Matrix X X ℂ) (i j : X) :
    halfRead E t R i j =
      (2 : ℂ)⁻¹ * (R i j + Complex.exp (((t * (E i - E j) : ℝ) : ℂ) * Complex.I) * R i j) := by
  rw [halfRead,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,PhaseOrbit.tick_entry,phase_difference]

theorem half_zero (E : X → ℝ) {i j : X} (ne : E i ≠ E j) (R : Matrix X X ℂ) :
    halfRead E (Real.pi / |E i - E j|) R i j = 0 := by
  rw [half_entry]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr ne) with h | h
  · rw [abs_of_neg h,div_neg,neg_mul,div_mul_cancel₀ _ h.ne,Complex.ofReal_neg,neg_mul,
      Complex.exp_neg,Complex.exp_pi_mul_I]
    ring
  rw [abs_of_pos h,div_mul_cancel₀ _ h.ne',Complex.exp_pi_mul_I]
  ring

theorem gap_keeps (E : X → ℝ) (times : List ℝ) (R : Matrix X X ℂ)
    {i j : X} (same : E i = E j) : phaseReads E times R i j = R i j := by
  induction times with
  | nil => rfl
  | cons t ts ih =>
    rw [phaseReads,half_entry,ih,same,sub_self,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    ring

theorem gap_kills (E : X → ℝ) (times : List ℝ) (R : Matrix X X ℂ)
    {i j : X} (ne : E i ≠ E j) (hit : Real.pi / |E i - E j| ∈ times) :
    phaseReads E times R i j = 0 := by
  induction times with
  | nil => simp at hit
  | cons t ts ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact half_zero E ne _
    rw [phaseReads,half_entry,ih rest,mul_zero,add_zero,mul_zero]

theorem gap_average {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (R : Matrix X X ℂ) :
    phaseReads (transfer F E) (gapTimes (transfer F E)) (unitaryConj (basisMove F) R) =
      batteryRead F E R := by
  rw [battery_pinching rev]
  ext i j
  rw [pinch_apply]
  have iffE : (afterCharge F E ∘ F) i = (afterCharge F E ∘ F) j ↔
      transfer F E i = transfer F E j := by
    rw [Subtype.ext_iff]
    simp only [transfer,afterCharge,Function.comp_apply,rev i,rev j]
  split
  · next h => exact gap_keeps _ _ _ (iffE.mp h)
  · next h =>
      have ne := mt iffE.mpr h
      apply gap_kills _ _ _ ne
      apply List.mem_map.mpr
      refine ⟨_,Finset.mem_toList.mpr (Finset.mem_erase.mpr
        ⟨abs_ne_zero.mpr (sub_ne_zero.mpr ne),?_⟩),rfl⟩
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

theorem gap_fixed {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (R : Matrix X X ℂ) (t : ℝ) :
    unitaryConj (PhaseOrbit.turn (energyPhase (transfer F E) t) 1) (batteryRead F E R) =
      batteryRead F E R := by
  ext i j
  rw [PhaseOrbit.tick_entry,phase_difference,battery_pinching rev,pinch_apply]
  split
  · next eq =>
      have same : transfer F E i = transfer F E j := by
        simpa only [transfer,afterCharge,Function.comp_apply,rev i,rev j] using
          congrArg Subtype.val eq
      rw [same,sub_self,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  · rw [mul_zero]

theorem blind_half (E : X → ℝ) (read : Matrix X X ℂ →+ Matrix X X ℂ)
    (blind : ∀ t, PhaseOrbit.OriginBlind (energyPhase E t) read)
    (R : Matrix X X ℂ) (t : ℝ) : read (halfRead E t R) = read R := by
  have two : halfRead E t R + halfRead E t R =
      R + unitaryConj (PhaseOrbit.turn (energyPhase E t) 1) R := by
    ext i j
    simp only [halfRead,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have e := congrArg read two
  rw [map_add,map_add,blind t R] at e
  ext i j
  have h := congrArg (fun A : Matrix X X ℂ => A i j) e
  simp only [Matrix.add_apply] at h
  linear_combination h / 2

theorem transfer_readout {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (read : Matrix X X ℂ →+ Matrix X X ℂ)
    (blind : ∀ t, PhaseOrbit.OriginBlind (energyPhase (transfer F E) t) read)
    (faithful : ∀ A, (∀ t, unitaryConj (PhaseOrbit.turn (energyPhase (transfer F E) t) 1) A = A)
      → read A = A) (R : Matrix X X ℂ) :
    read (unitaryConj (basisMove F) R) = batteryRead F E R := by
  have same (ts : List ℝ) : read (phaseReads (transfer F E) ts (unitaryConj (basisMove F) R)) =
      read (unitaryConj (basisMove F) R) := by
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [phaseReads,blind_half _ read blind,ih]
  exact (same (gapTimes (transfer F E))).symm.trans (by
    rw [gap_average rev]; exact faithful _ (gap_fixed rev E R))

omit [DecidableEq X] in
theorem gap_positive (E : X → ℝ) (t : ℝ) (mem : t ∈ gapTimes E) : 0 < t := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hg)
  obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp h
  exact div_pos Real.pi_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm ne))

theorem transfer_spine {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (ρ : DensityMatrix X) :
    let D := transfer F E
    let V := unitaryConj (basisMove F) ρ.mat
    let U := basisMove (batteryStep F E)
    let H := Matrix.diagonal (fun s => (combinedEnergy F E s : ℂ))
    Uᴴ * U = 1 ∧ H * U = U * H ∧
    (∀ t ∈ gapTimes D, 0 < t ∧
      PhaseOrbit.turn (energyPhase D t) 1 =
        PhaseOrbit.turn (energyPhase E (-t)) 1 *
          (basisMove F * PhaseOrbit.turn (energyPhase E t) 1 * basisMove F)) ∧
    ∃ σ : DensityMatrix X,
      σ.mat = MeasurementAsErasure.partialTraceRight (unitaryConj U (readyInput F E ρ.mat)) ∧
      σ.mat = phaseReads D (gapTimes D) V ∧
      (∀ read : Matrix X X ℂ →+ Matrix X X ℂ,
        (∀ t, PhaseOrbit.OriginBlind (energyPhase D t) read) →
        (∀ A, (∀ t, unitaryConj (PhaseOrbit.turn (energyPhase D t) 1) A = A) → read A = A) →
        read V = σ.mat) ∧
      vonNeumannEntropy ρ ≤ vonNeumannEntropy σ ∧
      (vonNeumannEntropy ρ < vonNeumannEntropy σ ↔
        ∃ i j, E i - E (F i) ≠ E j - E (F j) ∧ ρ.mat i j ≠ 0) := by
  obtain ⟨σ,eq,le,strict⟩ := battery_entropy rev E ρ
  exact ⟨basis_unitary (battery_involution rev E).injective,
    basis_conserves _ (battery_energy rev E),
    fun t h => ⟨gap_positive _ t h,transfer_echo rev E t⟩,
    σ,eq,eq.trans (gap_average rev E ρ.mat).symm,
    fun read blind faithful => (transfer_readout rev E read blind faithful ρ.mat).trans eq.symm,
    le,strict⟩


theorem transfer_marginal {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (ρ : DensityMatrix X) :
    partialTraceLeft (unitaryConj (basisMove (batteryStep F E)) (readyInput F E ρ.mat)) =
      (classicalState (blockDist (afterCharge F E) ρ)).mat := by
  let e : X ≃ X := ⟨F,F,rev,rev⟩
  have r := battery_involution rev E
  have step (i : X) (c : ↥(chargeSet F E)) :
      (batteryStep F E (F i,c)).2 = readyCharge F E ↔ afterCharge F E i = c := by
    constructor
    · intro h
      let x := (batteryStep F E (F i,c)).1
      have s : batteryStep F E (F i,c) = (x,readyCharge F E) := Prod.ext rfl h
      have t := (r _).symm.trans ((congrArg (batteryStep F E) s).trans (battery_ready F E x))
      exact (congrArg (afterCharge F E) (rev.injective (congrArg Prod.fst t))).trans
        (congrArg Prod.snd t).symm
    · rintro rfl
      have t := r (i,readyCharge F E)
      rw [battery_ready] at t
      exact congrArg Prod.snd t
  ext c d
  rw [partialTraceLeft_apply,← Equiv.sum_comp e]
  simp only [show ∀ i, e i = F i from fun _ => rfl,basis_entry r,readyInput,Matrix.of_apply,
    step,classicalState,Matrix.diagonal_apply,blockDist_prob_ofReal,trace_blockProj_mul]
  by_cases h : c = d
  · subst d
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : afterCharge F E i = c
    · subst c
      have t := r (i,readyCharge F E)
      rw [battery_ready] at t
      simp [t]
    simp [a]
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun a => h (a.1.symm.trans a.2)

theorem transfer_system {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (ρ : DensityMatrix X) :
    batteryRead F E ρ.mat = unitaryConj (basisMove F) (pinchDensity (afterCharge F E) ρ).mat := by
  ext i j
  rw [battery_pinching rev,pinch_apply,basis_entry rev,basis_entry rev,pinchDensity_mat,pinch_apply]
  rfl

theorem transfer_budget {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (ρ : DensityMatrix X) (keep : ↥(chargeSet F E) → Y) (Q : ℝ)
    (clear : RecordRecovery.ClearGiven bath (blockDist (afterCharge F E) ρ) id keep
      (readyCharge F E) Q) :
    let p := blockDist (afterCharge F E) ρ
    let cap := Q / bath.kT + shannonEntropy (pushDist keep p)
    ∃ σ : DensityMatrix X, σ.mat = batteryRead F E ρ.mat ∧
      partialTraceLeft (unitaryConj (basisMove (batteryStep F E)) (readyInput F E ρ.mat)) =
        (classicalState p).mat ∧
      let gain := vonNeumannEntropy σ - vonNeumannEntropy ρ
      0 ≤ gain ∧ gain ≤ shannonEntropy p ∧ shannonEntropy p ≤ cap ∧
      (gain = cap ↔ gain = shannonEntropy p ∧
        Q = bath.kT * (shannonEntropy p - shannonEntropy (pushDist keep p))) := by
  intro p cap
  have inj : Function.Injective (fun i => (id i,keep i)) := fun _ _ e => congrArg Prod.fst e
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn] at clear
  have bound : shannonEntropy p ≤ cap := by
    unfold cap
    rw [← sub_le_iff_le_add,le_div_iff₀ bath.kT_pos,mul_comm]
    exact clear
  refine ⟨unitaryConjDensity (basis_unitary rev.injective) (pinchDensity (afterCharge F E) ρ),
    (transfer_system rev E ρ).symm,transfer_marginal rev E ρ,?_⟩
  dsimp only
  rw [vonNeumann_unitaryConj]
  have le := vonNeumann_pinch_sub_le (afterCharge F E) ρ
  refine ⟨sub_nonneg.mpr (vonNeumann_pinch_ge _ _),le,bound,?_⟩
  have tight : shannonEntropy p = cap ↔
      Q = bath.kT * (shannonEntropy p - shannonEntropy (pushDist keep p)) := by
    unfold cap
    rw [← sub_eq_iff_eq_add,eq_div_iff bath.kT_pos.ne',mul_comm,eq_comm]
  rw [← tight]
  exact ⟨fun h => ⟨le.antisymm (h.symm ▸ bound : shannonEntropy p ≤ _),
    bound.antisymm (h ▸ le : cap ≤ shannonEntropy p)⟩,fun h => h.1.trans h.2⟩


/-- Equal transfer records can accompany maximal gain or zero gain. -/
theorem transfer_contrast {F : X → X} (rev : Function.Involutive F)
    (E : X → ℝ) (sep : Function.Injective (afterCharge F E)) (p : ProbDist X) :
    let ψ := sqrtState p
    let δ := pinchDensity (fun i => i) ψ
    let B := fun ρ : DensityMatrix X => partialTraceLeft
      (unitaryConj (basisMove (batteryStep F E)) (readyInput F E ρ.mat))
    B ψ = B δ ∧
    ∃ σ : DensityMatrix X, σ.mat = batteryRead F E ψ.mat ∧
      σ.mat = batteryRead F E δ.mat ∧
      vonNeumannEntropy σ - vonNeumannEntropy ψ =
        shannonEntropy (blockDist (afterCharge F E) ψ) ∧
      vonNeumannEntropy σ - vonNeumannEntropy δ = 0 := by
  intro ψ δ B
  have eq (ρ : DensityMatrix X) :
      pinchDensity (afterCharge F E) ρ = pinchDensity (fun i => i) ρ := by
    apply DensityMatrix.ext
    ext i j
    simp only [pinchDensity_mat,pinch_apply,sep.eq_iff]
  have fixed : pinchDensity (afterCharge F E) δ = δ := by
    rw [eq]
    exact DensityMatrix.ext (pinch_idempotent _ _)
  constructor
  · unfold B
    rw [transfer_marginal rev,transfer_marginal rev]
    have same : diagDist ψ = diagDist δ := by
      ext i
      simp [diagDist,δ,pinchDensity_mat,pinch_apply]
    rw [blockDist_eq_pushDist,blockDist_eq_pushDist,same]
  refine ⟨unitaryConjDensity (basis_unitary rev.injective) δ,?_,?_,?_,?_⟩
  · rw [transfer_system rev,eq]
    rfl
  · rw [transfer_system rev,fixed]
    rfl
  · rw [vonNeumann_unitaryConj,blockDist_eq_pushDist,shannonEntropy_push_of_injective sep,
      vonNeumann_pinch_id,vonNeumann_sqrtState,sub_zero]
  rw [vonNeumann_unitaryConj,sub_self]


/-- A reflected finite ladder. Positive drift means the input favours
the higher end in the mean. Energies use units with ℏ = 1. -/
def ladderDrift (p : ProbDist (Fin n)) :=
  ∑ i, p.prob i * ((i.val : ℝ) - (i.rev.val : ℝ))

def rung (gap : ℝ) (i : Fin n) : ℝ := gap * i.val

def ladderHeat (p : ProbDist (Fin n)) (gap : ℝ) :=
  let L := afterCharge Fin.rev (rung (n := n) gap)
  ∑ z, (blockDist L (sqrtState p)).prob z * z.val

theorem ladder_heat (p : ProbDist (Fin n)) (gap : ℝ) :
    ladderHeat p gap = gap * ladderDrift p := by
  unfold ladderHeat
  dsimp only
  rw [blockDist_eq_pushDist,diagDist_sqrtState,sum_pushDist_mul (afterCharge Fin.rev (rung gap)) p (fun z => z.val),
    ladderDrift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [afterCharge,rung]
  ring

theorem rung_separates {gap : ℝ} (pos : 0 < gap) :
    Function.Injective (afterCharge Fin.rev (rung (n := n) gap)) := by
  intro i j h
  have e := congrArg Subtype.val h
  simp only [afterCharge,rung,← mul_sub] at e
  have v := mul_left_cancel₀ pos.ne' e
  have s (k : Fin n) : (k.rev.val : ℝ) + k.val + 1 = n := by
    exact_mod_cast (show k.rev.val + k.val + 1 = n by rw [Fin.val_rev]; omega)
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith [s i,s j])

def ladderOutput (p : ProbDist (Fin n)) (gap : ℝ) :=
  unitaryConjDensity (basis_unitary (show Function.Involutive (@Fin.rev n) from
    Fin.rev_rev).injective) (pinchDensity (afterCharge Fin.rev (rung gap)) (sqrtState p))

def ladderGain (p : ProbDist (Fin n)) (gap : ℝ) :=
  vonNeumannEntropy (ladderOutput p gap) - vonNeumannEntropy (sqrtState p)

theorem ladder_read (p : ProbDist (Fin n)) {gap : ℝ} (pos : 0 < gap) :
    let E := rung (n := n) gap
    let ψ := sqrtState p
    let U := basisMove (batteryStep Fin.rev E)
    let D := transfer Fin.rev E
    let J := unitaryConj U (readyInput Fin.rev E ψ.mat)
    (ladderOutput p gap).mat = MeasurementAsErasure.partialTraceRight J ∧
    (ladderOutput p gap).mat = phaseReads D (gapTimes D) (unitaryConj (basisMove Fin.rev) ψ.mat) ∧
    partialTraceLeft J = (classicalState (pushDist (afterCharge Fin.rev E) p)).mat ∧
    ladderGain p gap = shannonEntropy p := by
  intro E ψ U D J
  have rev : Function.Involutive (@Fin.rev n) := Fin.rev_rev
  have out : (ladderOutput p gap).mat = batteryRead Fin.rev E ψ.mat :=
    (transfer_system rev E ψ).symm
  refine ⟨out,out.trans (gap_average rev E ψ.mat).symm,?_,?_⟩
  · unfold J U ψ
    rw [transfer_marginal rev,blockDist_eq_pushDist,diagDist_sqrtState]
  obtain ⟨_,σ,h,_,gain,_⟩ := transfer_contrast rev E (rung_separates pos) p
  have same : σ = ladderOutput p gap := DensityMatrix.ext (h.trans out.symm)
  rw [same,blockDist_eq_pushDist,diagDist_sqrtState,
    shannonEntropy_push_of_injective (rung_separates pos)] at gain
  exact gain

theorem ladder_spacing (p : ProbDist (Fin n)) (T : ℝ) {gap : ℝ}
    (pos : 0 < gap) (drift : 0 < ladderDrift p) :
    ladderHeat p gap = T * ladderGain p gap ↔
      gap = T * shannonEntropy p / ladderDrift p := by
  rw [ladder_heat,(ladder_read p pos).2.2.2,eq_div_iff drift.ne']


/-- The state and number of rungs may vary with the pencil. Crossing flux
is identified with the mean charge acquired by the battery. -/
theorem ladder_field {M : Type} {r : Geometry.Region M d} (ms : MeasurerField r)
    (hd : 3 ≤ d) (size : M → (Fin d → ℝ) → ℕ)
    (law : ∀ x u, ProbDist (Fin (size x u))) (spacing : M → (Fin d → ℝ) → ℝ)
    (pos : ∀ x u, IsNull u → 0 < spacing x u)
    (cross : ∀ x u, IsNull u →
      (ms.measurer x).deltaQ u = ladderHeat (law x u) (spacing x u))
    (area : ∀ x u, IsNull u → ladderGain (law x u) (spacing x u) =
      (ms.measurer x).η * (ms.measurer x).deltaA u) :
    (∃ Λ : ℝ, ∀ x : M,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x u, IsNull u → spacing x u * ladderDrift (law x u) =
        (ms.measurer x).temperature * shannonEntropy (law x u) := by
  rw [← einstein_iff_canonical_landauer_ledgers_balance hd r ms]
  refine forall_congr' fun x => ?_
  rw [registrationLedger_iff_ledger _ _ (by
    rw [Chain.horizonRegistrar_kT,Chain.horizonBath_kT,ms.measurer_temperature_eq_TU x])]
  unfold LedgerBalances
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [cross x u hu,ladder_heat,mul_assoc,← area x u hu,
    (ladder_read _ (pos x u hu)).2.2.2]


/-- Populations decreasing up the ladder cannot supply the positive
transfer required by a nonzero gain at positive temperature. -/
theorem passive_drift (p : ProbDist (Fin n)) (down : Antitone p.prob) :
    ladderDrift p ≤ 0 := by
  let f := fun i : Fin n => p.prob i * ((i.val : ℝ) - i.rev.val)
  have pair (i : Fin n) : f i + f i.rev ≤ 0 := by
    unfold f
    rw [Fin.rev_rev,show ∀ x y a b : ℝ, x * (a - b) + y * (b - a) =
      (x-y) * (a-b) from by intros; ring]
    rcases le_total i i.rev with h|h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (down h))
        (sub_nonpos.mpr (Nat.cast_le.mpr h))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (down h))
      (sub_nonneg.mpr (Nat.cast_le.mpr h))
  have s := Finset.sum_nonpos (s := Finset.univ) (fun i _ => pair i)
  have e : ∑ i : Fin n, f i.rev = ∑ i, f i := Equiv.sum_comp (Fin.revPerm (n := n)) f
  rw [Finset.sum_add_distrib,e] at s
  change ∑ i, f i ≤ 0
  linarith

theorem passive_obstruction (p : ProbDist (Fin n)) (down : Antitone p.prob)
    {T gap : ℝ} (hot : 0 < T) (pos : 0 < gap) (active : 0 < shannonEntropy p) :
    ladderHeat p gap < T * ladderGain p gap := by
  rw [ladder_heat,(ladder_read p pos).2.2.2]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos pos.le (passive_drift p down))
    (mul_pos hot active)


/-- Keep a distinction of the battery value outside the reversal.
Pinching describes ignoring the external copy. -/
def returnStep (F : X → X) (E : X → ℝ) (keep : ↥(chargeSet F E) → Y)
    (R : Matrix X X ℂ) :=
  let U := basisMove (batteryStep F E)
  unitaryConj U (pinch (keep ∘ Prod.snd) (unitaryConj U (readyInput F E R)))

theorem return_joint {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (R : Matrix X X ℂ) :
    returnStep F E keep R = readyInput F E (pinch (keep ∘ afterCharge F E) R) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have v := battery_involution rev E
  simp only [returnStep,basis_entry v,pinch_apply,v _,readyInput,Matrix.of_apply]
  by_cases h : a = readyCharge F E ∧ b = readyCharge F E
  · rcases h with ⟨rfl,rfl⟩
    simp [battery_ready]
  simp [h]

theorem retained_entropy (p : ProbDist X) (L : X → Y) :
    vonNeumannEntropy (pinchDensity L (sqrtState p)) = shannonEntropy (pushDist L p) := by
  let A : Matrix X Y ℂ := Matrix.of fun i y => if L i = y then sqrtAmp p i else 0
  have left : (pinchDensity L (sqrtState p)).mat = A * Aᴴ := by
    ext i j
    rw [pinchDensity_mat,pinch_apply,Matrix.mul_apply]
    simp [A,sqrtState,Matrix.vecMulVec_apply,ite_mul,eq_comm,apply_ite]
    split <;> simp_all
  have right : Aᴴ * A = (classicalState (pushDist L p)).mat := by
    ext y z
    rw [Matrix.mul_apply]
    simp only [A,Matrix.conjTranspose_apply,Matrix.of_apply,classicalState,Matrix.diagonal_apply]
    by_cases h : y = z
    · subst z
      rw [ite_eq_left rfl,pushDist_prob,Finset.sum_filter,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases a : L i = y
      · simp [a,mul_comm]
        exact sqrtAmp_mul_star p i
      simp [a]
    rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : L i = y
    · simp [a,h]
    simp [a]
  rw [vonNeumannEntropy_eq_specEntropy,
    specEntropy_congr _ (isHermitian_mul_conjTranspose_self A) left,
    specEntropy_mul_conjTranspose,specEntropy_congr _ (classicalState (pushDist L p)).isHermitian right]
  exact specEntropy_diagonal (pushDist L p).prob (classicalState (pushDist L p)).isHermitian


/-- Reusing the same system after a partial record survives. -/
theorem reuse_budget {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (p : ProbDist X) :
    let ψ := sqrtState p
    let L := afterCharge F E
    let q := pushDist L p
    let δ := pinchDensity (keep ∘ L) ψ
    returnStep F E keep ψ.mat = readyInput F E δ.mat ∧
    vonNeumannEntropy δ = shannonEntropy (pushDist keep q) ∧
    ∃ σ : DensityMatrix X, σ.mat = batteryRead F E ψ.mat ∧
      σ.mat = batteryRead F E δ.mat ∧
      vonNeumannEntropy σ - vonNeumannEntropy δ =
        shannonEntropy q - shannonEntropy (pushDist keep q) ∧
      ∀ Q : ℝ, RecordRecovery.ClearGiven bath q id keep (readyCharge F E) Q ↔
        bath.kT * (vonNeumannEntropy σ - vonNeumannEntropy δ) ≤ Q := by
  intro ψ L q δ
  have residual : vonNeumannEntropy δ = shannonEntropy (pushDist keep q) := by
    unfold q
    rw [pushDist_pushDist]
    exact retained_entropy p (keep ∘ L)
  have again : pinchDensity L δ = pinchDensity L ψ := by
    apply DensityMatrix.ext
    ext i j
    by_cases h : L i = L j <;> simp [δ,pinchDensity_mat,pinch_apply,h]
  let σ := unitaryConjDensity (basis_unitary rev.injective) (pinchDensity L ψ)
  have gain : vonNeumannEntropy σ - vonNeumannEntropy δ =
      shannonEntropy q - shannonEntropy (pushDist keep q) := by
    unfold σ ψ
    rw [vonNeumann_unitaryConj,retained_entropy,residual]
  refine ⟨return_joint rev E keep ψ.mat,residual,σ,(transfer_system rev E ψ).symm,?_,gain,?_⟩
  · rw [transfer_system rev]
    unfold L at again
    rw [again]
    rfl
  intro Q
  have inj : Function.Injective (fun i => (id i,keep i)) := fun _ _ e => congrArg Prod.fst e
  rw [gain,RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn]


/-- The second outward stroke transfers the same mean energy even
when a surviving record strictly reduces the new entropy. -/
theorem reuse_shortfall (p : ProbDist (Fin n)) {gap : ℝ} (pos : 0 < gap)
    (keep : ↥(chargeSet Fin.rev (rung (n := n) gap)) → Y)
    (balance₁ : ladderHeat p gap = bath.kT * ladderGain p gap) :
    let E := rung (n := n) gap
    let L := afterCharge Fin.rev E
    let ψ := sqrtState p
    let δ := pinchDensity (keep ∘ L) ψ
    let U := basisMove (batteryStep Fin.rev E)
    let J := unitaryConj U (returnStep Fin.rev E keep ψ.mat)
    let record := shannonEntropy (pushDist keep (pushDist L p))
    partialTraceLeft J = (classicalState (pushDist L p)).mat ∧
    MeasurementAsErasure.partialTraceRight J = (ladderOutput p gap).mat ∧
    ladderHeat p gap -
      bath.kT * (vonNeumannEntropy (ladderOutput p gap) - vonNeumannEntropy δ) =
        bath.kT * record := by
  intro E L ψ δ U J record
  have rev : Function.Involutive (@Fin.rev n) := Fin.rev_rev
  obtain ⟨back,residual,σ,h,h',_,_⟩ := reuse_budget bath rev E keep p
  have joint : J = unitaryConj U (readyInput Fin.rev E δ.mat) :=
    congrArg (unitaryConj U) back
  rw [joint]
  refine ⟨?_,?_,?_⟩
  · unfold U
    rw [transfer_marginal rev,blockDist_eq_pushDist]
    have diag : diagDist δ = p := by
      rw [← diagDist_sqrtState p]
      ext i
      simp [diagDist,δ,ψ,pinchDensity_mat,pinch_apply]
    rw [diag]
  · exact h'.symm.trans (h.trans (ladder_read p pos).1.symm)
  have e : vonNeumannEntropy δ = record := residual
  rw [balance₁,ladderGain,vonNeumann_sqrtState,e]
  ring


/-- Compute the transfer, write a coarse label by a controlled swap,
then undo the transfer. The pointer has degenerate energy. -/
def writeBack (F : X → X) (E : X → ℝ) (keep : ↥(chargeSet F E) → Y) (blank : Y)
    (s : (X × ↥(chargeSet F E)) × Y) :=
  let t := batteryStep F E s.1
  (batteryStep F E t, Equiv.swap blank (keep t.2) s.2)

omit [Fintype Y] [DecidableEq X] in
theorem write_reversible {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) :
    Function.Involutive (writeBack F E keep blank) := by
  intro s
  simp [writeBack,battery_involution rev E _]

omit [Fintype Y] [DecidableEq X] in
theorem write_basis {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (i : X) :
    writeBack F E keep blank ((i,readyCharge F E),blank) =
      ((i,readyCharge F E),keep (afterCharge F E i)) := by
  simp only [writeBack,battery_involution rev E _]
  rw [battery_ready,Equiv.swap_apply_left]

set_option maxHeartbeats 600000 in
theorem write_unitary {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) :
    let U := basisMove (writeBack F E keep blank)
    let H := Matrix.diagonal (fun s : (X × ↥(chargeSet F E)) × Y =>
      (combinedEnergy F E s.1 : ℂ))
    Uᴴ * U = 1 ∧ H * U = U * H ∧
      ∀ R, unitaryConj U (unitaryConj U R) = R := by
  intro U H
  have inv := write_reversible rev E keep blank
  refine ⟨basis_unitary inv.injective,
    basis_conserves (F := writeBack F E keep blank) (fun s => combinedEnergy F E s.1) (fun s => ?_),?_⟩
  · simp [writeBack,battery_involution rev E _]
  intro R
  ext i j
  rw [basis_entry inv,basis_entry inv,inv,inv]

def blankInput (blank : Y) (R : Matrix X X ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun s t => if s.2 = blank ∧ t.2 = blank then R s.1 t.1 else 0

def written (F : X → X) (E : X → ℝ) (keep : ↥(chargeSet F E) → Y)
    (blank : Y) (R : Matrix X X ℂ) :=
  unitaryConj (basisMove (writeBack F E keep blank)) (blankInput blank (readyInput F E R))

theorem written_entry {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (R : Matrix X X ℂ)
    (s t : X × ↥(chargeSet F E)) (a b : Y) :
    written F E keep blank R (s,a) (t,b) =
      if a = keep (batteryStep F E s).2 ∧ b = keep (batteryStep F E t).2
      then readyInput F E R s t else 0 := by
  have swap (x y : Y) : Equiv.swap blank y x = blank ↔ x = y := by
    exact ⟨fun h => (Equiv.swap blank y).injective (h.trans (Equiv.swap_apply_right blank y).symm),
      by rintro rfl; exact Equiv.swap_apply_right _ _⟩
  rw [written,basis_entry (write_reversible rev E keep blank)]
  simp only [blankInput,Matrix.of_apply,writeBack,battery_involution rev E _,swap]

theorem written_return {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (R : Matrix X X ℂ) :
    MeasurementAsErasure.partialTraceRight (written F E keep blank R) =
      returnStep F E keep R := by
  ext s t
  rw [partialTraceRight_apply,returnStep,basis_entry (battery_involution rev E),pinch_apply,
    basis_entry (battery_involution rev E),battery_involution rev E s,battery_involution rev E t]
  simp only [written_entry rev,Function.comp_apply]
  rw [Finset.sum_eq_single (keep (batteryStep F E s).2)]
  · simp
  · intro y _ h
    simp [h]
  · simp


theorem written_pointer {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (ρ : DensityMatrix X) :
    partialTraceLeft (written F E keep blank ρ.mat) =
      (classicalState (blockDist (keep ∘ afterCharge F E) ρ)).mat := by
  ext a b
  rw [partialTraceLeft_apply,Fintype.sum_prod_type]
  simp only [written_entry rev,readyInput,Matrix.of_apply,classicalState,Matrix.diagonal_apply,
    blockDist_prob_ofReal,trace_blockProj_mul,Function.comp_apply]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (readyCharge F E)]
    · simp [battery_ready,eq_comm]
    · intro c _ ne
      simp [ne]
    · simp
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i _
  exact Finset.sum_eq_zero fun c _ => ite_eq_right fun e => h (e.1.trans e.2.symm)

theorem write_obstruction {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (p : ProbDist X)
    (active : 0 < shannonEntropy (pushDist (keep ∘ afterCharge F E) p)) :
    let read := fun ρ : DensityMatrix X =>
      MeasurementAsErasure.partialTraceRight (written F E keep blank ρ.mat)
    let ψ := sqrtState p
    let δ := pinchDensity (keep ∘ afterCharge F E) ψ
    read ψ = read δ ∧ ψ ≠ δ ∧
      ¬ ∃ decode : Matrix (X × ↥(chargeSet F E)) (X × ↥(chargeSet F E)) ℂ → DensityMatrix X,
        ∀ ρ, decode (read ρ) = ρ := by
  intro read ψ δ
  have same : read ψ = read δ := by
    unfold read δ
    rw [written_return rev,written_return rev,return_joint rev,return_joint rev,
      pinchDensity_mat,pinch_idempotent]
  have ne : ψ ≠ δ := by
    intro e
    have h := congrArg vonNeumannEntropy e
    unfold δ ψ at h
    rw [vonNeumann_sqrtState,retained_entropy] at h
    exact active.ne h
  refine ⟨same,ne,?_⟩
  rintro ⟨decode,ok⟩
  exact ne ((ok ψ).symm.trans ((congrArg decode same).trans (ok δ)))

theorem written_budget {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Y) (blank : Y) (p : ProbDist X) :
    let U := basisMove (writeBack F E keep blank)
    let ψ := sqrtState p
    let J := written F E keep blank ψ.mat
    let q := pushDist (afterCharge F E) p
    unitaryConj U J = blankInput blank (readyInput F E ψ.mat) ∧
    partialTraceLeft J = (classicalState (pushDist keep q)).mat ∧
    ∃ δ σ : DensityMatrix X,
      MeasurementAsErasure.partialTraceRight J = readyInput F E δ.mat ∧
      σ.mat = batteryRead F E δ.mat ∧
      vonNeumannEntropy δ = shannonEntropy (pushDist keep q) ∧
      ∀ Q : ℝ, RecordRecovery.ClearGiven bath q id keep (readyCharge F E) Q ↔
        bath.kT * (vonNeumannEntropy σ - vonNeumannEntropy δ) ≤ Q := by
  intro U ψ J q
  obtain ⟨back,residual,σ,_,next,_,price⟩ := reuse_budget bath rev E keep p
  refine ⟨(write_unitary rev E keep blank).2.2 _,?_,pinchDensity (keep ∘ afterCharge F E) ψ,
    σ,(written_return rev E keep blank ψ.mat).trans back,next,residual,price⟩
  unfold J ψ q
  rw [written_pointer rev,blockDist_eq_pushDist,diagDist_sqrtState,pushDist_pushDist]


/-- A bilateral pointer on integer sites. We use matrix entries on
the finite occupied support, without an infinite matrix product. -/
def travel (L : X → ℤ) (t : ℤ) : Equiv.Perm (X × ℤ) where
  toFun s := (s.1,s.2 + t * L s.1)
  invFun s := (s.1,s.2 - t * L s.1)
  left_inv s := by simp
  right_inv s := by simp

omit [Fintype X] [DecidableEq X] in
theorem travel_group (L : X → ℤ) (s t : ℤ) :
    (travel L s).trans (travel L t) = travel L (s+t) ∧
    (travel L s).symm = travel L (-s) := by
  constructor <;> ext x <;> simp [travel,add_mul,add_assoc,sub_eq_add_neg]

def lineState (L : X → ℤ) (t : ℤ) (R : Matrix X X ℂ) :=
  (blankInput (0 : ℤ) R).submatrix (travel L t).symm (travel L t).symm

def lineRead (L : X → ℤ) (t : ℤ) (R : Matrix X X ℂ) : Matrix X X ℂ :=
  Matrix.of fun i j => ∑' z : ℤ, lineState L t R (i,z) (j,z)

omit [Fintype X] [DecidableEq X] in
theorem line_trace (L : X → ℤ) (t : ℤ) (R : Matrix X X ℂ) :
    lineRead L t R = if t = 0 then R else Matrix.of (fun i j => if L i = L j then R i j else 0) := by
  ext i j
  rw [lineRead,Matrix.of_apply,tsum_eq_single (t * L i)]
  · by_cases h : t = 0
    · simp [lineState,travel,blankInput,h]
    simp [lineState,travel,blankInput,sub_eq_zero,h,mul_right_inj' h]
  intro z hz
  simp [lineState,travel,blankInput,sub_eq_zero,hz]

omit [Fintype X] [DecidableEq X] in
theorem line_rewind (L : X → ℤ) (t : ℤ) (R : Matrix X X ℂ) :
    (lineState L t R).submatrix (travel L (-t)).symm (travel L (-t)).symm =
      blankInput (0 : ℤ) R := by
  rw [← (travel_group L t t).2]
  ext i j
  simp [lineState]

def bitSpeed (L : X → Bool) (i : X) : ℤ := if L i then 1 else 0

def ringSpeed (N : ℕ) (L : X → Bool) (i : X) : ZMod N := if L i then 1 else 0

theorem bit_trace (L : X → Bool) {t : ℤ} (ne : t ≠ 0) (R : Matrix X X ℂ) :
    lineRead (bitSpeed L) t R = pinch L R := by
  rw [line_trace,ite_eq_right ne]
  ext i j
  rw [Matrix.of_apply,pinch_apply]
  cases a : L i <;> cases b : L j <;> simp [bitSpeed,a,b]

theorem ring_trace {N : ℕ} [NeZero N] (μ : ProbDist (ZMod N)) (L : X → Bool) (t : ℕ) (R : Matrix X X ℂ) :
    reduced (ringSpeed N L) μ t R = if N ∣ t then R else pinch L R := by
  rw [reduce_eq]
  by_cases h : N ∣ t
  · have z := (ZMod.natCast_eq_zero_iff t N).mpr h
    ext i j
    simp [pinch_apply,h,nsmul_eq_mul,z]
  rw [ite_eq_right h]
  have z := mt (ZMod.natCast_eq_zero_iff t N).mp h
  ext i j
  rw [pinch_apply,pinch_apply]
  cases a : L i <;> cases b : L j <;> simp [ringSpeed,a,b,nsmul_eq_mul,z,Ne.symm z]


/-- A single finite phase model agrees at every step up to a chosen
horizon. At its first return the finite model restores the input. -/
theorem ring_window {N : ℕ} [NeZero N] (μ : ProbDist (ZMod N)) (L : X → Bool)
    (R : Matrix X X ℂ) :
    (∀ t : ℕ, t < N →
      PhaseOrbit.average (tone (ringSpeed N L) t) N R = lineRead (bitSpeed L) t R) ∧
    reduced (ringSpeed N L) μ N R = R := by
  refine ⟨?_,recurrence _ _ _⟩
  intro t ht
  rw [← effective_average (ringSpeed N L) μ,ring_trace]
  by_cases z : t = 0
  · simp [z,line_trace]
  rw [ite_eq_right (show ¬ N ∣ t from fun h => ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero z) h)),
    bit_trace L (by exact_mod_cast z : (t : ℤ) ≠ 0)]

/-- A pointer carried by the transfer label reproduces the retained
charge experiment in either direction away from the blank site. -/
theorem line_budget {F : X → X} (rev : Function.Involutive F) (E : X → ℝ)
    (keep : ↥(chargeSet F E) → Bool) (p : ProbDist X) :
    let L := keep ∘ afterCharge F E
    let ψ := sqrtState p
    let q := pushDist (afterCharge F E) p
    ∃ δ σ : DensityMatrix X,
      (∀ t : ℤ, t ≠ 0 → lineRead (bitSpeed L) t ψ.mat = δ.mat) ∧
      readyInput F E δ.mat = MeasurementAsErasure.partialTraceRight
        (written F E keep false ψ.mat) ∧
      σ.mat = batteryRead F E δ.mat ∧
      vonNeumannEntropy δ = shannonEntropy (pushDist keep q) ∧
      ∀ Q : ℝ, RecordRecovery.ClearGiven bath q id keep (readyCharge F E) Q ↔
        bath.kT * (vonNeumannEntropy σ - vonNeumannEntropy δ) ≤ Q := by
  intro L ψ q
  obtain ⟨back,residual,σ,_,next,_,price⟩ := reuse_budget bath rev E keep p
  refine ⟨pinchDensity L ψ,σ,fun _ h => bit_trace L h ψ.mat,?_,next,residual,price⟩
  exact ((written_return rev E keep false ψ.mat).trans back).symm

/-- All reduced states off the initial slice together still fail
to distinguish two inputs. The full state can be rewound at any step. -/
theorem line_history (L : X → Bool) (p : ProbDist X)
    (active : 0 < shannonEntropy (pushDist L p)) :
    let ψ := sqrtState p
    let δ := pinchDensity L ψ
    ψ ≠ δ ∧
    (∀ t : ℤ, t ≠ 0 →
      lineRead (bitSpeed L) t ψ.mat = lineRead (bitSpeed L) t δ.mat ∧
      (lineState (bitSpeed L) t ψ.mat).submatrix (travel (bitSpeed L) (-t)).symm
        (travel (bitSpeed L) (-t)).symm = blankInput (0 : ℤ) ψ.mat) ∧
    ¬ ∃ decode : ({t : ℤ // t ≠ 0} → Matrix X X ℂ) → DensityMatrix X,
      ∀ ρ : DensityMatrix X, decode (fun t => lineRead (bitSpeed L) t.val ρ.mat) = ρ := by
  intro ψ δ
  have ne : ψ ≠ δ := by
    intro e
    have h := congrArg vonNeumannEntropy e
    unfold δ ψ at h
    rw [vonNeumann_sqrtState,retained_entropy] at h
    exact active.ne h
  have same (t : ℤ) (h : t ≠ 0) :
      lineRead (bitSpeed L) t ψ.mat = lineRead (bitSpeed L) t δ.mat := by
    unfold δ
    rw [bit_trace L h,bit_trace L h,pinchDensity_mat,pinch_idempotent]
  refine ⟨ne,fun t h => ⟨same t h,line_rewind _ _ _⟩,?_⟩
  rintro ⟨decode,ok⟩
  exact ne ((ok ψ).symm.trans ((congrArg decode (funext fun t => same t.val t.property)).trans (ok δ)))


/- The two rows of the source specify what the same head encounters
on opposite sides of its blank position. -/
variable {m : ℕ}

def headWord (pos neg : X → Fin m → Y) (blank : Y) (k : ℤ) (x : X) (i : Fin m) :=
  if (i.val : ℤ) < k then pos x i else if (i.val : ℤ) < -k then neg x i else blank

def headSwap (pos neg : X → Fin m → Y) (blank : Y) (k : ℤ) (x : X)
    (w : Fin m → Y) (i : Fin m) := Equiv.swap blank (headWord pos neg blank k x i) (w i)

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem head_cancel (pos neg : X → Fin m → Y) (blank : Y) (k : ℤ) (x : X) :
    Function.Involutive (headSwap pos neg blank k x) := by
  intro w
  funext i
  simp [headSwap]

def headMove (pos neg : X → Fin m → Y) (blank : Y) (t : ℤ)
    (s : ℤ × X × (Fin m → Y)) :=
  (s.1+t,s.2.1,headSwap pos neg blank (s.1+t) s.2.1 (headSwap pos neg blank s.1 s.2.1 s.2.2))

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem head_group (pos neg : X → Fin m → Y) (blank : Y) (a b : ℤ)
    (s : ℤ × X × (Fin m → Y)) :
    headMove pos neg blank b (headMove pos neg blank a s) = headMove pos neg blank (a+b) s ∧
    headMove pos neg blank (-a) (headMove pos neg blank a s) = s := by
  simp [headMove,head_cancel pos neg blank _ _ _,add_assoc]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem head_local (pos neg : X → Fin m → Y) (blank : Y)
    (s : ℤ × X × (Fin m → Y)) (i : Fin m)
    (away : s.1 ≠ i.val) (back : s.1 ≠ -(i.val : ℤ) - 1) :
    (headMove pos neg blank 1 s).2.2 i = s.2.2 i := by
  have e : headWord pos neg blank (s.1+1) s.2.1 i = headWord pos neg blank s.1 s.2.1 i := by
    unfold headWord
    split_ifs <;> first | rfl | omega
  simp [headMove,headSwap,e]

def headJoint (pos neg : X → Fin m → Y) (blank : Y) (t : ℤ) (R : Matrix X X ℂ) :=
  let pre := fun s : X × (Fin m → Y) => (headMove pos neg blank (-t) (t,s)).2
  (blankInput (fun _ : Fin m => blank) R).submatrix pre pre

theorem head_read (pos neg : X → Fin m → Y) (blank : Y) (t : ℤ) (R : Matrix X X ℂ) :
    MeasurementAsErasure.partialTraceRight (headJoint pos neg blank t R) =
      pinch (headWord pos neg blank t) R := by
  have back (x : X) (w : Fin m → Y) :
      (headMove pos neg blank (-t) (t,x,w)).2.2 = (fun _ => blank) ↔
        w = headWord pos neg blank t x := by
    have e (u : Fin m → Y) : headSwap pos neg blank 0 x u = u := by
      funext i
      simp [headSwap,headWord,show ¬ (i.val : ℤ) < 0 by omega]
    simp only [headMove,add_neg_cancel,e]
    rw [← (head_cancel pos neg blank t x).injective.eq_iff (a := w) (b := headWord pos neg blank t x)]
    have r : headSwap pos neg blank t x (headWord pos neg blank t x) = fun _ => blank := by
      funext i
      simp [headSwap]
    rw [r]
  ext i j
  rw [partialTraceRight_apply,pinch_apply]
  simp only [headJoint,Matrix.submatrix_apply,blankInput,Matrix.of_apply,back]
  rw [Finset.sum_eq_single (headWord pos neg blank t i)]
  · simp [headMove]
  · intro w _ h
    simp [h]
  · simp


def headEntropy (pos neg : X → Fin m → Y) (blank : Y) (p : ProbDist X) (t : ℤ) :=
  vonNeumannEntropy (pinchDensity (headWord pos neg blank t) (sqrtState p))

theorem head_budget (pos neg : X → Fin m → Y) (blank : Y) (p : ProbDist X) (t : ℤ) (reset : X) :
    let ψ := sqrtState p
    let L := headWord pos neg blank t
    MeasurementAsErasure.partialTraceRight (headJoint pos neg blank t ψ.mat) =
      (pinchDensity L ψ).mat ∧
    headEntropy pos neg blank p t = shannonEntropy (pushDist L p) ∧
    ∀ Q : ℝ, RecordRecovery.ClearGiven bath p id L reset Q ↔
      bath.kT * (shannonEntropy p - headEntropy pos neg blank p t) ≤ Q := by
  intro ψ L
  have e : headEntropy pos neg blank p t = shannonEntropy (pushDist L p) :=
    retained_entropy p L
  refine ⟨head_read pos neg blank t ψ.mat,e,?_⟩
  intro Q
  have inj : Function.Injective (fun i => (id i,L i)) := fun _ _ e => congrArg Prod.fst e
  rw [e,RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn]

theorem head_mirror (pos neg : X → Fin m → Y) (blank : Y) (p : ProbDist X) (t : ℤ) :
    headEntropy pos neg blank p (-t) = headEntropy neg pos blank p t := by
  have e : headWord pos neg blank (-t) = headWord neg pos blank t := by
    funext x i
    unfold headWord
    split_ifs <;> first | rfl | omega
  rw [headEntropy,headEntropy,e]

theorem head_direction (law : ProbDist Y) (blank : Y) (j : Fin m) :
    let src := independentCopies m law
    let repeatOne := fun w : Fin m → Y => fun _ : Fin m => w j
    (∀ i : Fin m, pushDist (fun w => w i) src =
      pushDist (fun w => repeatOne w i) src) ∧
    headEntropy id repeatOne blank src m = m * shannonEntropy law ∧
    headEntropy id repeatOne blank src (-m) = shannonEntropy law ∧
    headEntropy repeatOne id blank src m = shannonEntropy law := by
  intro src repeatOne
  have full (f g : (Fin m → Y) → Fin m → Y) :
      headEntropy f g blank src m = shannonEntropy (pushDist f src) := by
    have e : headWord f g blank m = f := by
      funext x i
      unfold headWord
      rw [ite_eq_left (by exact_mod_cast i.isLt : (i.val : ℤ) < m)]
    rw [headEntropy,e,retained_entropy]
  have shared : pushDist repeatOne src = sharedCopies m law := by
    unfold sharedCopies
    conv => rhs; rw [← (copy_marginals law j).1]
    rw [pushDist_pushDist]
    rfl
  refine ⟨fun i => (copy_marginals law i).1.trans (copy_marginals law j).1.symm,?_⟩
  rw [head_mirror,full,full,shared,show pushDist id src = src from pushDist_id' _]
  exact ⟨(copy_prices law j).1,(copy_prices law j).2,(copy_prices law j).2⟩


theorem head_product (law : ProbDist Y) (f : Fin m → Y → Y) :
    pushDist (fun w : Fin m → Y => fun i => f i (w i)) (independentCopies m law) =
      ProbDist.pi (fun i => pushDist (f i) law) := by
  ext w
  simp only [pushDist_prob,independentCopies,ProbDist.pi,Finset.sum_filter]
  rw [Fintype.prod_sum (fun i y => if f i y = w i then law.prob y else 0)]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs with h
  · exact Finset.prod_congr rfl (fun i _ => (ite_eq_left (congrFun h i)).symm)
  · rw [funext_iff] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem head_growth (law : ProbDist Y) (blank : Y) (j : Fin m)
    {t : ℕ} (ht : 0 < t) (hm : t ≤ m) :
    let src := independentCopies m law
    let repeatOne := fun w : Fin m → Y => fun _ : Fin m => w j
    headEntropy id repeatOne blank src t = t * shannonEntropy law ∧
    headEntropy id repeatOne blank src (-t) = shannonEntropy law := by
  intro src repeatOne
  let f := fun i : Fin m => fun y : Y => if i.val < t then y else blank
  have mask (a b : (Fin m → Y) → Fin m → Y) :
      headWord a b blank t = fun w i => f i (a w i) := by
    funext w i
    simp [headWord,f,show ¬ (i.val : ℤ) < -(t : ℤ) by omega]
  rw [head_mirror,headEntropy,headEntropy,mask,mask,retained_entropy,retained_entropy]
  constructor
  · unfold src
    simp only [id_eq,head_product law f,shannonEntropy_pi]
    have cost (i : Fin m) : shannonEntropy (pushDist (f i) law) =
        if i.val < t then shannonEntropy law else 0 := by
      by_cases h : i.val < t
      · simp [f,h,pushDist_id']
      simp [f,h,pushDist_const,shannonEntropy_pointMass]
    simp only [cost,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have count : (Finset.univ.filter (fun i : Fin m => i.val < t)).card = t := by
      have e : Finset.univ.filter (fun i : Fin m => i.val < t) =
          Finset.univ.map (Fin.castLEEmb hm) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
        exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.isLt⟩
      rw [e,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    rw [count]
  · have inj : Function.Injective (fun y : Y => fun i => f i y) := by
      intro a b eq
      simpa [f,ht] using congrFun eq (⟨0,ht.trans_le hm⟩ : Fin m)
    have e := shannonEntropy_push_of_injective inj (pushDist (fun w => w j) src)
    rw [pushDist_pushDist] at e
    exact e.trans (congrArg shannonEntropy (copy_marginals law j).1)


/-- The gate at the origin copies the source bit into a blank control.
Off the origin the stored control alone selects the scan. -/
def selector (k : ℤ) (b c : Bool) := if k = 0 then xor b c else c

theorem selector_cancel (k : ℤ) (b c : Bool) : selector k b (selector k b c) = c := by
  unfold selector
  split <;> cases b <;> cases c <;> rfl

def routeRow (j : Fin m) (b : Bool) (w : Fin m → Y) : Fin m → Y :=
  if b then w else fun _ => w j

def switchMove (j : Fin m) (blank : Y) (b : Bool) (t : ℤ)
    (s : Bool × ℤ × (Fin m → Y) × (Fin m → Y)) :=
  let c := selector s.2.1 b s.1
  (selector (s.2.1+t) b c,headMove (routeRow j c) (routeRow j (!c)) blank t s.2)

omit [Fintype Y] in
theorem switch_group (j : Fin m) (blank : Y) (b : Bool) (u v : ℤ)
    (s : Bool × ℤ × (Fin m → Y) × (Fin m → Y)) :
    switchMove j blank b v (switchMove j blank b u s) = switchMove j blank b (u+v) s ∧
    switchMove j blank b (-u) (switchMove j blank b u s) = s := by
  have move (p q : (Fin m → Y) → Fin m → Y) :
      (headMove p q blank u s.2).1 = s.2.1 + u := rfl
  simp only [switchMove,move,selector_cancel,add_assoc,(head_group _ _ _ u v _).1,
    (head_group _ _ _ u v _).2,add_neg_cancel,add_zero,Prod.mk.eta,and_self]

omit [Fintype Y] in
theorem switch_memory (j : Fin m) (blank : Y) (b b' : Bool) (t : ℤ)
    (s : Bool × ℤ × (Fin m → Y) × (Fin m → Y))
    (start : s.2.1 ≠ 0) (stop : s.2.1 + t ≠ 0) :
    switchMove j blank b t s = switchMove j blank b' t s ∧
      (switchMove j blank b t s).1 = s.1 := by
  simp [switchMove,selector,start,stop]

def scanLabel (j : Fin m) (blank : Y) (t : ℤ) (a : Bool × (Fin m → Y)) :=
  (a.1,headWord (routeRow j a.1) (routeRow j (!a.1)) blank t a.2)

omit [Fintype Y] in
theorem switch_record (j : Fin m) (blank : Y) (b : Bool) (w : Fin m → Y)
    {t : ℤ} (ne : t ≠ 0) :
    switchMove j blank b t (false,0,w,fun _ => blank) =
      (b,t,w,(scanLabel j blank t (b,w)).2) := by
  have e : headSwap (routeRow j b) (routeRow j (!b)) blank 0 w (fun _ => blank) =
      fun _ => blank := by
    funext i
    simp [headSwap,headWord,show ¬ (i.val : ℤ) < 0 by omega]
  simp [switchMove,selector,ne,headMove,e,scanLabel]
  funext i
  simp [headSwap]

omit [DecidableEq X] in
theorem tagged_entropy {Tag : Type} [Fintype Tag] [DecidableEq Tag] (coin : ProbDist Tag) (p : ProbDist X) (f : Tag → X → Y) :
    shannonEntropy (pushDist (fun a : Tag × X => (a.1,f a.1 a.2)) (coin.prod p)) =
      shannonEntropy coin + ∑ b, coin.prob b * shannonEntropy (pushDist (f b) p) := by
  let J := pushDist (fun a : Tag × X => (a.1,f a.1 a.2)) (coin.prod p)
  have first : fstDist J = coin := by
    unfold fstDist J
    rw [pushDist_pushDist]
    exact fstDist_prod coin p
  have split (b : Tag) (y : Y) :
      J.prob (b,y) = (fstDist J).prob b * (pushDist (f b) p).prob y := by
    rw [first]
    unfold J
    rw [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_eq_single b]
    · simp [ProbDist.prod,pushDist_prob,Finset.sum_filter,Finset.mul_sum]
    · intro a _ ne
      simp [ne]
    · simp
  change shannonEntropy J = _
  rw [RegistrationCore.shannonEntropy_eq_add_condEntropy,
    condEntropy_eq_sum_of_cond J (fun b => pushDist (f b) p) split,first]


def switchLabel (j : Fin m) (blank : Y) (t : ℤ) (a : Bool × (Fin m → Y)) :=
  let s := switchMove j blank a.1 t (false,0,a.2,fun _ => blank)
  (s.1,s.2.2.2)

def switchEntropy (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y) (t : ℤ) :=
  vonNeumannEntropy (pinchDensity (switchLabel j blank t)
    (sqrtState (coin.prod (independentCopies m law))))

theorem switch_split (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y)
    {t : ℤ} (ne : t ≠ 0) :
    let src := independentCopies m law
    let H := headEntropy id (fun w : Fin m → Y => fun _ : Fin m => w j) blank src
    switchEntropy j blank coin law t =
      shannonEntropy coin + coin.prob true * H t + coin.prob false * H (-t) := by
  intro src H
  have lab : switchLabel j blank t = scanLabel j blank t := by
    funext a
    simp only [switchLabel,switch_record j blank a.1 a.2 ne]
    rfl
  rw [switchEntropy,lab,retained_entropy]
  unfold scanLabel
  rw [tagged_entropy coin src
    (fun b => headWord (routeRow j b) (routeRow j (!b)) blank t),Fintype.sum_bool]
  unfold H
  rw [head_mirror]
  simp only [headEntropy,retained_entropy]
  rw [← add_assoc]
  rfl

theorem switch_arrow (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y)
    {t : ℕ} (ht : 0 < t) (hm : t ≤ m) :
    switchEntropy j blank coin law t - switchEntropy j blank coin law (-t) =
      (coin.prob true - coin.prob false) * ((t : ℝ) - 1) * shannonEntropy law := by
  have ne : (t : ℤ) ≠ 0 := by omega
  obtain ⟨a,b⟩ := head_growth law blank j ht hm
  rw [switch_split j blank coin law ne,switch_split j blank coin law (neg_ne_zero.mpr ne)]
  rw [neg_neg,a,b]
  ring


theorem switch_balance (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y)
    {t : ℕ} (ht : 1 < t) (hm : t ≤ m) (active : 0 < shannonEntropy law) :
    switchEntropy j blank coin law t = switchEntropy j blank coin law (-t) ↔
      coin.prob true = coin.prob false := by
  have pos : 0 < (t : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast ht)
  rw [← sub_eq_zero,switch_arrow j blank coin law (by omega) hm]
  simp [active.ne',pos.ne',sub_eq_zero]

def switchCost (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y) (t : ℤ) :=
  bath.kT * (shannonEntropy (coin.prod (independentCopies m law)) -
    switchEntropy j blank coin law t)

theorem switch_clear (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y)
    (t : ℤ) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (coin.prod (independentCopies m law)) id
      (switchLabel j blank t) (false,fun _ => blank) Q ↔
      switchCost bath j blank coin law t ≤ Q := by
  have inj : Function.Injective (fun i => (id i,switchLabel j blank t i)) :=
    fun _ _ e => congrArg Prod.fst e
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
    switchCost,switchEntropy,retained_entropy]

theorem switch_price (j : Fin m) (blank : Y) (coin : ProbDist Bool) (law : ProbDist Y)
    {t : ℕ} (ht : 0 < t) (hm : t ≤ m) :
    switchCost bath j blank coin law (-t) - switchCost bath j blank coin law t =
      bath.kT * ((coin.prob true - coin.prob false) * ((t : ℝ) - 1) * shannonEntropy law) := by
  rw [← switch_arrow j blank coin law ht hm,switchCost,switchCost]
  ring


/-- Wire the excited outcome to the positive branch. -/
def wire (p : ProbDist (Fin 2)) : ProbDist Bool where
  prob b := if b then p.prob 1 else p.prob 0
  nonneg b := by split <;> apply p.nonneg
  sum_eq_one := by
    simpa [Fintype.sum_bool,Fin.sum_univ_two,add_comm] using p.sum_eq_one

def priceReading (blank : Y) (law : ProbDist Y) (p : ProbDist (Fin 2)) :=
  (1 + (switchCost bath (0 : Fin 2) blank (wire p) law (-2) -
    switchCost bath (0 : Fin 2) blank (wire p) law 2) /
      (bath.kT * shannonEntropy law)) / 2

theorem price_population (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (p : ProbDist (Fin 2)) :
    priceReading bath blank law p = p.prob 1 := by
  have e := switch_price bath (0 : Fin 2) blank (wire p) law
    (show 0 < (2 : ℕ) by decide) le_rfl
  norm_num at e
  have h := p.sum_eq_one
  rw [Fin.sum_univ_two] at h
  rw [priceReading,e]
  simp only [wire,ite_true,Bool.false_eq_true,ite_false]
  field_simp [active.ne',bath.kT_pos.ne']
  nlinarith [congrArg (fun z => z * (bath.kT * shannonEntropy law)) h]

variable (D : ArrayData d n)

def scanPop (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ)
    (l : ℕ) (u : Fin d → ℝ) (t : ℝ) (i : Fin n) :=
  priceReading bath blank law
    (label (initial i) (D.valid i).1 (extra i + 2) l (t * (D.row i ⬝ᵥ u)))

theorem scan_population (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (extra : Fin n → ℕ) (l : ℕ) (u : Fin d → ℝ) (t : ℝ) (i : Fin n) :
    scanPop initial bath D blank law extra l u t i =
      (observed (initial i) (D.valid i).1 l (t * (D.row i ⬝ᵥ u))).prob 1 := by
  rw [scanPop,price_population bath blank law active,label,(moved_state _).2]
  simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
  exact congrArg Complex.re (sign_diag (D.valid i).1 (extra i + 2)
    (unitaryConj (rotate (t * (D.row i ⬝ᵥ u)))
      (classicalState (pair (initial i) (D.valid i).1 l)).mat) 1)

def scanFlux (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := scanPop initial bath D blank law extra (depth t) u
  ∑ i, D.ħ * D.ω i * ((p t i - p 0 i) / t^2)

def scanHeat (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := scanPop initial bath D blank law extra (depth t) u
  ∑ i, (bath.kT * Real.binEntropy (p t i) - bath.kT * Real.binEntropy (p 0 i)) / t^2

theorem scan_exact (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (extra : Fin n → ℕ) (depth : ℝ → ℕ) (u : Fin d → ℝ) :
    scanFlux initial bath D blank law extra depth u = ContactField.heat D initial depth u ∧
    scanHeat initial bath D blank law extra depth u = excessSignal D initial bath depth u := by
  constructor <;> funext t
  · simp [scanFlux,scan_population initial bath D blank law active,ContactField.heat,
      ContactField.born,pop]
  simp [scanHeat,scan_population initial bath D blank law active,excessSignal,threshold,
    contact_load,ContactField.born]


theorem switch_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => scanHeat (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t -
        scanFlux (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => scanFlux (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => scanHeat (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [(scan_exact _ _ _ blank law active _ _ _).1,
    (scan_exact _ _ _ blank law active _ _ _).2] at test flux ⊢
  exact running_field hd F design start long seed deep bath temp test flux


theorem oscillator_bias (P : LadderState ℕ) {q : ℝ} (hq : 0 < q)
    (l : ℕ) (x : ℝ) :
    let coin := wire (observed P hq l x)
    coin.prob true - coin.prob false =
      (2 * last P hq l - 1) * Real.cos (2*x) := by
  intro coin
  have h := (observed P hq l x).sum_eq_one
  rw [Fin.sum_univ_two] at h
  change (observed P hq l x).prob 1 - (observed P hq l x).prob 0 = _
  rw [show (observed P hq l x).prob 0 = 1 - (observed P hq l x).prob 1 by linarith,
    ContactField.born,pop,Real.cos_two_mul']
  nlinarith [congrArg (fun z => z * (2 * last P hq l - 1)) (Real.sin_sq_add_cos_sq x)]

theorem oscillator_arrow (P : LadderState ℕ) {q : ℝ} (hq : 0 < q)
    (l : ℕ) (x : ℝ) (j : Fin m) (blank : Y) (law : ProbDist Y)
    {t : ℕ} (ht : 0 < t) (hm : t ≤ m) :
    let coin := wire (observed P hq l x)
    switchEntropy j blank coin law t - switchEntropy j blank coin law (-t) =
      (2 * last P hq l - 1) * Real.cos (2*x) * ((t : ℝ) - 1) * shannonEntropy law := by
  intro coin
  rw [switch_arrow j blank coin law ht hm,oscillator_bias]


open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classical_entropy)

def recordJoint (L : X → Y) (blank : Y) (ρ : DensityMatrix X) :=
  unitaryConjDensity (measurementUnitary_isUnitary L blank).2 (initialJointDensity ρ blank)

theorem record_marginal (L : X → Y) (blank : Y) (ρ : DensityMatrix X) :
    margM (recordJoint L blank ρ) = classicalState (pushDist L (diagDist ρ)) := by
  apply DensityMatrix.ext
  change partialTraceLeft (measurementDilation L blank ρ.mat) = _
  rw [partialTraceLeft_measurementDilation,← blockDist_eq_pushDist]
  ext i j
  simp only [classicalState,Matrix.diagonal_apply,blockDist_prob_ofReal]

theorem record_product (ρ : DensityMatrix X) (τ : DensityMatrix Y) :
    diagDist (kronDensity ρ τ) = (diagDist ρ).prod (diagDist τ) := by
  ext ⟨i,j⟩
  simp [diagDist,kronDensity,ProbDist.prod,Complex.mul_re,(ρ.diag_nonneg_re i).2]

omit [DecidableEq X] in
theorem record_control (p : ProbDist X) (q : ProbDist Y) (branch : X → Bool) :
    pushDist (fun a : X × Y => (branch a.1,a.2)) (p.prod q) = (pushDist branch p).prod q := by
  ext ⟨b,y⟩
  simp only [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,ProbDist.prod,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : branch i = b <;> simp [e]

def controllerJoint (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (t : ℤ) :=
  recordJoint (switchLabel j blank t ∘ fun a : X × (Fin m → Y) => (branch a.1,a.2))
    (false,fun _ => blank) (kronDensity ρ (sqrtState (independentCopies m law)))

def controllerH (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (t : ℤ) :=
  vonNeumannEntropy (margM (controllerJoint ρ branch j blank law t))

theorem controller_entropy (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (t : ℤ) :
    controllerH ρ branch j blank law t =
      switchEntropy j blank (pushDist branch (diagDist ρ)) law t := by
  rw [controllerH,controllerJoint,record_marginal,classical_entropy,record_product,diagDist_sqrtState,
    ← pushDist_pushDist,record_control,switchEntropy,retained_entropy]

def excited (i : Fin 2) : Bool := decide (i = 1)

theorem gate_control (ρ : DensityMatrix (X × Fin 2)) :
    pushDist (fun a => excited a.2) (diagDist ρ) = wire (diagDist (margM ρ)) := by
  ext b
  cases b <;> simp [wire,diagDist,margM,partialTraceLeft_apply,Complex.re_sum,pushDist,
    Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_two,excited]


/-- Keep the full feedback output, including the oscillator auxiliaries,
as a quantum control. No distribution is extracted between the gates. -/
def gateRecord (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (j : Fin m) (blank : Y) (law : ProbDist Y) (t : ℤ) :=
  controllerH (move (writeBit (signJoint P hq k l x)))
    (fun a => excited a.2) j blank law t

theorem gate_record_entropy (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (j : Fin m) (blank : Y) (law : ProbDist Y) (t : ℤ) :
    gateRecord P hq k l x j blank law t =
      switchEntropy j blank (wire (label P hq k l x)) law t := by
  rw [gateRecord,controller_entropy,gate_control]
  rfl

def gatePopulation (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :=
  let H := fun t => gateRecord P hq k l x (0 : Fin 2) blank law t
  (1 + (H 2 - H (-2)) / shannonEntropy law) / 2

theorem gate_population (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :
    gatePopulation P hq k l x blank law = priceReading bath blank law (label P hq k l x) := by
  have eq := switch_price bath (0 : Fin 2) blank (wire (label P hq k l x)) law
    (show 0 < (2 : ℕ) by decide) le_rfl
  rw [← switch_arrow (0 : Fin 2) blank (wire (label P hq k l x)) law (show 0 < (2 : ℕ) by decide) le_rfl] at eq
  norm_num at eq
  unfold gatePopulation priceReading
  simp only [gate_record_entropy,eq,mul_div_mul_left _ _ bath.kT_pos.ne']

def quantumPop (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ)
    (l : ℕ) (u : Fin d → ℝ) (t : ℝ) (i : Fin n) :=
  gatePopulation (initial i) (D.valid i).1 (extra i + 2) l (t * (D.row i ⬝ᵥ u)) blank law

def quantumFlux (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := quantumPop initial D blank law extra (depth t) u
  ∑ i, D.ħ * D.ω i * ((p t i - p 0 i) / t^2)

def quantumHeat (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := quantumPop initial D blank law extra (depth t) u
  ∑ i, (bath.kT * Real.binEntropy (p t i) - bath.kT * Real.binEntropy (p 0 i)) / t^2

theorem quantum_readings (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ)
    (depth : ℝ → ℕ) (u : Fin d → ℝ) :
    quantumFlux initial D blank law extra depth u = scanFlux initial bath D blank law extra depth u ∧
    quantumHeat initial bath D blank law extra depth u = scanHeat initial bath D blank law extra depth u := by
  constructor <;> funext t <;> simp only [quantumFlux,quantumHeat,quantumPop,gate_population bath,scanHeat,scanFlux,scanPop]


theorem controller_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => quantumHeat (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t -
        quantumFlux (seed x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => quantumFlux (seed x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => quantumHeat (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have e (x : M) (u : Fin d → ℝ) (t : ℝ) := quantum_readings (seed x) (bath x)
    (running (design x) (start x) (steps t)) blank law (design x).extra depth u
  simp only [(e _ _ _).1,(e _ _ _).2] at test flux ⊢
  exact switch_field hd F blank law active design start long seed deep bath temp test flux


variable {r : ℕ} [NeZero r]

/-- At each step undo the old label and write the next. The clock
and both swaps are inside one fixed permutation. -/
def tickPerm (L : ZMod r → X → Y) (blank : Y) : Equiv.Perm ((X × Y) × ZMod r) where
  toFun s := ((s.1.1,Equiv.swap blank (L (s.2+1) s.1.1)
    (Equiv.swap blank (L s.2 s.1.1) s.1.2)),s.2+1)
  invFun s := ((s.1.1,Equiv.swap blank (L (s.2-1) s.1.1)
    (Equiv.swap blank (L s.2 s.1.1) s.1.2)),s.2-1)
  left_inv s := by simp
  right_inv s := by simp

theorem perm_entry (e : Equiv.Perm X) (R : Matrix X X ℂ) (i j : X) :
    unitaryConj (basisMove e) R (e i) (e j) = R i j := by
  simp [unitaryConj,basisMove,Matrix.mul_apply]

def tickState (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X) (z : ZMod r) :=
  initialJointDensity (recordJoint (L z) blank ρ) z

theorem tick_entry (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X)
    (z : ZMod r) (s t : (X × Y) × ZMod r) :
    (tickState L blank ρ z).mat s t =
      if s.2 = z ∧ t.2 = z ∧ s.1.2 = L z s.1.1 ∧ t.1.2 = L z t.1.1
      then ρ.mat s.1.1 t.1.1 else 0 := by
  change (measurementDilation (L z) blank ρ.mat ⊗ₖ Matrix.single z z (1 : ℂ)) s t = _
  rw [Matrix.kroneckerMap_apply,Matrix.single_apply]
  rcases s with ⟨⟨i,a⟩,u⟩
  rcases t with ⟨⟨j,b⟩,v⟩
  simp only [measurementDilation_apply]
  split_ifs <;> simp only [mul_zero,mul_one] <;> grind

def tickChannel (L : ZMod r → X → Y) (blank : Y) :=
  unitaryConjDensity (basis_unitary (tickPerm L blank).injective)

theorem tick_next (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X) (z : ZMod r) :
    tickChannel L blank (tickState L blank ρ z) = tickState L blank ρ (z+1) := by
  have swap (a b y : Y) : Equiv.swap blank b (Equiv.swap blank a y) = b ↔ y = a := by
    have h := (Equiv.swap blank b).injective.eq_iff (a := Equiv.swap blank a y) (b := blank)
    have g := (Equiv.swap blank a).injective.eq_iff (a := y) (b := a)
    rw [Equiv.swap_apply_left] at h
    rw [Equiv.swap_apply_right] at g
    exact h.trans g
  apply DensityMatrix.ext
  ext s t
  obtain ⟨s,rfl⟩ := (tickPerm L blank).surjective s
  obtain ⟨t,rfl⟩ := (tickPerm L blank).surjective t
  unfold tickChannel unitaryConjDensity
  dsimp only
  rw [perm_entry,tick_entry,tick_entry]
  by_cases a : s.2 = z
  · by_cases b : t.2 = z
    · simp [tickPerm,a,b,swap]
    simp [tickPerm,b]
  simp [tickPerm,a]

theorem tick_run (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X) (n : ℕ) :
    (tickChannel L blank)^[n] (tickState L blank ρ 0) = tickState L blank ρ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,tick_next,Nat.cast_succ]

theorem tick_return (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X) :
    (tickChannel L blank)^[r] (tickState L blank ρ 0) = tickState L blank ρ 0 := by
  rw [tick_run,ZMod.natCast_self]


theorem tick_blank (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X)
    (start : ∀ i, L 0 i = blank) :
    tickState L blank ρ 0 = initialJointDensity (initialJointDensity ρ blank) 0 := by
  unfold tickState
  congr 1
  apply DensityMatrix.ext
  ext ⟨i,a⟩ ⟨j,b⟩
  change measurementDilation _ _ _ _ _ = initialJointState _ _ _ _
  rw [measurementDilation_apply,start,start]
  simp [initialJointState,Matrix.single_apply,eq_comm]

theorem tick_read (L : ZMod r → X → Y) (blank : Y) (ρ : DensityMatrix X) (n : ℕ) :
    margL ((tickChannel L blank)^[n] (tickState L blank ρ 0)) = recordJoint (L n) blank ρ := by
  rw [tick_run]
  apply DensityMatrix.ext
  ext i j
  change MeasurementAsErasure.partialTraceRight (initialJointState _ _) i j = _
  simp [partialTraceRight_apply,initialJointState,Matrix.single_apply]

def dial (z : ZMod 5) : ℤ := if z.val ≤ 2 then z.val else (z.val : ℤ) - 5

def orbitLabel (branch : X → Bool) (j : Fin m) (blank : Y) (z : ZMod 5) :=
  switchLabel j blank (dial z) ∘ fun a : X × (Fin m → Y) => (branch a.1,a.2)

omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem orbit_blank (branch : X → Bool) (j : Fin m) (blank : Y)
    (s : X × (Fin m → Y)) :
    orbitLabel branch j blank 0 s = (false,fun _ => blank) := by
  have z : dial 0 = 0 := by decide
  simp [orbitLabel,z,switchLabel,switchMove,headMove,head_cancel _ _ _ _ _ _,selector_cancel]

def clockRecord (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :=
  let L := orbitLabel branch j blank
  let R := kronDensity ρ (sqrtState (independentCopies m law))
  let b := (false,fun _ : Fin m => blank)
  (tickChannel L b)^[n] (initialJointDensity (initialJointDensity R b) (0 : ZMod 5))

theorem clock_joint (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :
    margL (clockRecord ρ branch j blank law n) =
      controllerJoint ρ branch j blank law (dial n) := by
  unfold clockRecord
  dsimp only
  rw [← tick_blank _ _ _ (orbit_blank branch j blank),tick_read]
  rfl

theorem clock_reset (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) :
    clockRecord ρ branch j blank law 5 = clockRecord ρ branch j blank law 0 := by
  unfold clockRecord
  dsimp only
  rw [← tick_blank _ _ _ (orbit_blank branch j blank),tick_return,Function.iterate_zero_apply]


def clockH (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :=
  vonNeumannEntropy (margM (margL (clockRecord ρ branch j blank law n)))

theorem clock_entropy (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :
    clockH ρ branch j blank law n = controllerH ρ branch j blank law (dial n) := by
  rw [clockH,clock_joint,controllerH]

def orbitPop (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :=
  let H := clockH (move (writeBit (signJoint P hq k l x)))
    (fun a => excited a.2) (0 : Fin 2) blank law
  (1 + (H 2 - H 3) / shannonEntropy law) / 2

theorem orbit_population (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :
    orbitPop P hq k l x blank law = gatePopulation P hq k l x blank law := by
  unfold orbitPop gatePopulation gateRecord
  simp only [clock_entropy,show dial (↑(2 : ℕ)) = 2 by decide,
    show dial (↑(3 : ℕ)) = -2 by decide]

theorem orbit_reading (B₀ : ThermalBath) (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (extra : Fin n → ℕ) (l : ℕ) (u : Fin d → ℝ) (t : ℝ) (i : Fin n) :
    orbitPop (initial i) (D.valid i).1 (extra i + 2) l (t * (D.row i ⬝ᵥ u)) blank law =
      (observed (initial i) (D.valid i).1 l (t * (D.row i ⬝ᵥ u))).prob 1 := by
  rw [orbit_population,gate_population (B₀)]
  exact scan_population initial B₀ D blank law active extra l u t i


def orbitResponses (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := fun b i => orbitPop (initial i) (D.valid i).1 (extra i + 2) (depth t)
    (b * (D.row i ⬝ᵥ u)) blank law
  (∑ i, D.ħ * D.ω i * ((p t i - p 0 i) / t^2),
   ∑ i, (bath.kT * Real.binEntropy (p t i) - bath.kT * Real.binEntropy (p 0 i)) / t^2)

theorem orbit_responses (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :
    orbitResponses initial bath D blank law extra depth u t =
      (quantumFlux initial D blank law extra depth u t, quantumHeat initial bath D blank law extra depth u t) := by
  simp only [orbitResponses,orbit_population,quantumFlux,quantumHeat,quantumPop]

theorem orbit_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (orbitResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t).2 -
        (orbitResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t).1) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (orbitResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t).1)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (orbitResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t).2)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [orbit_responses] at test flux ⊢
  exact controller_field hd F blank law active design start long seed deep bath temp test flux


/-- The scan advances or retreats by one slot, including at the turns. -/
def sweep (z : ZMod 8) : ℤ :=
  if z.val ≤ 2 then z.val else if z.val ≤ 6 then 4 - (z.val : ℤ) else -1

theorem sweep_step (z : ZMod 8) :
    sweep (z+1) = sweep z + 1 ∨ sweep z = sweep (z+1) + 1 := by
  revert z
  decide

def slide (j : Fin m) (blank : Y) (b : Bool) (w : Fin m → Y) (u v : ℤ)
    (a : Bool × (Fin m → Y)) :=
  let s := switchMove j blank b (v-u) (a.1,u,w,a.2)
  (s.1,s.2.2.2)

omit [Fintype Y] in
theorem slide_chain (j : Fin m) (blank : Y) (b : Bool) (w : Fin m → Y) (u v k : ℤ)
    (a : Bool × (Fin m → Y)) :
    slide j blank b w v k (slide j blank b w u v a) = slide j blank b w u k a := by
  let s := (a.1,u,w,a.2)
  let f := switchMove j blank b (v-u) s
  have e : (f.1,v,w,f.2.2.2) = f := by
    simp [f,s,switchMove,headMove]
  have h := (switch_group j blank b (v-u) (k-v) s).1
  rw [show v-u+(k-v) = k-u by ring] at h
  let read := fun p : Bool × ℤ × (Fin m → Y) × (Fin m → Y) => (p.1,p.2.2.2)
  change read (switchMove j blank b (k-v) (f.1,v,w,f.2.2.2)) = _
  rw [e]
  exact congrArg read h

omit [Fintype Y] in
theorem slide_inverse (j : Fin m) (blank : Y) (b : Bool) (w : Fin m → Y) (u v : ℤ)
    (a : Bool × (Fin m → Y)) :
    slide j blank b w v u (slide j blank b w u v a) = a := by
  rw [slide_chain]
  simp [slide,switchMove,headMove,head_cancel _ _ _ _ _ _,selector_cancel]

omit [Fintype Y] in
theorem slide_stored (j : Fin m) (blank : Y) (b b' : Bool) (w : Fin m → Y) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (a : Bool × (Fin m → Y)) :
    slide j blank b w u v a = slide j blank b' w u v a ∧
      (slide j blank b w u v a).1 = a.1 := by
  have h := switch_memory j blank b b' (v-u) (a.1,u,w,a.2) hu (by simpa using hv)
  exact ⟨congrArg (fun p => (p.1,p.2.2.2)) h.1,h.2⟩

omit [Fintype Y] in
theorem slide_slot (j : Fin m) (blank : Y) (b : Bool) (w : Fin m → Y) (z : ZMod 8)
    (a : Bool × (Fin m → Y)) (i : Fin m)
    (away : min (sweep z) (sweep (z+1)) ≠ i.val)
    (back : min (sweep z) (sweep (z+1)) ≠ -(i.val : ℤ)-1) :
    (slide j blank b w (sweep z) (sweep (z+1)) a).2 i = a.2 i := by
  have f (u : ℤ) (x : Bool × (Fin m → Y)) (h : u ≠ i.val) (g : u ≠ -(i.val : ℤ)-1) :
      (slide j blank b w u (u+1) x).2 i = x.2 i := by
    unfold slide
    rw [add_sub_cancel_left]
    exact head_local _ _ blank (u,w,x.2) i h g
  rcases sweep_step z with e|e
  · rw [e]
    exact f _ _ (by omega) (by omega)
  have p := f (sweep (z+1)) (slide j blank b w (sweep z) (sweep (z+1)) a)
    (by omega) (by omega)
  rw [← e,slide_inverse] at p
  exact p.symm


def edgePerm (f : ZMod r → X → Equiv.Perm Y) : Equiv.Perm ((X × Y) × ZMod r) where
  toFun s := ((s.1.1,f s.2 s.1.1 s.1.2),s.2+1)
  invFun s := ((s.1.1,(f (s.2-1) s.1.1).symm s.1.2),s.2-1)
  left_inv s := by simp
  right_inv s := by simp

def edgeChannel (f : ZMod r → X → Equiv.Perm Y) :=
  unitaryConjDensity (basis_unitary (edgePerm f).injective)

theorem edge_run (f : ZMod r → X → Equiv.Perm Y) (L : ZMod r → X → Y)
    (blank : Y) (ρ : DensityMatrix X) (start : ∀ i, L 0 i = blank)
    (step : ∀ z i, f z i (L z i) = L (z+1) i) (n : ℕ) :
    (edgeChannel f)^[n] (initialJointDensity (initialJointDensity ρ blank) (0 : ZMod r)) =
      tickState L blank ρ n := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,Nat.cast_zero,tick_blank L blank ρ start]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ]
    have eq (z : ZMod r) (i : X) (a : Y) : f z i a = L (z+1) i ↔ a = L z i := by
      rw [← step,(f z i).injective.eq_iff]
    apply DensityMatrix.ext
    ext s t
    obtain ⟨s,rfl⟩ := (edgePerm f).surjective s
    obtain ⟨t,rfl⟩ := (edgePerm f).surjective t
    unfold edgeChannel unitaryConjDensity
    dsimp only
    rw [perm_entry,tick_entry,tick_entry]
    by_cases a : s.2 = n
    · by_cases b : t.2 = n
      · simp [edgePerm,a,b,eq]
      simp [edgePerm,b]
    simp [edgePerm,a]

def sweepEdge (branch : X → Bool) (j : Fin m) (blank : Y) (z : ZMod 8)
    (a : X × (Fin m → Y)) : Equiv.Perm (Bool × (Fin m → Y)) where
  toFun := slide j blank (branch a.1) a.2 (sweep z) (sweep (z+1))
  invFun := slide j blank (branch a.1) a.2 (sweep (z+1)) (sweep z)
  left_inv := slide_inverse _ _ _ _ _ _
  right_inv := slide_inverse _ _ _ _ _ _

def sweepLabel (branch : X → Bool) (j : Fin m) (blank : Y) (z : ZMod 8)
    (a : X × (Fin m → Y)) := switchLabel j blank (sweep z) (branch a.1,a.2)

def sweepRecord (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :=
  let R := kronDensity ρ (sqrtState (independentCopies m law))
  let b := (false,fun _ : Fin m => blank)
  (edgeChannel (sweepEdge branch j blank))^[n]
    (initialJointDensity (initialJointDensity R b) (0 : ZMod 8))

theorem sweep_run (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :
    sweepRecord ρ branch j blank law n =
      tickState (sweepLabel branch j blank) (false,fun _ => blank)
        (kronDensity ρ (sqrtState (independentCopies m law))) n := by
  apply edge_run
  · intro a
    unfold sweepLabel
    rw [show sweep 0 = dial 0 by decide]
    exact orbit_blank branch j blank a
  intro z a
  have lab (v : ℤ) : switchLabel j blank v (branch a.1,a.2) =
      slide j blank (branch a.1) a.2 0 v (false,fun _ => blank) := by
    simp [slide,switchLabel]
  simp only [sweepLabel,lab,sweepEdge,Equiv.coe_fn_mk,slide_chain]


theorem sweep_joint (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :
    margL (sweepRecord ρ branch j blank law n) =
      controllerJoint ρ branch j blank law (sweep n) := by
  rw [sweep_run,← tick_run,tick_read]
  rfl

theorem sweep_reset (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) :
    sweepRecord ρ branch j blank law 8 = sweepRecord ρ branch j blank law 0 := by
  rw [sweep_run,sweep_run,ZMod.natCast_self,Nat.cast_zero]

omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem sweep_memory (branch other : X → Bool) (j : Fin m) (blank : Y) (z : ZMod 8)
    (s : X × (Fin m → Y)) (a : Bool × (Fin m → Y))
    (start : sweep z ≠ 0) (stop : sweep (z+1) ≠ 0) :
    sweepEdge branch j blank z s a = sweepEdge other j blank z s a ∧
      (sweepEdge branch j blank z s a).1 = a.1 :=
  slide_stored j blank _ _ _ start stop a

def sweepH (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (n : ℕ) :=
  vonNeumannEntropy (margM (margL (sweepRecord ρ branch j blank law n)))

theorem sweep_pair (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) :
    sweepH ρ branch j blank law 2 = clockH ρ branch j blank law 2 ∧
    sweepH ρ branch j blank law 6 = clockH ρ branch j blank law 3 := by
  simp only [sweepH,clockH,sweep_joint,clock_joint,
    show sweep (↑(2 : ℕ)) = dial (↑(2 : ℕ)) by decide,
    show sweep (↑(6 : ℕ)) = dial (↑(3 : ℕ)) by decide,and_self]

def sweepPop (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :=
  let H := sweepH (move (writeBit (signJoint P hq k l x)))
    (fun a => excited a.2) (0 : Fin 2) blank law
  (1 + (H 2 - H 6) / shannonEntropy law) / 2

theorem sweep_population (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :
    sweepPop P hq k l x blank law = orbitPop P hq k l x blank law := by
  unfold sweepPop orbitPop
  simp only [(sweep_pair _ _ _ _ _).1,(sweep_pair _ _ _ _ _).2]


def sweepResponses (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :=
  let p := fun b i => sweepPop (initial i) (D.valid i).1 (extra i + 2) (depth t)
    (b * (D.row i ⬝ᵥ u)) blank law
  (∑ i, D.ħ * D.ω i * ((p t i - p 0 i) / t^2),
   ∑ i, (bath.kT * Real.binEntropy (p t i) - bath.kT * Real.binEntropy (p 0 i)) / t^2)


theorem sweep_responses (blank : Y) (law : ProbDist Y) (extra : Fin n → ℕ) (depth : ℝ → ℕ)
    (u : Fin d → ℝ) (t : ℝ) :
    sweepResponses initial bath D blank law extra depth u t =
      orbitResponses initial bath D blank law extra depth u t := by
  simp only [sweepResponses,orbitResponses,sweep_population]

theorem sweep_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (blank : Y) (law : ProbDist Y) (active : 0 < shannonEntropy law)
    (design : M → Design d n) (start : M → Fin n → ℝ)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (sweepResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t).2 -
        (sweepResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth u t).1) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (sweepResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t).1)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (sweepResponses (seed x) (bath x) (running (design x) (start x) (steps t)) blank law (design x).extra depth k t).2)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [sweep_responses] at test flux ⊢
  exact orbit_field hd F blank law active design start long seed deep bath temp test flux


/- Intervene on the stored bit alone as the head crosses the second
slot. The two programs read different data from the same word. -/
omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem sweep_choice (branch : X → Bool) (x : X) (blank : Y)
    (w : Fin 2 → Y) (diff : w 0 ≠ w 1) :
    let read := fun b => (sweepEdge branch 0 blank 1 (x,w) (b,fun _ => blank)).2 1
    read true = w 1 ∧ read false = w 0 ∧ read true ≠ read false := by
  intro read
  have e (b : Bool) : read b = routeRow 0 b w 1 := by
    unfold read
    simp only [sweepEdge,Equiv.coe_fn_mk,show sweep 1 = 1 by decide,
      show sweep (1+1) = 2 by decide]
    simp [slide,switchMove,selector,headMove,headSwap,headWord]
  rw [e,e]
  exact ⟨rfl,rfl,Ne.symm diff⟩


variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Copy a function of the current pointer, leaving that copy outside
the controller for the rest of the run. -/
def retainTick (keep : Y → Z) (blank : Z) (σ : DensityMatrix ((X × Y) × ZMod r)) :=
  margL (recordJoint (fun a => keep a.1.2) blank σ)

theorem retain_state (L : ZMod r → X → Y) (b : Y) (ρ : DensityMatrix X)
    (keep : Y → Z) (blank : Z) (z : ZMod r) :
    retainTick keep blank (tickState L b ρ z) =
      tickState L b (pinchDensity (keep ∘ L z) ρ) z := by
  have eq (σ : DensityMatrix ((X × Y) × ZMod r)) :
      retainTick keep blank σ = pinchDensity (fun a => keep a.1.2) σ :=
    DensityMatrix.ext (partialTraceRight_measurementDilation _ blank σ.mat)
  rw [eq]
  apply DensityMatrix.ext
  ext s t
  rw [pinchDensity_mat,pinch_apply,tick_entry,tick_entry,pinchDensity_mat,pinch_apply]
  by_cases a : s.1.2 = L z s.1.1
  · by_cases c : t.1.2 = L z t.1.1
    · simp only [a,c,Function.comp_apply]
      split_ifs <;> rfl
    simp [c]
  simp [a]

theorem tick_pointer (L : ZMod r → X → Y) (b : Y) (ρ : DensityMatrix X) (z : ZMod r) :
    margM (margL (tickState L b ρ z)) = classicalState (pushDist (L z) (diagDist ρ)) := by
  have eq : margL (tickState L b ρ z) = recordJoint (L z) b ρ := by
    apply DensityMatrix.ext
    ext i j
    change MeasurementAsErasure.partialTraceRight (initialJointState _ _) i j = _
    simp [partialTraceRight_apply,initialJointState,Matrix.single_apply]
  rw [eq,record_marginal]

theorem retain_run (f : ZMod r → X → Equiv.Perm Y) (L : ZMod r → X → Y)
    (b : Y) (ρ : DensityMatrix X) (start : ∀ i, L 0 i = b)
    (step : ∀ z i, f z i (L z i) = L (z+1) i)
    (keep : Y → Z) (blank : Z) (n k : ℕ) :
    let U := edgeChannel f
    let σ := initialJointDensity (initialJointDensity ρ b) (0 : ZMod r)
    let after := U^[k] (retainTick keep blank (U^[n] σ))
    after = tickState L b (pinchDensity (keep ∘ L n) ρ) (↑(n+k) : ZMod r) ∧
    margM (margL after) = margM (margL (U^[n+k] σ)) := by
  intro U σ after
  have eq : after = tickState L b (pinchDensity (keep ∘ L n) ρ) (↑(n+k) : ZMod r) := by
    unfold after U σ
    rw [edge_run f L b ρ start step,retain_state,← edge_run f L b _ start step n,
      ← Function.iterate_add_apply,add_comm k,edge_run f L b _ start step]
  refine ⟨eq,?_⟩
  unfold U σ
  rw [eq,edge_run f L b ρ start step,tick_pointer,tick_pointer]
  have same : diagDist (pinchDensity (keep ∘ L n) ρ) = diagDist ρ := by
    ext i
    simp [diagDist,pinchDensity_mat,pinch_apply]
  rw [same]


def interrupted (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (keep : Bool × (Fin m → Y) → Z)
    (b : Z) (n k : ℕ) :=
  (edgeChannel (sweepEdge branch j blank))^[k]
    (retainTick keep b (sweepRecord ρ branch j blank law n))

theorem sweep_retained (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (keep : Bool × (Fin m → Y) → Z)
    (b : Z) (n k : ℕ) :
    let R := kronDensity ρ (sqrtState (independentCopies m law))
    let L := sweepLabel branch j blank
    let A := interrupted ρ branch j blank law keep b n k
    A = tickState L (false,fun _ => blank) (pinchDensity (keep ∘ L n) R) (↑(n+k) : ZMod 8) ∧
    margM (margL A) = margM (margL (sweepRecord ρ branch j blank law (n+k))) := by
  intro R L A
  have start (a) : L 0 a = (false,fun _ => blank) := by
    unfold L sweepLabel
    rw [show sweep 0 = dial 0 by decide]
    exact orbit_blank branch j blank a
  have step (z : ZMod 8) (a) : sweepEdge branch j blank z a (L z a) = L (z+1) a := by
    have lab (v : ℤ) : switchLabel j blank v (branch a.1,a.2) =
        slide j blank (branch a.1) a.2 0 v (false,fun _ => blank) := by
      simp [slide,switchLabel]
    simp only [L,sweepLabel,lab,sweepEdge,Equiv.coe_fn_mk,slide_chain]
  exact retain_run _ L _ R start step keep b n k

theorem retained_reset (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (keep : Bool × (Fin m → Y) → Z)
    (b : Z) {n : ℕ} (hn : n ≤ 8) :
    let R := kronDensity ρ (sqrtState (independentCopies m law))
    let K := keep ∘ sweepLabel branch j blank n
    let A := interrupted ρ branch j blank law keep b n (8-n)
    A = initialJointDensity (initialJointDensity (pinchDensity K R)
      (false,fun _ => blank)) (0 : ZMod 8) ∧
    (vonNeumannEntropy R < vonNeumannEntropy (pinchDensity K R) ↔
      ∃ i j, K i ≠ K j ∧ R.mat i j ≠ 0) := by
  intro R K A
  refine ⟨?_,vonNeumann_pinch_gt_iff _ _⟩
  unfold A
  rw [(sweep_retained ρ branch j blank law keep b n (8-n)).1,Nat.add_sub_of_le hn,
    ZMod.natCast_self,tick_blank]
  intro a
  unfold sweepLabel
  rw [show sweep 0 = dial 0 by decide]
  exact orbit_blank branch j blank a

def afterH (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (keep : Bool × (Fin m → Y) → Z)
    (b : Z) (n k : ℕ) :=
  vonNeumannEntropy (margM (margL (interrupted ρ branch j blank law keep b n k)))

theorem retained_pair (ρ : DensityMatrix X) (branch : X → Bool) (j : Fin m)
    (blank : Y) (law : ProbDist Y) (keep : Bool × (Fin m → Y) → Z)
    (b : Z) {n : ℕ} (hn : n ≤ 2) :
    afterH ρ branch j blank law keep b n (2-n) = sweepH ρ branch j blank law 2 ∧
    afterH ρ branch j blank law keep b n (6-n) = sweepH ρ branch j blank law 6 := by
  have h : n ≤ 6 := by omega
  simp only [afterH,sweepH,(sweep_retained ρ branch j blank law keep b n _).2,
    Nat.add_sub_of_le hn,Nat.add_sub_of_le h,and_self]


/- The first crossing writes the same datum on either branch. -/
omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem first_datum (branch : X → Bool) (blank : Y) (a : X × (Fin 2 → Y)) :
    (sweepLabel branch 0 blank 1 a).2 0 = a.2 0 := by
  unfold sweepLabel switchLabel
  rw [show sweep 1 = 1 by decide,switch_record _ _ _ _ (by decide : (1 : ℤ) ≠ 0)]
  cases h : branch a.1 <;> simp [scanLabel,headWord,routeRow]

theorem retained_gain (ρ : DensityMatrix X) (branch : X → Bool)
    (blank : Y) (law : ProbDist Y) :
    let R := kronDensity ρ (sqrtState (independentCopies 2 law))
    let K := fun a => (sweepLabel branch (0 : Fin 2) blank 1 a).2 0
    vonNeumannEntropy (pinchDensity K R) - vonNeumannEntropy R = shannonEntropy law := by
  intro R K
  let p := independentCopies 2 law
  let f := fun w : Fin 2 → Y => w 0
  have eq : pinchDensity K R = kronDensity ρ (pinchDensity f (sqrtState p)) := by
    apply DensityMatrix.ext
    ext a b
    simp only [pinchDensity_mat,pinch_apply,K,first_datum,R,kronDensity,Matrix.kroneckerMap_apply,
      f,p,mul_ite,mul_zero]
  rw [eq,entropy_kron,retained_entropy]
  unfold R
  rw [entropy_kron,vonNeumann_sqrtState,add_zero,add_sub_cancel_left]
  exact congrArg shannonEntropy (copy_marginals law (0 : Fin 2)).1

theorem hidden_gain (ρ : DensityMatrix X) (branch : X → Bool)
    (blank : Y) (law : ProbDist Y) :
    let R := kronDensity ρ (sqrtState (independentCopies 2 law))
    let keep := fun a : Bool × (Fin 2 → Y) => a.2 0
    let A := interrupted ρ branch 0 blank law keep blank 1
    (∀ k, margM (margL (A k)) = margM (margL (sweepRecord ρ branch 0 blank law (1+k)))) ∧
    ∃ δ : DensityMatrix (X × (Fin 2 → Y)),
      A 7 = initialJointDensity (initialJointDensity δ (false,fun _ : Fin 2 => blank)) (0 : ZMod 8) ∧
      vonNeumannEntropy δ - vonNeumannEntropy R = shannonEntropy law := by
  intro R keep A
  refine ⟨fun k => (sweep_retained ρ branch 0 blank law keep blank 1 k).2,
    pinchDensity (keep ∘ sweepLabel branch (0 : Fin 2) blank 1) R,?_,?_⟩
  · exact (retained_reset ρ branch 0 blank law keep blank (show 1 ≤ 8 by decide)).1
  · exact retained_gain ρ branch blank law


def copiedPop (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :=
  let H := afterH (move (writeBit (signJoint P hq k l x)))
    (fun a => excited a.2) (0 : Fin 2) blank law (fun a => a.2 0) blank 1
  (1 + (H 1 - H 5) / shannonEntropy law) / 2

theorem copied_population (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (blank : Y) (law : ProbDist Y) :
    copiedPop P hq k l x blank law = sweepPop P hq k l x blank law := by
  let ρ := move (writeBit (signJoint P hq k l x))
  have h := retained_pair ρ (fun a => excited a.2) (0 : Fin 2) blank law
    (fun a => a.2 0) blank (show 1 ≤ 2 by decide)
  norm_num at h
  unfold copiedPop sweepPop
  dsimp only
  rw [h.1,h.2]


/-- Expectation of the projector onto the prepared data word. -/
def returnScore (p : ProbDist X) (ρ : DensityMatrix X) :=
  ((sqrtState p).mat * ρ.mat).trace.re

theorem return_projector (p : ProbDist X) :
    (sqrtState p).mat.IsHermitian ∧ (sqrtState p).mat * (sqrtState p).mat = (sqrtState p).mat := by
  refine ⟨(sqrtState p).isHermitian,?_⟩
  ext i j
  simp only [Matrix.mul_apply,sqrtState,Matrix.vecMulVec_apply,Pi.star_apply]
  have e (k : X) : sqrtAmp p i * star (sqrtAmp p k) * (sqrtAmp p k * star (sqrtAmp p j)) =
      sqrtAmp p i * star (sqrtAmp p j) * (p.prob k : ℂ) := by
    rw [← sqrtAmp_mul_star]
    ring
  simp only [e,← Finset.mul_sum,← Complex.ofReal_sum,p.sum_eq_one,Complex.ofReal_one,mul_one]

theorem intact_score (p : ProbDist X) : returnScore p (sqrtState p) = 1 := by
  rw [returnScore,(return_projector p).2,(sqrtState p).trace_eq_one,Complex.one_re]

theorem return_collision (p : ProbDist X) (L : X → Y) :
    returnScore p (pinchDensity L (sqrtState p)) = ∑ y, (pushDist L p).prob y ^ 2 := by
  have e (i j : X) : (sqrtState p).mat i j * (sqrtState p).mat j i =
      (p.prob i : ℂ) * (p.prob j : ℂ) := by
    simp only [sqrtState,Matrix.vecMulVec_apply,Pi.star_apply]
    rw [← sqrtAmp_mul_star,← sqrtAmp_mul_star]
    ring
  rw [returnScore,Matrix.trace,Complex.re_sum]
  simp only [Matrix.diag_apply,Matrix.mul_apply,pinchDensity_mat,pinch_apply,mul_zero,
    e,Complex.re_sum,apply_ite,Complex.zero_re,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [sq]
  rw [sum_pushDist_mul L p (pushDist L p).prob]
  apply Finset.sum_congr rfl
  intro i _
  rw [pushDist_prob,Finset.sum_filter,Finset.mul_sum]
  simp [mul_ite]

theorem release_blank (ρ : DensityMatrix X) (y : Y) :
    margL (initialJointDensity ρ y) = ρ := by
  apply DensityMatrix.ext
  ext i j
  change MeasurementAsErasure.partialTraceRight (initialJointState _ _) i j = _
  simp [partialTraceRight_apply,initialJointState,Matrix.single_apply]

theorem copied_data (ρ : DensityMatrix X) (branch : X → Bool) (blank : Y) (law : ProbDist Y) :
    let A := interrupted ρ branch (0 : Fin 2) blank law (fun a => a.2 0) blank 1 7
    margM (margL (margL A)) =
      pinchDensity (fun w => w 0) (sqrtState (independentCopies 2 law)) := by
  intro A
  let p := independentCopies 2 law
  let f := fun w : Fin 2 → Y => w 0
  let keep := fun a : Bool × (Fin 2 → Y) => a.2 0
  have eq : pinchDensity (keep ∘ sweepLabel branch (0 : Fin 2) blank 1)
      (kronDensity ρ (sqrtState p)) = kronDensity ρ (pinchDensity f (sqrtState p)) := by
    apply DensityMatrix.ext
    ext a b
    simp only [pinchDensity_mat,pinch_apply,Function.comp_apply,keep,first_datum,
      kronDensity,Matrix.kroneckerMap_apply,f,mul_ite,mul_zero]
  have reset := (retained_reset ρ branch 0 blank law keep blank (show 1 ≤ 8 by decide)).1
  change A = _ at reset
  rw [reset,release_blank,release_blank]
  change margM (pinchDensity (keep ∘ sweepLabel branch (0 : Fin 2) blank 1)
    (kronDensity ρ (sqrtState p))) = _
  rw [eq]
  apply DensityMatrix.ext
  simp only [margM,kronDensity,partialTraceLeft_kron,ρ.trace_eq_one,one_smul]
  rfl


def dataScore (ρ : DensityMatrix X) (branch : X → Bool) (blank : Y) (law : ProbDist Y) :=
  let A := interrupted ρ branch (0 : Fin 2) blank law (fun a => a.2 0) blank 1 7
  returnScore (independentCopies 2 law) (margM (margL (margL A)))

theorem score_law (ρ : DensityMatrix X) (branch : X → Bool) (blank : Y) (law : ProbDist Y) :
    dataScore ρ branch blank law = ∑ y, law.prob y ^ 2 := by
  unfold dataScore
  dsimp only
  rw [copied_data,return_collision,(copy_marginals law (0 : Fin 2)).1]

theorem intact_data (ρ : DensityMatrix X) (branch : X → Bool) (blank : Y) (law : ProbDist Y) :
    let A := sweepRecord ρ branch (0 : Fin 2) blank law 8
    returnScore (independentCopies 2 law) (margM (margL (margL A))) = 1 := by
  intro A
  unfold A
  rw [sweep_reset]
  simp only [sweepRecord,Function.iterate_zero_apply,release_blank]
  have e : margM (kronDensity ρ (sqrtState (independentCopies 2 law))) =
      sqrtState (independentCopies 2 law) := by
    apply DensityMatrix.ext
    simp only [margM,kronDensity,partialTraceLeft_kron,ρ.trace_eq_one,one_smul]
  rw [e,intact_score]

open PairBalance.Supply.Counter.Update (words)

def thermalScore (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :=
  dataScore (move (writeBit (signJoint P hq k l x)))
    (fun a => excited a.2) (fun _ => false) (words hq k)

theorem thermal_score (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :
    thermalScore P hq k l x = collision q ^ k := by
  rw [thermalScore,score_law]
  simpa only [reservoir,ProbDist.prod,sq] using ties hq k

theorem score_dephasing (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :
    thermalScore P hq k l x = 1/2 ↔ ExactSign hq k := by
  rw [thermal_score,sign_iff]

theorem score_frequency (P : LadderState ℕ) (i : Fin n) (k l : ℕ) (x : ℝ) :
    thermalScore P (D.valid i).1 (k+2) l x = 1/2 ↔ D.ω i = D.κ * ratio k := by
  rw [score_dephasing,frequency_iff]


omit [DecidableEq Y] in
theorem score_entropy (p : ProbDist Y) {c : ℝ} (pos : 0 < c)
    (score : ∑ i, p.prob i ^ 2 = c) : -Real.log c ≤ shannonEntropy p := by
  have term (y : ℝ) (hy : 0 ≤ y) :
      y * (-Real.log c + 1) - y^2 / c ≤ Real.negMulLog y := by
    rcases hy.eq_or_lt with h | h
    · subst y
      simp
    have e := Real.log_le_sub_one_of_pos (div_pos h pos)
    rw [Real.log_div h.ne' pos.ne'] at e
    have a := mul_le_mul_of_nonneg_left e h.le
    rw [mul_sub,mul_sub,← mul_div_assoc,← sq] at a
    unfold Real.negMulLog
    linarith
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term _ (p.nonneg i))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,p.sum_eq_one,score,
    div_self pos.ne',one_mul,add_sub_cancel_right] at e
  exact e

theorem selected_entropy (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ)
    (gate : ExactSign hq k) :
    thermalScore P hq k l x = 1/2 ∧ Real.log 2 ≤ shannonEntropy (words hq k) := by
  have half := (score_dephasing P hq k l x).mpr gate
  refine ⟨half,?_⟩
  rw [thermalScore,score_law] at half
  simpa [Real.log_div] using score_entropy (words hq k) (by norm_num : (0 : ℝ) < 1/2) half


theorem reset_test (ρ : DensityMatrix X) (branch : X → Bool) (blank : Y) (law : ProbDist Y)
    (half : dataScore ρ branch blank law = 1/2) :
    let R := kronDensity ρ (sqrtState (independentCopies 2 law))
    let A := interrupted ρ branch (0 : Fin 2) blank law (fun a => a.2 0) blank 1
    let B := sweepRecord ρ branch (0 : Fin 2) blank law
    (∀ k, margM (margL (A k)) = margM (margL (B (1+k)))) ∧
    returnScore (independentCopies 2 law) (margM (margL (margL (B 8)))) = 1 ∧
    returnScore (independentCopies 2 law) (margM (margL (margL (A 7)))) = 1/2 ∧
    ∃ δ : DensityMatrix (X × (Fin 2 → Y)),
      A 7 = initialJointDensity (initialJointDensity δ (false,fun _ : Fin 2 => blank)) (0 : ZMod 8) ∧
      Real.log 2 ≤ vonNeumannEntropy δ - vonNeumannEntropy R := by
  obtain ⟨same,δ,reset,gain⟩ := hidden_gain ρ branch blank law
  refine ⟨same,intact_data _ _ _ _,half,δ,reset,?_⟩
  rw [gain]
  rw [score_law] at half
  simpa [Real.log_div] using score_entropy law (by norm_num : (0 : ℝ) < 1/2) half


/-- Compare the two word addresses already present in the sign gate. -/
def tieLabel {k : ℕ} (a : ContactField.Joint k) : Bool := decide (a.2.1 = a.2.2)

def tieRate (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :=
  (diagDist (margM (recordJoint tieLabel false (signJoint P hq k l x)))).prob true

theorem tie_undisturbed (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :
    margL (recordJoint tieLabel false (signJoint P hq k l x)) = signJoint P hq k l x := by
  let J := signJoint P hq k l x
  have eq : margL (recordJoint tieLabel false J) = pinchDensity tieLabel J :=
    DensityMatrix.ext (partialTraceRight_measurementDilation tieLabel false J.mat)
  rw [eq]
  apply DensityMatrix.ext
  ext i j
  rw [pinchDensity_mat,pinch_apply]
  by_cases h : tieLabel i = tieLabel j
  · rw [ite_eq_left h]
  have ne : i.2 ≠ j.2 := fun e => h (by simp [tieLabel,e])
  rw [ite_eq_right h]
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  change 0 = unitaryConj (gate k Real.pi) (R.mat ⊗ₖ mixture hq k) i j
  simp [ContactField.entry,mixture,Matrix.diagonal_apply_ne _ ne]

theorem tie_rate (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :
    tieRate P hq k l x = collision q ^ k := by
  let J := signJoint P hq k l x
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  have a : margM J = classicalState (reservoir hq k) :=
    DensityMatrix.ext (fixed_aux Real.pi hq R)
  have e (z : Aux k) : ∑ i, (J.mat (i,z) (i,z)).re = (reservoir hq k).prob z := by
    have d := congrArg (fun σ => (diagDist σ).prob z) a
    simpa [diagDist,margM,partialTraceLeft_apply,Complex.re_sum,classicalState] using d
  unfold tieRate
  rw [record_marginal,← ties hq k]
  change (diagDist (classicalState (pushDist tieLabel (diagDist J)))).prob true = _
  simp only [diagDist,classicalState,Matrix.diagonal_apply_eq,Complex.ofReal_re,
    pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simpa [tieLabel,diagDist] using e (w,w)

theorem tie_frequency (P : LadderState ℕ) (i : Fin n) (k l : ℕ) (x : ℝ) :
    tieRate P (D.valid i).1 (k+2) l x = 1/2 ↔ D.ω i = D.κ * ratio k := by
  rw [tie_rate,← sign_iff (D.valid i).1,frequency_iff]


structure SearchBand where
  lo : ℝ
  hi : ℝ
  left : 0 ≤ lo
  right : hi ≤ 1
  ordered : lo < hi

def centre (s : SearchBand) := (s.lo+s.hi)/2

theorem centre_inside (s : SearchBand) :
    0 < centre s ∧ centre s < 1 ∧ s.lo < centre s ∧ centre s < s.hi := by
  unfold centre
  have := s.ordered
  exact ⟨by linarith [s.left],by linarith [s.right],by linarith,by linarith⟩

def narrow (P : LadderState ℕ) (k l : ℕ) (x : ℝ) (s : SearchBand) : SearchBand :=
  if 1/2 < tieRate P (centre_inside s).1 (k+2) l x then
    ⟨centre s,s.hi,(centre_inside s).1.le,s.right,(centre_inside s).2.2.2⟩
  else
    ⟨s.lo,centre s,s.left,(centre_inside s).2.1.le,(centre_inside s).2.2.1⟩

def bands (P : LadderState ℕ) (k l : ℕ) (x : ℝ) (j : ℕ) :=
  (narrow P k l x)^[j] ⟨0,1,le_rfl,le_rfl,zero_lt_one⟩

theorem tie_side (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x : ℝ) :
    1/2 < tieRate P hq (k+2) l x ↔ q < bias k := by
  have h := (selected k).1
  rw [tie_rate,← (selected k).2]
  constructor
  · intro a
    by_contra! e
    have le : collision q ≤ collision (bias k) := by
      rcases e.eq_or_lt with rfl|b
      · exact le_rfl
      exact (declining h.1.le b lt.le).le
    exact a.not_ge (pow_le_pow_left₀ (collision_bounds hq).1 le _)
  intro e
  exact pow_lt_pow_left₀ (declining hq.le e h.2.le) (collision_bounds h.1).1 (by omega)

theorem band_certificate (P : LadderState ℕ) (k l : ℕ) (x : ℝ) (j : ℕ) :
    let s := bands P k l x j
    s.lo ≤ bias k ∧ bias k ≤ s.hi ∧ s.hi - s.lo = (1/2 : ℝ)^j := by
  induction j with
  | zero =>
    simp [bands,(selected k).1.1.le,(selected k).1.2.le]
  | succ j ih =>
    let s := bands P k l x j
    obtain ⟨a,b,c⟩ : s.lo ≤ bias k ∧ bias k ≤ s.hi ∧ s.hi - s.lo = (1/2 : ℝ)^j := ih
    rw [show bands P k l x (j+1) = narrow P k l x s from Function.iterate_succ_apply' _ _ _]
    unfold narrow
    rw [pow_succ]
    dsimp only
    split
    · rename_i h
      rw [tie_side P _ (centre_inside s).2.1] at h
      exact ⟨h.le,b,show s.hi - centre s = _ by unfold centre; linarith⟩
    rename_i h
    rw [tie_side P _ (centre_inside s).2.1] at h
    exact ⟨a,le_of_not_gt h,show centre s - s.lo = _ by unfold centre; linarith⟩

theorem band_limit (P : LadderState ℕ) (k l : ℕ) (x : ℝ) :
    Tendsto (fun j => centre (bands P k l x j)) atTop (𝓝 (bias k)) := by
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) small
  rw [Real.dist_eq,abs_le]
  obtain ⟨a,b,c⟩ := band_certificate P k l x j
  unfold centre
  constructor <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) j]

theorem band_frequency (P : LadderState ℕ) (k l : ℕ) (x scale : ℝ) :
    Tendsto (fun j => scale * (-Real.log (centre (bands P k l x j)) / (2 * Real.pi)))
      atTop (𝓝 (scale * ratio k)) :=
  (((band_limit P k l x).log (selected k).1.1.ne').neg.div_const _).const_mul _


theorem tie_gap (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :
    let g := ContactField.gain P hq l x
    let I := CutStationarity.mutualInfo (signJoint P hq k l x)
    0 ≤ g - I ∧ g - I ≤ |2 * tieRate P hq k l x - 1| * g := by
  rw [tie_rate]
  exact sign_gap P hq k l x

theorem band_selection (P : LadderState ℕ) (i : Fin n) (k l : ℕ) (x : ℝ) :
    Tendsto (fun j => D.κ * (-Real.log (centre (bands P k l x j)) / (2 * Real.pi)))
      atTop (𝓝 (D.ω i)) ↔ ExactSign (D.valid i).1 (k+2) := by
  rw [frequency_iff]
  have e := band_frequency P k l x D.κ
  exact ⟨fun h => tendsto_nhds_unique h e,fun h => h.symm ▸ e⟩


theorem tie_interval (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x estimate err : ℝ)
    (valid : |tieRate P hq (k+2) l x - estimate| ≤ err) :
    (1/2 < estimate - err → q < bias k) ∧
    (estimate + err ≤ 1/2 → bias k ≤ q) ∧
    |2 * tieRate P hq (k+2) l x - 1| ≤ |2 * estimate - 1| + 2 * err := by
  obtain ⟨a,b⟩ := abs_le.mp valid
  refine ⟨fun h => (tie_side P hq lt k l x).mp (by linarith),?_,?_⟩
  · intro h
    exact le_of_not_gt fun e => by linarith [(tie_side P hq lt k l x).mpr e]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (2 * estimate - 1),neg_le_abs (2 * estimate - 1)]

theorem band_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (array : M → ArrayData d n) (initial : M → Fin n → LadderState ℕ)
    (extra : M → Fin n → ℕ) (l : ℕ) (angle : ℝ)
    (lim : ∀ x i, Tendsto (fun j => (array x).κ *
      (-Real.log (centre (bands (initial x i) (extra x i) l angle j)) / (2 * Real.pi)))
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
  apply feedback_field hd F array initial extra (fun _ _ => 0) _ deep temp flux
  intro x i
  have gate := (band_selection (array x) (initial x i) i (extra x i) l angle).mp (lim x i)
  have e := (frequency_iff (array x) i (extra x i)).mp gate
  rw [e]
  exact frequency_limit _ _ _


theorem bias_half (k : ℕ) : bias k < 1/2 := by
  apply lt_of_le_of_lt (bias_decreases.antitone (Nat.zero_le k))
  by_contra! h
  have a : collision (bias 0) ≤ collision (1/2) := by
    rcases h.eq_or_lt with e|e
    · rw [e]
    exact (declining (by norm_num) e (selected 0).1.2.le).le
  rw [collision_eq (1/2)] at a
  have b := pow_le_pow_left₀ (collision_bounds (selected 0).1.1).1 a 2
  have c := (selected 0).2
  norm_num at b c
  linarith

theorem power_separation {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (le : b ≤ 1) (k : ℕ) :
    b^(k+1) * |a-b| ≤ |a^(k+1) - b^(k+1)| := by
  have step : b^(k+1) ≤ b^k := pow_le_pow_of_le_one hb le (Nat.le_succ k)
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans (mul_le_mul_of_nonneg_right step (sub_nonneg.mpr h))
    apply le_trans _ (le_abs_self _)
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h k) ha
    rw [pow_succ,pow_succ,mul_sub]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  apply le_trans (mul_le_mul_of_nonneg_right step (sub_nonneg.mpr h))
  apply le_trans _ (neg_le_abs _)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h k) ha
  rw [pow_succ,pow_succ,mul_sub]
  linarith

theorem contrast_distance {q : ℝ} (hq : 0 < q) (lt : q < 1) (k : ℕ) :
    |q - bias k| ≤ 16 * |collision q - collision (bias k)| := by
  let b := bias k
  have bp : 0 < b := (selected k).1.1
  have bh : b < 1/2 := bias_half k
  have den : (1+q)^2 * (1+b)^2 ≤ (16 : ℝ) :=
    calc
      (1+q)^2 * (1+b)^2 ≤ (4:ℝ) * 4 := mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have e : (collision q - collision b) * ((1+q)^2 * (1+b)^2) =
      (b-q) * (2*(1-q*b)) := by
    rw [collision_eq,collision_eq]
    field_simp
    ring
  have eq := congrArg abs e
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+q)^2 * (1+b)^2),
    abs_mul (b-q),abs_sub_comm b q] at eq
  calc
    _ ≤ |q-b| * |2*(1-q*b)| := le_mul_of_one_le_right (abs_nonneg _) (by
      apply le_trans _ (le_abs_self _)
      nlinarith)
    _ = _ := eq.symm
    _ ≤ _ := by rw [mul_comm (16:ℝ)]; exact mul_le_mul_of_nonneg_left den (abs_nonneg _)

theorem tie_distance (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x : ℝ) :
    |q - bias k| ≤ 32 * |tieRate P hq (k+2) l x - 1/2| := by
  have b := collision_bounds (selected k).1.1
  have a := power_separation (collision_bounds hq).1 b.1 b.2.le (k+1)
  rw [(selected k).2] at a
  rw [tie_rate]
  linarith [contrast_distance hq lt k]

theorem tie_ambiguous (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x estimate err : ℝ)
    (valid : |tieRate P hq (k+2) l x - estimate| ≤ err) (near : |estimate - 1/2| ≤ err) :
    |q - bias k| ≤ 64 * err := by
  have h := abs_sub_le (tieRate P hq (k+2) l x) estimate (1/2)
  linarith [tie_distance P hq lt k l x]


def tieError (p : ProbDist Bool) (b : Bool) : ℝ := (if b then 1 else 0) - p.prob true

theorem tie_moments (p : ProbDist Bool) :
    (∑ b, p.prob b * tieError p b) = 0 ∧
    (∑ b, p.prob b * (tieError p b * tieError p b)) ≤ 1/4 := by
  have h := p.sum_eq_one
  rw [Fintype.sum_bool] at h
  simp only [Fintype.sum_bool,tieError,ite_true,Bool.false_eq_true,ite_false]
  rw [show p.prob false = 1 - p.prob true by linarith]
  constructor
  · ring
  nlinarith [sq_nonneg (p.prob true - 1/2)]

theorem tie_covariance (p : ProbDist Bool) (i j : Fin m) (ne : i ≠ j) :
    ∑ w, (independentCopies m p).prob w * (tieError p (w i) * tieError p (w j)) = 0 := by
  let f := fun (k : Fin m) (b : Bool) =>
    p.prob b * ((if k = i then tieError p b else 1) * (if k = j then tieError p b else 1))
  have eq (w : Fin m → Bool) : ∏ k, f k (w k) =
      (independentCopies m p).prob w * (tieError p (w i) * tieError p (w j)) := by
    simp only [f,Finset.prod_mul_distrib,independentCopies,ProbDist.pi]
    simp
  simp only [← eq,← Fintype.prod_sum f]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [f,ne] using (tie_moments p).1)

theorem tie_variance (p : ProbDist Bool) (m : ℕ) :
    ∑ w, (independentCopies m p).prob w * (∑ i, tieError p (w i))^2 ≤ (m : ℝ) / 4 := by
  let law := independentCopies m p
  let g := fun i j (w : Fin m → Bool) => law.prob w * (tieError p (w i) * tieError p (w j))
  have bound (i : Fin m) : ∑ j, ∑ w, g i j w ≤ 1/4 := by
    rw [Finset.sum_eq_single i]
    · have h := sum_pushDist_mul (fun w : Fin m → Bool => w i) law
        (fun b => tieError p b * tieError p b)
      unfold law at h
      rw [(copy_marginals p i).1] at h
      exact h.ge.trans (tie_moments p).2
    · intro j _ ne
      exact tie_covariance p i j (Ne.symm ne)
    · simp
  have eq (w : Fin m → Bool) :
      law.prob w * (∑ i, tieError p (w i))^2 = ∑ i, ∑ j, g i j w := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum,g]
    rw [Finset.sum_comm]
  change ∑ w, law.prob w * _ ≤ _
  simp only [eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin m, (1/4 : ℝ) := Finset.sum_le_sum fun i _ => by
      rw [Finset.sum_comm]
      exact bound i
    _ = _ := by simp; ring


def empiricalTie (w : Fin m → Bool) : ℝ := (∑ i, if w i then (1:ℝ) else 0) / m

def eventMass (p : ProbDist X) (event : X → Prop) : ℝ :=
  ∑ w, if event w then p.prob w else 0

theorem tie_tail (p : ProbDist Bool) (hm : 0 < m) {ε : ℝ} (pos : 0 < ε)
    (event : (Fin m → Bool) → Prop)
    (bad : ∀ w, event w → ε ≤ |p.prob true - empiricalTie w|) :
    eventMass (independentCopies m p) event ≤ 1 / (4 * m * ε^2) := by
  let law := independentCopies m p
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  have e (w : Fin m → Bool) :
      ∑ i, tieError p (w i) = (empiricalTie w - p.prob true) * m := by
    simp only [tieError,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,empiricalTie,sub_mul,div_mul_cancel₀ _ pm.ne']
    ring
  have bound : eventMass law event * (ε*m)^2 ≤ (m : ℝ) / 4 := by
    rw [eventMass,Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (tie_variance p m)
    split
    · rename_i h
      have l := bad w h
      rw [abs_sub_comm] at l
      rw [e,mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ pos.le l 2) (sq_nonneg _)) (law.nonneg w)
    rw [zero_mul]
    exact mul_nonneg (law.nonneg w) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ pm
  change eventMass law event * _ * _ ≤ _
  linarith

def gateTies (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (x : ℝ) :=
  diagDist (margM (recordJoint tieLabel false (signJoint P hq k l x)))

theorem false_accept (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x : ℝ) (hm : 0 < m) {ε : ℝ} (pos : 0 < ε) :
    eventMass (independentCopies m (gateTies P hq (k+2) l x))
      (fun w => |empiricalTie w - 1/2| ≤ ε ∧ 64 * ε < |q - bias k|) ≤
      1 / (4 * m * ε^2) := by
  apply tie_tail _ hm pos
  rintro w ⟨near,far⟩
  exact le_of_not_gt fun h => far.not_ge (tie_ambiguous P hq lt k l x _ _ h.le near)


/-- One batch either directs the next comparison or certifies both
the trial bias and the information gap, except on the bounded event. -/
theorem batch_decision (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1)
    (k l : ℕ) (x : ℝ) (hm : 0 < m) {ε : ℝ} (pos : 0 < ε) :
    let g := ContactField.gain P hq l x
    let I := CutStationarity.mutualInfo (signJoint P hq (k+2) l x)
    eventMass (independentCopies m (gateTies P hq (k+2) l x)) (fun w =>
      ¬ (if 1/2 + ε < empiricalTie w then q < bias k
         else if empiricalTie w < 1/2 - ε then bias k < q
         else |q - bias k| ≤ 64 * ε ∧ 0 ≤ g - I ∧ g - I ≤ 4 * ε * |g|)) ≤
      1 / (4 * m * ε^2) := by
  intro g I
  apply tie_tail _ hm pos
  intro w failed
  by_contra! h
  change |tieRate P hq (k+2) l x - empiricalTie w| < ε at h
  obtain ⟨a,b,c⟩ := tie_interval P hq lt k l x _ _ h.le
  apply failed
  split
  · exact a (by linarith)
  split
  · have le := b (by linarith)
    refine lt_of_le_of_ne le ?_
    intro eq
    have e : tieRate P hq (k+2) l x = 1/2 := by rw [tie_rate,← eq,(selected k).2]
    linarith [(abs_lt.mp h).2]
  have near : |empiricalTie w - 1/2| ≤ ε := by rw [abs_le]; constructor <;> linarith
  have residual : |2 * tieRate P hq (k+2) l x - 1| ≤ 4 * ε := by
    rw [abs_le] at near ⊢
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  have gap := tie_gap P hq (k+2) l x
  exact ⟨tie_ambiguous P hq lt k l x _ _ h.le near,gap.1,gap.2.trans
    ((mul_le_mul_of_nonneg_left (le_abs_self g) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right residual (abs_nonneg g)))⟩


def upperBand (s : SearchBand) : SearchBand :=
  ⟨centre s,s.hi,(centre_inside s).1.le,s.right,(centre_inside s).2.2.2⟩

def lowerBand (s : SearchBand) : SearchBand :=
  ⟨s.lo,centre s,s.left,(centre_inside s).2.1.le,(centre_inside s).2.2.1⟩

def trialLaw (P : LadderState ℕ) (k l m : ℕ) (x : ℝ) (s : SearchBand) :=
  independentCopies m (gateTies P (centre_inside s).1 (k+2) l x)

/-- Probability that the returned midpoint satisfies an event.
At each visited node the new batch is drawn at that node's bias. -/
def searchMass (P : LadderState ℕ) (k l m : ℕ) (x ε : ℝ) (event : ℝ → Prop) :
    ℕ → SearchBand → ℝ
  | 0, s => if event (centre s) then 1 else 0
  | j+1, s => ∑ w, (trialLaw P k l m x s).prob w *
      (if 1/2 + ε < empiricalTie w then searchMass P k l m x ε event j (upperBand s)
       else if empiricalTie w < 1/2 - ε then searchMass P k l m x ε event j (lowerBand s)
       else if event (centre s) then 1 else 0)

theorem search_range (P : LadderState ℕ) (k l m : ℕ) (x ε : ℝ) (event : ℝ → Prop)
    (j : ℕ) (s : SearchBand) :
    0 ≤ searchMass P k l m x ε event j s ∧ searchMass P k l m x ε event j s ≤ 1 := by
  induction j generalizing s with
  | zero => rw [searchMass]; split <;> norm_num
  | succ j ih =>
    rw [searchMass]
    constructor
    · apply Finset.sum_nonneg
      intro w _
      apply mul_nonneg ((trialLaw _ _ _ _ _ _).nonneg w)
      split_ifs <;> first | exact (ih _).1 | norm_num
    · apply le_trans _ (trialLaw P k l m x s).sum_eq_one.le
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_of_le_one_right ((trialLaw _ _ _ _ _ _).nonneg w)
      split_ifs <;> first | exact (ih _).2 | norm_num

theorem search_total (P : LadderState ℕ) (k l m : ℕ) (x ε : ℝ)
    (j : ℕ) (s : SearchBand) : searchMass P k l m x ε (fun _ => True) j s = 1 := by
  induction j generalizing s with
  | zero => simp [searchMass]
  | succ j ih => simp [searchMass,ih,ProbDist.sum_eq_one]

theorem search_risk (P : LadderState ℕ) (k l : ℕ) (x : ℝ)
    (hm : 0 < m) {ε R : ℝ} (pos : 0 < ε) (stop : 64 * ε ≤ R)
    (bad : ℝ → Prop) (safe : ∀ q, 0 < q → q < 1 → |q - bias k| ≤ R → ¬ bad q)
    (j : ℕ) (s : SearchBand) (left : s.lo ≤ bias k) (right : bias k ≤ s.hi)
    (size : (s.hi-s.lo) * (1/2 : ℝ)^(j+1) ≤ R) :
    searchMass P k l m x ε bad j s ≤ j / (4 * m * ε^2) := by
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  induction j generalizing s with
  | zero =>
    rw [searchMass,ite_eq_right (safe _ (centre_inside s).1 (centre_inside s).2.1 ?_)]
    · simp
    rw [abs_le]
    norm_num at size
    unfold centre
    constructor <;> linarith
  | succ j ih =>
    let p := trialLaw P k l m x s
    let fail := fun w : Fin m → Bool => ε ≤ |tieRate P (centre_inside s).1 (k+2) l x - empiricalTie w|
    let B : ℝ := j / (4 * m * ε^2)
    have B0 : 0 ≤ B := by unfold B; positivity
    have risk : eventMass p fail ≤ 1 / (4 * m * ε^2) :=
      tie_tail _ hm pos _ (fun _ h => h)
    have budget : (∑ w, ((if fail w then p.prob w else 0) + p.prob w * B)) ≤
        (↑(j+1) : ℝ) / (4 * m * ε^2) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,p.sum_eq_one,one_mul,Nat.cast_succ,add_div]
      unfold eventMass at risk
      unfold B
      linarith
    rw [searchMass]
    apply le_trans _ budget
    apply Finset.sum_le_sum
    intro w _
    have pw := p.nonneg w
    have mid := centre_inside s
    by_cases h : fail w
    · rw [ite_eq_left h]
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg pw B0))
      apply mul_le_of_le_one_right pw
      split_ifs <;> first | exact (search_range _ _ _ _ _ _ _ _ _).2 | norm_num
    rw [ite_eq_right h,zero_add]
    apply mul_le_mul_of_nonneg_left _ pw
    change ¬ ε ≤ |tieRate P mid.1 (k+2) l x - empiricalTie w| at h
    have good := (lt_of_not_ge h).le
    obtain ⟨up,down,_⟩ := tie_interval P mid.1 mid.2.1 k l x _ _ good
    rw [pow_succ (1/2 : ℝ) (j+1)] at size
    split
    · apply ih (upperBand s) (up (by linarith)).le right
      simp only [upperBand,centre]
      linarith
    split
    · apply ih (lowerBand s) left (down (by linarith))
      simp only [lowerBand,centre]
      linarith
    have near : |empiricalTie w - 1/2| ≤ ε := by rw [abs_le]; constructor <;> linarith
    have ok := safe _ mid.1 mid.2.1 ((tie_ambiguous P mid.1 mid.2.1 k l x _ _ good near).trans stop)
    rw [ite_eq_right ok]
    exact B0


def fullBand : SearchBand := ⟨0,1,le_rfl,le_rfl,zero_lt_one⟩

def searchRadius (j : ℕ) (ε : ℝ) := max (64 * ε) ((1/2 : ℝ)^(j+1))

theorem search_certificate (P : LadderState ℕ) (k l : ℕ) (x : ℝ)
    (hm : 0 < m) {ε : ℝ} (pos : 0 < ε) (j : ℕ) :
    searchMass P k l m x ε (fun q => searchRadius j ε < |q - bias k|) j fullBand ≤
      j / (4 * m * ε^2) := by
  apply search_risk P k l x hm pos (le_max_left (64 * ε) ((1/2 : ℝ)^(j+1)))
    _ (fun _ _ _ h => h.not_gt) j fullBand (selected k).1.1.le (selected k).1.2.le
  simp [fullBand]

def angularRate (scale q : ℝ) := scale * (-Real.log q / (2 * Real.pi))

theorem angular_order {scale a b : ℝ} (hp : 0 < scale) (ha : 0 < a) (ab : a ≤ b) :
    angularRate scale b ≤ angularRate scale a :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log ha ab)) (by positivity)) hp.le

/-- Only quote a finite upper frequency when the lower endpoint
of the confidence interval is positive. -/
def rateCovered (scale q R rate : ℝ) : Prop :=
  angularRate scale (min 1 (q+R)) ≤ rate ∧
    (0 < q-R → rate ≤ angularRate scale (q-R))

theorem rate_cover {scale q R : ℝ} (hp : 0 < scale) (k : ℕ) (h : |q - bias k| ≤ R) :
    rateCovered scale q R (scale * ratio k) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  exact ⟨angular_order hp (selected k).1.1 (le_min (selected k).1.2.le (by linarith)),
    fun pos => angular_order hp pos (by linarith)⟩

theorem adaptive_frequency (P : LadderState ℕ) (k l : ℕ) (x : ℝ)
    (hm : 0 < m) {ε scale : ℝ} (pos : 0 < ε) (hp : 0 < scale) (j : ℕ) :
    searchMass P k l m x ε
      (fun q => ¬ rateCovered scale q (searchRadius j ε) (scale * ratio k)) j fullBand ≤
        j / (4 * m * ε^2) := by
  apply search_risk P k l x hm pos (le_max_left (64 * ε) ((1/2 : ℝ)^(j+1)))
    _ (fun _ _ _ h => not_not.mpr (rate_cover hp k h)) j fullBand
    (selected k).1.1.le (selected k).1.2.le
  simp [fullBand]

theorem search_budget (P : LadderState ℕ) (k l : ℕ) (x : ℝ)
    (hm : 0 < m) {ε scale δ : ℝ} (pos : 0 < ε) (hp : 0 < scale) (j : ℕ)
    (enough : (j : ℝ) ≤ δ * (4 * m * ε^2)) :
    searchMass P k l m x ε
      (fun q => ¬ rateCovered scale q (searchRadius j ε) (scale * ratio k)) j fullBand ≤ δ :=
  (adaptive_frequency P k l x hm pos hp j).trans ((div_le_iff₀ (by positivity)).mpr enough)


def trialCount (j : ℕ) := (j+1) * 8^(j+1)

def trialTolerance (j : ℕ) := (1/2 : ℝ)^(j+1)

theorem trial_risk (j : ℕ) :
    (j : ℝ) / (4 * trialCount j * (trialTolerance j)^2) ≤ trialTolerance j := by
  unfold trialCount trialTolerance
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have e : (8 : ℝ)^(j+1) * ((1/2 : ℝ)^(j+1))^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,← mul_pow]
    norm_num
  calc
    (j : ℝ) ≤ 4 * (j+1) := by linarith
    _ = _ := by linear_combination -4 * ((j:ℝ)+1) * e

theorem trial_shrink :
    Tendsto (fun j => searchRadius j (trialTolerance j)) atTop (𝓝 0) ∧
    Tendsto trialTolerance atTop (𝓝 0) := by
  have h : Tendsto trialTolerance atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  exact ⟨by simpa only [mul_zero,max_self,searchRadius,trialTolerance] using (h.const_mul 64).max h,h⟩

theorem sampled_frequency (P : LadderState ℕ) (k l : ℕ) (x scale : ℝ)
    {tol : ℝ} (pos : 0 < tol) :
    Tendsto (fun j => searchMass P k l (trialCount j) x (trialTolerance j)
      (fun q => tol ≤ |angularRate scale q - scale * ratio k|) j fullBand) atTop (𝓝 0) := by
  have cont : ContinuousAt (angularRate scale) (bias k) :=
    continuousAt_const.mul ((Real.continuousAt_log (selected k).1.1.ne').neg.div_const _)
  obtain ⟨δ,hδ,small⟩ := Metric.continuousAt_iff.mp cont tol pos
  apply squeeze_zero' (Eventually.of_forall fun j => (search_range _ _ _ _ _ _ _ _ _).1)
    _ trial_shrink.2
  filter_upwards [trial_shrink.1.eventually (gt_mem_nhds hδ)] with j hj
  apply le_trans _ (trial_risk j)
  have size : (fullBand.hi-fullBand.lo) * (1/2 : ℝ)^(j+1) ≤ searchRadius j (trialTolerance j) :=
    by simp [fullBand,searchRadius]
  refine search_risk P k l x (by unfold trialCount; positivity)
    (by unfold trialTolerance; positivity) (le_max_left _ _) _ ?_ j _ (selected k).1.1.le
      (selected k).1.2.le size
  intro q _ _ h
  have a := small (show dist q (bias k) < δ by rw [Real.dist_eq]; exact h.trans_lt hj)
  rw [Real.dist_eq] at a
  exact a.not_ge


theorem sampled_mode (P : LadderState ℕ) (i : Fin n) (k l : ℕ) (x : ℝ)
    (gate : ExactSign (D.valid i).1 (k+2)) {tol : ℝ} (pos : 0 < tol) :
    Tendsto (fun j => searchMass P k l (trialCount j) x (trialTolerance j)
      (fun q => tol ≤ |angularRate D.κ q - D.ω i|) j fullBand) atTop (𝓝 0) := by
  rw [(frequency_iff D i k).mp gate]
  exact sampled_frequency P k l x D.κ pos


section Inference

abbrev BiasVector (n : ℕ) := Fin n → Set.Ioo (0 : ℝ) 1

variable (C : Design d n) (q : ℝ → BiasVector n)

def inferred (s : BiasVector n) : ArrayData d n where
  ħ := C.ħ
  hp := C.hp
  κ := C.κ
  kp := C.kp
  row := C.row
  «ω» i := angularRate C.κ (s i)
  wp i := mul_pos C.kp (div_pos (neg_pos.mpr
    (Real.log_neg (s i).2.1 (s i).2.2)) (by positivity))

theorem inferred_base (s : BiasVector n) (i : Fin n) :
    (inferred C s).base i = (s i).val := by
  simp only [ArrayData.base,inferred,rindlerBase,angularRate]
  have h := C.kp
  rw [show -2 * Real.pi * (C.κ * (-Real.log (s i).val / (2 * Real.pi))) / C.κ =
    Real.log (s i).val by field_simp]
  exact Real.exp_log (s i).2.1

def Accurate (j : ℕ) (s : BiasVector n) :=
  ∀ i, |(s i).val - bias (C.extra i)| ≤ searchRadius j (trialTolerance j)

variable (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (ok : ∀ t, Accurate C (steps t) (q t))

include long ok in
theorem inferred_limit (i : Fin n) :
    Tendsto (fun t => (inferred C (q t)).base i) (𝓝[≠] 0) (𝓝 ((modes C).base i)) := by
  have b := (bias_iff ((modes C).valid i).1 ((modes C).valid i).2 (C.extra i)).mp
    (bank_exact C.hp C.kp C.extra C.row i)
  simp only [inferred_base,b]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun t => ok t i) (trial_shrink.1.comp long)

include long deep ok in
theorem inferred_flux (u : Fin d → ℝ) :
    Tendsto (fun t => arrayFlux (inferred C (q t)) initial C.extra depth u t)
      (𝓝[≠] 0) (𝓝 (u ⬝ᵥ ((modes C).form (modes C).energyWeight *ᵥ u))) := by
  simp only [sign_flux_exact]
  rw [ArrayData.quadratic]
  unfold ContactField.heat
  apply tendsto_finsetSum
  intro i _
  simp only [ContactField.born,ArrayData.energyWeight,mul_assoc ((modes C).ħ * (modes C).ω i)]
  have b := (bias_iff ((modes C).valid i).1 ((modes C).valid i).2 (C.extra i)).mp
    (bank_exact C.hp C.kp C.extra C.row i)
  have e := inferred_limit C q long ok i
  simp only [inferred_base,b] at e
  have w := (((e.log (selected (C.extra i)).1.1.ne').neg.div_const (2 * Real.pi)).const_mul C.κ).const_mul C.ħ
  exact w.mul (moving_pop (initial i) ((modes C).valid i).1
    (fun t => ((inferred C (q t)).valid i).1) ((modes C).valid i).2
    (inferred_limit C q long ok i) deep (C.row i ⬝ᵥ u))

include long deep ok in
theorem inferred_information (i : Fin n) (a : ℝ) :
    Tendsto (fun t => CutStationarity.mutualInfo
      (signJoint (initial i) ((inferred C (q t)).valid i).1 (C.extra i+2) (depth t) (t*a)) / t^2)
      (𝓝[≠] 0) (𝓝 (Response.contrast ((modes C).base i) * a^2 *
        (-Real.log ((modes C).base i)))) := by
  let k := C.extra i
  let f := fun t => (inferred C (q t)).base i
  let p := fun t => ((inferred C (q t)).valid i).1
  let g := fun t => ContactField.gain (initial i) (p t) (depth t) (t*a)
  let I := fun t => CutStationarity.mutualInfo (signJoint (initial i) (p t) (k+2) (depth t) (t*a))
  have base := inferred_limit C q long ok i
  have lim := moving_gain (initial i) ((modes C).valid i).1 p ((modes C).valid i).2 base deep a
  have vanish : Tendsto (fun t => |2 * collision (f t) ^ (k+2) - 1|) (𝓝[≠] 0) (𝓝 0) := by
    have e : Tendsto (fun t => collision (f t)) (𝓝[≠] 0) (𝓝 (collision ((modes C).base i))) := by
      simp only [collision_eq]
      have h := ((modes C).valid i).1
      exact (tendsto_const_nhds.add (base.pow 2)).div ((tendsto_const_nhds.add base).pow 2)
        (by positivity)
    have z := (sign_iff _ _).mp (bank_exact C.hp C.kp C.extra C.row i)
    have h := (((e.pow (k+2)).const_mul 2).sub_const 1).abs
    rw [show collision ((modes C).base i) ^ (k+2) = 1/2 from z] at h
    norm_num at h
    exact h
  have bound := vanish.mul lim
  rw [zero_mul] at bound
  have gap : Tendsto (fun t => (g t - I t) / t^2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound ?_ ?_
    · intro t
      exact div_nonneg (sign_gap (initial i) (p t) (k+2) (depth t) (t*a)).1 (sq_nonneg _)
    · intro t
      dsimp only
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (sign_gap (initial i) (p t) (k+2) (depth t) (t*a)).2 (sq_nonneg _)
  have e := lim.sub gap
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with t
  rw [sub_div,sub_sub_cancel]



include long deep ok in
theorem inferred_signal (u : Fin d → ℝ) :
    Tendsto (fun t => arraySignal (inferred C (q t)) initial C.extra depth u t)
      (𝓝[≠] 0) (𝓝 (u ⬝ᵥ ((modes C).form (modes C).entropyWeight *ᵥ u))) := by
  rw [ArrayData.quadratic]
  unfold arraySignal
  apply tendsto_finsetSum
  intro i _
  rw [ArrayData.entropyWeight,mul_right_comm]
  exact inferred_information initial C q long deep ok i (C.row i ⬝ᵥ u)


def idealBias (i : Fin n) : Set.Ioo (0 : ℝ) 1 :=
  ⟨bias (C.extra i),(selected (C.extra i)).1⟩

theorem ideal_accurate (j : ℕ) : Accurate C j (idealBias C) := by
  intro i
  simp only [idealBias,sub_self,abs_zero,searchRadius]
  exact le_trans (by positivity) (le_max_right _ _)

theorem uniform_trial (steps : ℝ → ℕ) (g : ℝ → BiasVector n → ℝ) (v : ℝ)
    (all : ∀ s : ℝ → BiasVector n, (∀ t, Accurate C (steps t) (s t)) →
      Tendsto (fun t => g t (s t)) (𝓝[≠] 0) (𝓝 v)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s, Accurate C (steps t) s → |g t s - v| < ε := by
  let Bad := fun t s => Accurate C (steps t) s ∧ ε ≤ |g t s - v|
  let pick := fun t => if h : ∃ s, Bad t s then h.choose else idealBias C
  have good (t : ℝ) : Accurate C (steps t) (pick t) := by
    unfold pick
    split
    · rename_i h
      exact h.choose_spec.1
    exact ideal_accurate _ _
  filter_upwards [Metric.tendsto_nhds.mp (all pick good) ε pos] with t near
  rw [Real.dist_eq] at near
  intro s h
  by_contra! e
  have existsBad : ∃ s, Bad t s := ⟨s,h,e⟩
  unfold pick at near
  rw [dite_eq_left existsBad] at near
  exact near.not_ge existsBad.choose_spec.2


/-- Each marginal has the search law. No independence across modes
is required for the simultaneous estimate. -/
def Sampled (j : ℕ) (p : ProbDist X) (s : X → BiasVector n) :=
  ∀ i (bad : ℝ → Prop), eventMass p (fun w => bad (s w i).val) =
    searchMass (initial i) (C.extra i) 0 (trialCount j) 0 (trialTolerance j) bad j fullBand

omit [DecidableEq X] in
theorem array_risk {j : ℕ} (p : ProbDist X) (s : X → BiasVector n)
    (samples : Sampled initial C j p s) (bad : X → Prop)
    (safe : ∀ w, Accurate C j (s w) → ¬ bad w) :
    eventMass p bad ≤ n * trialTolerance j := by
  let miss := fun i (w : X) => searchRadius j (trialTolerance j) < |(s w i).val - bias (C.extra i)|
  have one (i : Fin n) : eventMass p (miss i) ≤ trialTolerance j := by
    rw [samples i (fun q => searchRadius j (trialTolerance j) < |q - bias (C.extra i)|)]
    exact (search_certificate _ _ _ _ (by unfold trialCount; positivity)
      (by unfold trialTolerance; positivity) _).trans (trial_risk j)
  calc
    eventMass p bad ≤ ∑ i, eventMass p (miss i) := by
      unfold eventMass
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro w _
      have h (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ if miss i w then p.prob w else 0 :=
        by split <;> first | exact p.nonneg _ | exact le_rfl
      split
      · rename_i e
        have out : ¬ Accurate C j (s w) := fun ok => safe w ok e
        unfold Accurate at out
        push Not at out
        obtain ⟨i,hi⟩ := out
        have l := Finset.single_le_sum h (Finset.mem_univ i)
        rwa [ite_eq_left (show miss i w from hi)] at l
      exact Finset.sum_nonneg h
    _ ≤ ∑ _ : Fin n, trialTolerance j := Finset.sum_le_sum fun i _ => one i
    _ = _ := by simp

def jointRead (depth : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) (s : BiasVector n) :=
  (arrayFlux (inferred C s) initial C.extra depth u t,
    arraySignal (inferred C s) initial C.extra depth u t)

def formRead (u : Fin d → ℝ) :=
  (u ⬝ᵥ ((modes C).form (modes C).energyWeight *ᵥ u),
    u ⬝ᵥ ((modes C).form (modes C).entropyWeight *ᵥ u))

include long deep in
theorem uniform_array (U : Finset (Fin d → ℝ)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s, Accurate C (steps t) s →
      ∀ u ∈ U, dist (jointRead initial C depth u t s) (formRead C u) < ε := by
  have each (u : Fin d → ℝ) :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s, Accurate C (steps t) s →
        dist (jointRead initial C depth u t s) (formRead C u) < ε := by
    have a := uniform_trial C steps (fun t s => (jointRead initial C depth u t s).1)
      (formRead C u).1 (fun s ok => inferred_flux initial C s long deep ok u) pos
    have b := uniform_trial C steps (fun t s => (jointRead initial C depth u t s).2)
      (formRead C u).2 (fun s ok => inferred_signal initial C s long deep ok u) pos
    filter_upwards [a,b] with t h g
    intro s hs
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨h s hs,g s hs⟩
  filter_upwards [(Filter.eventually_all_finset U).mpr (fun u _ => each u)] with t h
  exact fun s hs u hu => h u hu s hs

include long deep in
theorem joint_risk (U : Finset (Fin d → ℝ)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ {Ω : Type} [Fintype Ω] (p : ProbDist Ω) (s : Ω → BiasVector n),
      Sampled initial C (steps t) p s →
      eventMass p (fun w => ∃ u ∈ U, ε ≤ dist (jointRead initial C depth u t (s w)) (formRead C u))
        ≤ n * trialTolerance (steps t) := by
  filter_upwards [uniform_array initial C long deep U pos] with t h
  intro Ω _ p s hs
  apply array_risk initial C p s hs
  rintro w ok ⟨u,hu,fail⟩
  exact (h _ ok u hu).not_ge fail


omit [DecidableEq X] in
theorem event_overlap (p : ProbDist X) (A B : X → Prop)
    (small : eventMass p A + eventMass p B < 1) : ∃ w, ¬ A w ∧ ¬ B w := by
  by_contra h
  apply small.not_ge
  unfold eventMass
  rw [← Finset.sum_add_distrib,← p.sum_eq_one]
  apply Finset.sum_le_sum
  intro w _
  have g := p.nonneg w
  split_ifs with a b b
  · exact le_add_of_nonneg_right g
  · simp
  · simp
  · exact (h ⟨w,a,b⟩).elim

def Reads {Ω : ℝ → Type} [∀ t, Fintype (Ω t)] (p : ∀ t, ProbDist (Ω t))
    (s : ∀ t, Ω t → BiasVector n) (steps depth : ℝ → ℕ)
    (U : Finset (Fin d → ℝ)) (target : (Fin d → ℝ) → ℝ × ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℝ),
    eventMass (p t) (fun w => ∃ u ∈ U, ε ≤ dist (jointRead initial C depth u t (s t w)) (target u))
      ≤ n * trialTolerance (steps t)

include long deep in
theorem sampled_unique {Ω : ℝ → Type} [∀ t, Fintype (Ω t)] (p : ∀ t, ProbDist (Ω t))
    (s : ∀ t, Ω t → BiasVector n) (samples : ∀ t, Sampled initial C (steps t) (p t) (s t))
    (U : Finset (Fin d → ℝ)) (target : (Fin d → ℝ) → ℝ × ℝ) :
    Reads initial C p s steps depth U target ↔ ∀ u ∈ U, formRead C u = target u := by
  constructor
  · intro h u hu
    by_contra ne
    have pos := half_pos (dist_pos.mpr ne)
    have van := (trial_shrink.2.comp long).const_mul (n : ℝ)
    rw [mul_zero] at van
    obtain ⟨t,a,b,c⟩ := ((joint_risk initial C long deep U pos).and
      ((h _ pos).and (van.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))))).exists
    change (n : ℝ) * trialTolerance (steps t) < 1/2 at c
    have z := add_le_add (a (p t) (s t) (samples t)) b
    obtain ⟨w,f,g⟩ := event_overlap (p t) _ _ (z.trans_lt (by linarith))
    push Not at f g
    have e := dist_triangle (formRead C u) (jointRead initial C depth u t (s t w)) (target u)
    rw [dist_comm (formRead C u) (jointRead _ _ _ _ _ _)] at e
    linarith [f u hu,g u hu]
  intro eq ε pos
  filter_upwards [joint_risk initial C long deep U pos] with t h
  have E : (fun w => ∃ u ∈ U, ε ≤ dist (jointRead initial C depth u t (s t w)) (target u)) =
      (fun w => ∃ u ∈ U, ε ≤ dist (jointRead initial C depth u t (s t w)) (formRead C u)) := by
    funext w
    exact propext (exists_congr fun u => and_congr_right fun hu => by rw [eq u hu])
  rw [E]
  exact h _ _ (samples t)


include long deep in
theorem sampled_horizon {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (design : M → Design d n) (seed : M → Fin n → LadderState ℕ)
    (bath : M → ThermalBath) (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (cal : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      (bath x).kT * (formRead (design x) u).2 = (formRead (design x) u).1)
    (flux : ∀ x, ∀ k ∈ fan hd, (formRead (design x) k).1 = (F.horizon x).deltaQ k)
    {Ω : M → ℝ → Type} [∀ x t, Fintype (Ω x t)] (p : ∀ x t, ProbDist (Ω x t))
    (s : ∀ x t, Ω x t → BiasVector n)
    (samples : ∀ x t, Sampled (seed x) (design x) (steps t) (p x t) (s x t)) :
    (∀ x, Reads (seed x) (design x) (p x) (s x) steps depth (fan hd)
      (fun k => ((F.horizon x).deltaQ k,F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  let A := fun x => modes (design x)
  have test : ∀ x, ∃ u i, (A x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (A x) (seed x) (bath x) depth u t -
        ContactField.heat (A x) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    obtain ⟨u,i,hi,eq⟩ := cal x
    refine ⟨u,i,hi,?_⟩
    have e := (excess_limit (A x) (seed x) (bath x) deep u).sub (energy_limit (A x) (seed x) deep u)
    change (bath x).kT * (u ⬝ᵥ ((A x).form (A x).entropyWeight *ᵥ u)) =
      u ⬝ᵥ ((A x).form (A x).energyWeight *ᵥ u) at eq
    rw [eq,sub_self] at e
    exact e
  rw [← finite_field hd F A seed deep bath temp test
    (fun x k hk => by rw [← flux x k hk]; exact energy_limit (A x) (seed x) deep k)]
  refine forall_congr' fun x => ?_
  rw [sampled_unique (seed x) (design x) long deep (p x) (s x) (samples x)]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have lim := excess_limit (A x) (seed x) (bath x) deep k
  constructor
  · intro h
    have e : (formRead (design x) k).2 = F.η * (F.horizon x).deltaA k := congrArg Prod.snd h
    rw [← e]
    exact lim
  intro h
  exact Prod.ext (flux x k hk) (mul_left_cancel₀ (bath x).kT_pos.ne' (tendsto_nhds_unique lim h))


/-- A stopped search pads its unused rows with false. -/
abbrev Tape (m j : ℕ) := Fin j → Fin m → Bool

theorem tape_sum {m j : ℕ} (f : Tape m (j+1) → ℝ) :
    ∑ t, f t = ∑ w : Fin m → Bool, ∑ r : Tape m j, f (Fin.cons w r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Fin m → Bool)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

def drawRow {m j : ℕ} (p : ProbDist (Fin m → Bool))
    (rest : (Fin m → Bool) → ProbDist (Tape m j)) : ProbDist (Tape m (j+1)) where
  prob t := p.prob (t 0) * (rest (t 0)).prob (fun i => t i.succ)
  nonneg t := mul_nonneg (p.nonneg _) ((rest _).nonneg _)
  sum_eq_one := by
    rw [tape_sum]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum]
    change (∑ w, p.prob w * ∑ r, (rest w).prob r) = 1
    simp only [ProbDist.sum_eq_one,mul_one]

theorem draw_event {m j : ℕ} (p : ProbDist (Fin m → Bool))
    (rest : (Fin m → Bool) → ProbDist (Tape m j)) (E : Tape m (j+1) → Prop) :
    eventMass (drawRow p rest) E = ∑ w, p.prob w *
      eventMass (rest w) (fun r => E (Fin.cons w r)) := by
  unfold eventMass
  rw [tape_sum]
  simp only [drawRow,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_ite,mul_zero]

def tapeLaw (P : LadderState ℕ) (k m : ℕ) (ε : ℝ) :
    (j : ℕ) → SearchBand → ProbDist (Tape m j)
  | 0, _ => ProbDist.pointMass (fun _ _ => false)
  | j+1, b => drawRow (trialLaw P k 0 m 0 b) (fun w =>
      if 1/2 + ε < empiricalTie w then tapeLaw P k m ε j (upperBand b)
      else if empiricalTie w < 1/2 - ε then tapeLaw P k m ε j (lowerBand b)
      else ProbDist.pointMass (fun _ _ => false))

def midpointBias (b : SearchBand) : Set.Ioo (0 : ℝ) 1 :=
  ⟨centre b,(centre_inside b).1,(centre_inside b).2.1⟩

def replay {m : ℕ} (ε : ℝ) : (j : ℕ) → SearchBand → Tape m j → Set.Ioo (0 : ℝ) 1
  | 0, b, _ => midpointBias b
  | j+1, b, t =>
    if 1/2 + ε < empiricalTie (t 0) then replay ε j (upperBand b) (fun i => t i.succ)
    else if empiricalTie (t 0) < 1/2 - ε then replay ε j (lowerBand b) (fun i => t i.succ)
    else midpointBias b

omit [DecidableEq X] in
theorem constant_event (p : ProbDist X) (E : Prop) :
    eventMass p (fun _ => E) = if E then 1 else 0 := by
  by_cases h : E <;> simp [eventMass,h,p.sum_eq_one]

theorem replay_law (P : LadderState ℕ) (k m : ℕ) (ε : ℝ) (bad : ℝ → Prop)
    (j : ℕ) (b : SearchBand) :
    eventMass (tapeLaw P k m ε j b) (fun t => bad (replay ε j b t).val) =
      searchMass P k 0 m 0 ε bad j b := by
  induction j generalizing b with
  | zero =>
    simp only [replay,midpointBias,constant_event,searchMass]
  | succ j ih =>
    rw [tapeLaw,draw_event,searchMass]
    apply Finset.sum_congr rfl
    intro w _
    simp only [replay,Fin.cons_zero,Fin.cons_succ]
    by_cases h : 1/2 + ε < empiricalTie w
    · simp only [h,ite_true,ih]
    by_cases g : empiricalTie w < 1/2 - ε
    · simp only [h,g,ite_false,ite_true,ih]
    simp only [h,g,ite_false,midpointBias,constant_event]


omit [DecidableEq X] in
theorem mode_event (p : Fin n → ProbDist X) (i : Fin n) (E : X → Prop) :
    eventMass (ProbDist.pi p) (fun w => E (w i)) = eventMass (p i) E := by
  let g (j : Fin n) (x : X) := if j = i ∧ ¬ E x then (0 : ℝ) else (p j).prob x
  have e (w : Fin n → X) : (if E (w i) then ∏ j, (p j).prob (w j) else 0) =
      ∏ j, g j (w j) := by
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro j _
      by_cases eq : j = i
      · simp [eq,g,h]
      simp [g,eq]
    · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h])).symm
  simp only [eventMass,ProbDist.pi,e]
  rw [← Fintype.prod_sum g,Finset.prod_eq_single i]
  · simp [g,ite_not]
  · intro j _ ne
    simp [g,ne,(p j).sum_eq_one]
  · simp

abbrev ArrayTape (n j : ℕ) := Fin n → Tape (trialCount j) j

def recordLaw (j : ℕ) : ProbDist (ArrayTape n j) :=
  ProbDist.pi (fun i => tapeLaw (initial i) (C.extra i) (trialCount j) (trialTolerance j) j fullBand)

def decodeTape (j : ℕ) (w : ArrayTape n j) : BiasVector n :=
  fun i => replay (trialTolerance j) j fullBand (w i)

theorem record_samples (j : ℕ) :
    Sampled initial C j (recordLaw initial C j) (decodeTape j) := by
  intro i bad
  unfold recordLaw decodeTape
  exact (mode_event _ i (fun r : Tape (trialCount j) j =>
    bad (replay (trialTolerance j) j fullBand r).val)).trans (replay_law _ _ _ _ _ _ _)


include long deep in
theorem recorded_horizon {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (design : M → Design d n) (seed : M → Fin n → LadderState ℕ)
    (bath : M → ThermalBath) (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (cal : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      (bath x).kT * (formRead (design x) u).2 = (formRead (design x) u).1)
    (flux : ∀ x, ∀ k ∈ fan hd, (formRead (design x) k).1 = (F.horizon x).deltaQ k)
    :
    (∀ x, Reads (seed x) (design x) (fun t => recordLaw (seed x) (design x) (steps t))
      (fun t => decodeTape (steps t)) steps depth (fan hd)
      (fun k => ((F.horizon x).deltaQ k,F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  exact sampled_horizon long deep hd F design seed bath temp cal flux
    (fun x t => recordLaw (seed x) (design x) (steps t))
    (fun _ t => decodeTape (steps t)) (fun x t => record_samples (seed x) (design x) (steps t))


/-- Entropy already present in a single first-round trial. -/
def firstEntropy (P : LadderState ℕ) (k : ℕ) :=
  shannonEntropy (gateTies P (centre_inside fullBand).1 (k+2) 0 0)

theorem first_positive (P : LadderState ℕ) (k : ℕ) : 0 < firstEntropy P k := by
  let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
  have e : p.prob true = (5/9 : ℝ)^(k+2) := by
    change tieRate P _ _ _ _ = _
    rw [tie_rate,collision_eq]
    norm_num [centre,fullBand]
  have h : 0 < p.prob true := by rw [e]; positivity
  have l : p.prob true < 1 := by
    rw [e]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  change 0 < ∑ w, Real.negMulLog (p.prob w)
  rw [Fintype.sum_bool]
  exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg (neg_neg_of_pos h) (Real.log_neg h l))
    (Real.negMulLog_nonneg (p.nonneg _) (p.prob_le_one _))

theorem first_marginal (P : LadderState ℕ) (k m j : ℕ) (ε : ℝ) :
    pushDist (fun t : Tape m (j+1) => t 0) (tapeLaw P k m ε (j+1) fullBand) =
      trialLaw P k 0 m 0 fullBand := by
  ext w
  rw [tapeLaw]
  simp only [pushDist,Finset.sum_filter]
  rw [tape_sum]
  simp only [Fin.cons_zero,← Finset.ite_sum_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [drawRow,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum]
  have norm (p : ProbDist (Tape m j)) : (∑ x : Tape m j, p.prob (fun i => x i)) = 1 := p.sum_eq_one
  rw [norm,mul_one]

theorem tape_floor (P : LadderState ℕ) (k m j : ℕ) (ε : ℝ) :
    m * firstEntropy P k ≤ shannonEntropy (tapeLaw P k m ε (j+1) fullBand) := by
  have h := shannonEntropy_push_le (fun t : Tape m (j+1) => t 0)
    (tapeLaw P k m ε (j+1) fullBand)
  rw [first_marginal,trialLaw,independentCopies,shannonEntropy_pi,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

def batchEntropy := ∑ i, firstEntropy (initial i) (C.extra i)

theorem batch_positive (hn : 0 < n) : 0 < batchEntropy initial C :=
  Finset.sum_pos (fun _ _ => first_positive _ _) ⟨⟨0,hn⟩,Finset.mem_univ _⟩

theorem record_floor {j : ℕ} (hj : 0 < j) :
    trialCount j * batchEntropy initial C ≤ shannonEntropy (recordLaw initial C j) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [batchEntropy,Finset.mul_sum,recordLaw,shannonEntropy_pi]
    exact Finset.sum_le_sum fun i _ => tape_floor _ _ _ _ _


theorem record_clear (bath : ThermalBath) {j : ℕ} (hj : 0 < j)
    {Z : Type} [Fintype Z] [DecidableEq Z] (keep : ArrayTape n j → Z)
    (blank : ArrayTape n j) {Q : ℝ}
    (clear : RecordRecovery.ClearGiven bath (recordLaw initial C j) id keep blank Q) :
    bath.kT * (trialCount j * batchEntropy initial C - Real.log (Fintype.card Z)) ≤ Q := by
  have inj : Function.Injective (fun w => (id w, keep w)) := fun _ _ e => congrArg Prod.fst e
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn] at clear
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (record_floor initial C hj)
    (shannonEntropy_le_log_card _)) bath.kT_pos.le).trans clear

theorem search_growth (hn : 0 < n) (bath : ThermalBath) (R : ℝ) :
    Tendsto (fun j : ℕ => bath.kT * (trialCount j * batchEntropy initial C - j * R))
      atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).comp
    (tendsto_add_atTop_nat 1)
  have g := h.atTop_mul_const (batch_positive initial C hn)
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop.const_mul_atTop bath.kT_pos)
  filter_upwards [g.eventually (eventually_ge_atTop (R+1))] with j hj
  change R+1 ≤ (8 : ℝ)^(j+1) * batchEntropy initial C at hj
  apply mul_le_mul_of_nonneg_left _ bath.kT_pos.le
  unfold trialCount
  push_cast
  have b := batch_positive initial C hn
  have hp : 0 < (8 : ℝ)^(j+1) * batchEntropy initial C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) j)]

include long in
theorem search_reset (hn : 0 < n) (bath : ThermalBath) (R : ℝ)
    {Z : ℝ → Type} [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
    (keep : ∀ t, ArrayTape n (steps t) → Z t) (blank : ∀ t, ArrayTape n (steps t))
    (Q : ℝ → ℝ)
    (size : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.log (Fintype.card (Z t)) ≤ steps t * R)
    (paid : ∀ᶠ t in 𝓝[≠] (0 : ℝ), RecordRecovery.ClearGiven bath
      (recordLaw initial C (steps t)) id (keep t) (blank t) (Q t)) :
    Tendsto Q (𝓝[≠] 0) atTop := by
  apply tendsto_atTop_mono' _ _ ((search_growth initial C hn bath R).comp long)
  filter_upwards [size,paid,long.eventually (eventually_gt_atTop 0)] with t cap clear pos
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left cap _) bath.kT_pos.le).trans
    (record_clear initial C bath pos (keep t) (blank t) clear)


def decision {m : ℕ} (ε : ℝ) (w : Fin m → Bool) : Option Bool :=
  if 1/2 + ε < empiricalTie w then some true
  else if empiricalTie w < 1/2 - ε then some false else none

theorem decision_suffices {m : ℕ} (ε : ℝ) (j : ℕ) (b : SearchBand) (t r : Tape m j)
    (same : ∀ i, decision ε (t i) = decision ε (r i)) :
    replay ε j b t = replay ε j b r := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    have e := same 0
    have tail (a : SearchBand) := ih a (fun i => t i.succ) (fun i => r i.succ)
      (fun i => same i.succ)
    unfold decision at e
    rw [replay,replay]
    split_ifs at * <;> first | contradiction | exact tail _ | rfl

abbrev Decisions (n j : ℕ) := Fin n → Fin j → Option Bool

def choices (j : ℕ) (w : ArrayTape n j) : Decisions n j :=
  fun i r => decision (trialTolerance j) (w i r)

theorem choices_recover {j : ℕ} (a b : ArrayTape n j) (h : choices j a = choices j b) :
    decodeTape j a = decodeTape j b := by
  funext i
  exact decision_suffices _ _ _ _ _ (fun r => congrFun (congrFun h i) r)

include long in
theorem choices_reset (hn : 0 < n) (bath : ThermalBath)
    (blank : ∀ t, ArrayTape n (steps t)) (Q : ℝ → ℝ)
    (paid : ∀ᶠ t in 𝓝[≠] (0 : ℝ), RecordRecovery.ClearGiven bath
      (recordLaw initial C (steps t)) id (choices (steps t)) (blank t) (Q t)) :
    Tendsto Q (𝓝[≠] 0) atTop := by
  refine search_reset initial C long hn bath (n * Real.log 3)
    (fun t => choices (steps t)) blank Q (Eventually.of_forall fun t => ?_) paid
  simp only [Decisions,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool,Nat.cast_pow,Real.log_pow]
  norm_num
  exact le_of_eq (by ring)

theorem copy_defers (bath : ThermalBath) (j : ℕ) (blank : ArrayTape n j) (D : ℝ) :
    (RecordRecovery.ClearGiven bath (recordLaw initial C j) id id blank 0 ∧
      RecordRecovery.ClearGiven bath (recordLaw initial C j) id (fun _ => ()) (id blank) D) ↔
      bath.kT * shannonEntropy (recordLaw initial C j) ≤ D := by
  rw [joint_ledger]
  have e : pushDist id (recordLaw initial C j) = recordLaw initial C j := pushDist_id' _
  simp [jointNow,jointLater,e]


/-- Preallocate one gate batch at each potential query, including
the branches that the actual search will never visit. -/
def Bank (m : ℕ) : ℕ → Type
  | 0 => Unit
  | j+1 => (Fin m → Bool) × Bank m j × Bank m j

instance bankFinite (m : ℕ) : (j : ℕ) → Fintype (Bank m j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j+1 => by
    letI := bankFinite m j
    exact inferInstanceAs (Fintype ((Fin m → Bool) × Bank m j × Bank m j))

def bankLaw (P : LadderState ℕ) (k m : ℕ) : (j : ℕ) → SearchBand → ProbDist (Bank m j)
  | 0, _ => ProbDist.pointMass (Ω := Unit) ()
  | j+1, b => (trialLaw P k 0 m 0 b).prod
      ((bankLaw P k m j (upperBand b)).prod (bankLaw P k m j (lowerBand b)))

def queryBank {m : ℕ} (ε : ℝ) : (j : ℕ) → Bank m j → Tape m j
  | 0, _ => fun _ _ => false
  | j+1, x =>
    let z : (Fin m → Bool) × Bank m j × Bank m j := x
    Fin.cons z.1 (if 1/2 + ε < empiricalTie z.1 then queryBank ε j z.2.1
      else if empiricalTie z.1 < 1/2 - ε then queryBank ε j z.2.2
      else fun _ _ => false)

omit [DecidableEq X] in
theorem product_event {Z : Type} [Fintype Z] (p : ProbDist X) (q : ProbDist Z)
    (E : X × Z → Prop) :
    eventMass (p.prod q) E = ∑ x, p.prob x * eventMass q (fun z => E (x,z)) := by
  simp only [eventMass,ProbDist.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_ite,mul_zero]

omit [DecidableEq X] in
theorem left_event {Z : Type} [Fintype Z] (p : ProbDist X) (q : ProbDist Z) (E : X → Prop) :
    eventMass (p.prod q) (fun w => E w.1) = eventMass p E := by
  rw [product_event]
  simp only [constant_event,mul_ite,mul_one,mul_zero]
  rfl

omit [DecidableEq X] in
theorem right_event {Z : Type} [Fintype Z] (p : ProbDist X) (q : ProbDist Z) (E : Z → Prop) :
    eventMass (p.prod q) (fun w => E w.2) = eventMass q E := by
  rw [product_event]
  change (∑ x, p.prob x * eventMass q E) = _
  rw [← Finset.sum_mul,p.sum_eq_one,one_mul]

theorem point_event (x : X) (E : X → Prop) :
    eventMass (ProbDist.pointMass x) E = if E x then 1 else 0 := by
  unfold eventMass
  rw [Finset.sum_eq_single x]
  · simp [ProbDist.pointMass]
  · intro y _ h
    simp [ProbDist.pointMass,h]
  · simp

theorem bank_events (P : LadderState ℕ) (k m : ℕ) (ε : ℝ) (j : ℕ)
    (b : SearchBand) (E : Tape m j → Prop) :
    eventMass (bankLaw P k m j b) (fun z => E (queryBank ε j z)) =
      eventMass (tapeLaw P k m ε j b) E := by
  induction j generalizing b with
  | zero =>
    rw [tapeLaw,point_event]
    exact constant_event (bankLaw P k m 0 b) (E (fun _ _ => false))
  | succ j ih =>
    rw [bankLaw,tapeLaw,draw_event]
    refine (product_event (trialLaw P k 0 m 0 b)
      ((bankLaw P k m j (upperBand b)).prod (bankLaw P k m j (lowerBand b)))
      (fun z => E (queryBank ε (j+1) z))).trans ?_
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    simp only [queryBank]
    by_cases h : 1/2 + ε < empiricalTie w
    · simp only [h,ite_true]
      exact (left_event _ _ (fun z => E (Fin.cons w (queryBank ε j z)))).trans
        (ih _ (fun r => E (Fin.cons w r)))
    by_cases g : empiricalTie w < 1/2 - ε
    · simp only [h,g,ite_false,ite_true]
      exact (right_event _ _ (fun z => E (Fin.cons w (queryBank ε j z)))).trans
        (ih _ (fun r => E (Fin.cons w r)))
    simp only [h,g,ite_false,constant_event,point_event]


abbrev Forest (n j : ℕ) := Fin n → Bank (trialCount j) j

def forestLaw (j : ℕ) : ProbDist (Forest n j) :=
  ProbDist.pi (fun i => bankLaw (initial i) (C.extra i) (trialCount j) j fullBand)

def visit (j : ℕ) (z : Forest n j) : ArrayTape n j :=
  fun i => queryBank (trialTolerance j) j (z i)

omit [DecidableEq X] in
theorem map_product {Z : Type} [Fintype Z] [DecidableEq Z] (p : Fin n → ProbDist X)
    (f : X → Z) :
    pushDist (fun w i => f (w i)) (ProbDist.pi p) =
      ProbDist.pi (fun i => pushDist f (p i)) := by
  ext y
  let g (i : Fin n) (x : X) := if f x = y i then (p i).prob x else 0
  have e (w : Fin n → X) : (if (fun i => f (w i)) = y then ∏ i, (p i).prob (w i) else 0) =
      ∏ i, g i (w i) := by
    split_ifs with h
    · exact Finset.prod_congr rfl fun i _ => (ite_eq_left_iff.mpr (fun z => (z (congrFun h i)).elim)).symm
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,hi])).symm
  simp only [pushDist,ProbDist.pi,Finset.sum_filter,e]
  exact (Fintype.prod_sum g).symm

omit [DecidableEq X] in
theorem singleton_event (p : ProbDist X) (x : X) :
    eventMass p (fun y => y = x) = p.prob x := by
  unfold eventMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

omit [DecidableEq X] in
theorem mapped_event {Z : Type} [Fintype Z] [DecidableEq Z] (p : ProbDist X)
    (f : X → Z) (E : Z → Prop) :
    eventMass p (fun x => E (f x)) = eventMass (pushDist f p) E := by
  have split (y : Z) : (if E y then (pushDist f p).prob y else 0) =
      ∑ x, if E y then (if f x = y then p.prob x else 0) else 0 := by
    by_cases h : E y <;> simp [h,pushDist_prob,Finset.sum_filter]
  unfold eventMass
  simp only [split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (f z)]
  · simp
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem visit_law (j : ℕ) :
    pushDist (visit j) (forestLaw initial C j) = recordLaw initial C j := by
  unfold forestLaw visit recordLaw
  rw [map_product]
  congr 1
  funext i
  ext w
  have e := bank_events (initial i) (C.extra i) (trialCount j) (trialTolerance j) j
    fullBand (fun t => t = w)
  rw [mapped_event _ _ (fun t => t = w),singleton_event,singleton_event] at e
  exact e

abbrev SearchState (n j : ℕ) := Forest n j × ArrayTape n j × Decisions n j

def scratchStep (j : ℕ) (blank : ArrayTape n j) (x : SearchState n j) : SearchState n j :=
  (x.1,Equiv.swap blank (visit j x.1) x.2.1,x.2.2)

def retainStep (j : ℕ) (empty : Decisions n j) (x : SearchState n j) : SearchState n j :=
  (x.1,x.2.1,Equiv.swap empty (choices j x.2.1) x.2.2)

def computeChoices (j : ℕ) (blank : ArrayTape n j) (empty : Decisions n j)
    (x : SearchState n j) :=
  scratchStep j blank (retainStep j empty (scratchStep j blank x))

theorem compute_reverse (j : ℕ) (blank : ArrayTape n j) (empty : Decisions n j) :
    Function.Involutive (computeChoices j blank empty) := by
  rintro ⟨z,t,a⟩
  simp [computeChoices,scratchStep,retainStep]

theorem compute_clean (j : ℕ) (blank : ArrayTape n j) (empty : Decisions n j)
    (z : Forest n j) :
    computeChoices j blank empty (z,blank,empty) = (z,blank,choices j (visit j z)) := by
  simp [computeChoices,scratchStep,retainStep]


def readChoices : (j : ℕ) → SearchBand → (Fin j → Option Bool) → Set.Ioo (0 : ℝ) 1
  | 0, b, _ => midpointBias b
  | j+1, b, r =>
    match r 0 with
    | some true => readChoices j (upperBand b) (fun i => r i.succ)
    | some false => readChoices j (lowerBand b) (fun i => r i.succ)
    | none => midpointBias b

theorem read_replay {m : ℕ} (ε : ℝ) (j : ℕ) (b : SearchBand) (t : Tape m j) :
    readChoices j b (fun i => decision ε (t i)) = replay ε j b t := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    rw [readChoices,replay]
    unfold decision
    split_ifs <;> first | rfl | exact ih _ (fun i => t i.succ)

def controllerBias (j : ℕ) (blank : ArrayTape n j) (empty : Decisions n j)
    (z : Forest n j) : BiasVector n :=
  fun i => readChoices j fullBand ((computeChoices j blank empty (z,blank,empty)).2.2 i)

theorem controller_samples (j : ℕ) (blank : ArrayTape n j) (empty : Decisions n j) :
    Sampled initial C j (forestLaw initial C j) (controllerBias j blank empty) := by
  have eq (z : Forest n j) : controllerBias j blank empty z = decodeTape j (visit j z) := by
    funext i
    unfold controllerBias
    rw [compute_clean]
    exact read_replay _ _ _ _
  intro i bad
  simp only [eq]
  have e := record_samples initial C j i bad
  rw [← visit_law] at e
  exact (mapped_event _ (visit j) (fun w => bad (decodeTape j w i).val)).trans e

theorem source_floor {j : ℕ} (hj : 0 < j) :
    trialCount j * batchEntropy initial C ≤ shannonEntropy (forestLaw initial C j) := by
  have h := shannonEntropy_push_le (visit j) (forestLaw initial C j)
  rw [visit_law] at h
  exact (record_floor initial C hj).trans h


include long deep in
theorem controller_horizon {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (design : M → Design d n) (seed : M → Fin n → LadderState ℕ)
    (bath : M → ThermalBath) (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (cal : ∀ x, ∃ u i, (design x).row i ⬝ᵥ u ≠ 0 ∧
      (bath x).kT * (formRead (design x) u).2 = (formRead (design x) u).1)
    (flux : ∀ x, ∀ k ∈ fan hd, (formRead (design x) k).1 = (F.horizon x).deltaQ k)
    (blank : ∀ t, ArrayTape n (steps t)) (empty : ∀ t, Decisions n (steps t)) :
    (∀ x, Reads (seed x) (design x) (fun t => forestLaw (seed x) (design x) (steps t))
      (fun t => controllerBias (steps t) (blank t) (empty t)) steps depth (fan hd)
      (fun k => ((F.horizon x).deltaQ k,F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  exact sampled_horizon long deep hd F design seed bath temp cal flux
    (fun x t => forestLaw (seed x) (design x) (steps t))
    (fun _ t => controllerBias (steps t) (blank t) (empty t))
    (fun x t => controller_samples (seed x) (design x) (steps t) (blank t) (empty t))


theorem reuse_correlated (hn : 0 < n) {j : ℕ} (hj : 0 < j) :
    pushDist (fun z : Forest n j => fun _ : Fin 2 => visit j z) (forestLaw initial C j) ≠
      independentCopies 2 (recordLaw initial C j) := by
  have eq : pushDist (fun z : Forest n j => fun _ : Fin 2 => visit j z) (forestLaw initial C j) =
      sharedCopies 2 (recordLaw initial C j) := by
    rw [sharedCopies,← visit_law,pushDist_pushDist]
    rfl
  rw [eq]
  intro h
  obtain ⟨a,b⟩ := copy_prices (recordLaw initial C j) (0 : Fin 2)
  rw [h,a] at b
  have pos : 0 < shannonEntropy (recordLaw initial C j) :=
    lt_of_lt_of_le (mul_pos (by unfold trialCount; positivity) (batch_positive initial C hn))
      (record_floor initial C hj)
  norm_num at b
  linarith


section CyclicSupply
open scoped Fin.NatCast

variable {r : ℕ} [NeZero r]

/-- A reversible rotation of the supply. Read slot zero before each rotation. -/
def supplyStep {A : Type} (v : Fin r) : Equiv.Perm (Fin r → A) where
  toFun z i := z (i + v)
  invFun z i := z (i - v)
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp

theorem advance_iterate {A : Type} (v : Fin r) (z : Fin r → A) (t : ℕ) (i : Fin r) :
    ((supplyStep v)^[t] z) i = z (i + t • v) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change ((supplyStep v)^[t] z) (i + v) = _
    rw [ih,add_assoc,add_comm v,add_smul,one_smul]

theorem supply_period {A : Type} (v : Fin r) (unit : v = 1 ∨ v = -1) (z : Fin r → A) :
    (supplyStep v)^[r] z = z := by
  funext i
  rw [advance_iterate]
  rcases unit with rfl | rfl <;> simp [nsmul_one]

def cycleRead {A Z : Type} (v : Fin r) (read : A → Z) (z : Fin r → A) (t : Fin r) :=
  read (((supplyStep v)^[t.val] z) 0)

omit [DecidableEq X] in
theorem cycle_law {Z : Type} [Fintype Z] [DecidableEq Z] (p : ProbDist X)
    (read : X → Z) (v : Fin r) (unit : v = 1 ∨ v = -1) :
    pushDist (cycleRead v read) (independentCopies r p) =
      independentCopies r (pushDist read p) := by
  let e : Equiv.Perm (Fin r) := if v = 1 then Equiv.refl _ else Equiv.neg _
  have addr (t : Fin r) : (0 : Fin r) + t.val • v = e t := by
    have eq : (t.val : Fin r) = t := by ext; simp
    rw [zero_add]
    by_cases h : v = 1
    · simp [e,h,nsmul_one,eq]
    have he : e = Equiv.neg _ := ite_eq_right h
    rw [he,unit.resolve_left h,smul_neg,nsmul_one,eq]
    rfl
  ext y
  let g (i : Fin r) (x : X) := if read x = y (e.symm i) then p.prob x else 0
  have prod (w : Fin r → X) : (if cycleRead v read w = y then ∏ i, p.prob (w i) else 0) =
      ∏ i, g i (w i) := by
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro i _
      have a := congrFun h (e.symm i)
      simp only [cycleRead,advance_iterate,addr,Equiv.apply_symm_apply] at a
      simp [g,a]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      simp only [cycleRead,advance_iterate,addr] at hi
      exact (Finset.prod_eq_zero (Finset.mem_univ (e i)) (by simp [g,hi])).symm
  simp only [pushDist,independentCopies,ProbDist.pi,Finset.sum_filter,prod]
  rw [← Fintype.prod_sum g]
  exact e.symm.prod_comp (fun i => ∑ x, if read x = y i then p.prob x else 0)

theorem cycle_records (j : ℕ) (v : Fin r) (unit : v = 1 ∨ v = -1) :
    pushDist (cycleRead v (visit j)) (independentCopies r (forestLaw initial C j)) =
      independentCopies r (recordLaw initial C j) := by
  rw [cycle_law _ _ _ unit,visit_law]

end CyclicSupply


omit [DecidableEq X] in
theorem independent_budget {Z : Type} [Fintype Z] [DecidableEq Z] (p : ProbDist X)
    (q : ProbDist Z) {m : ℕ} (f : X → Fin m → Z)
    (law : pushDist f p = independentCopies m q) :
    m * shannonEntropy q ≤ shannonEntropy p := by
  have a := shannonEntropy_push_le f p
  rw [law,independentCopies,shannonEntropy_pi,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at a
  exact a

theorem sharp_budget {r : ℕ} [NeZero r] (j : ℕ) (v : Fin r) (unit : v = 1 ∨ v = -1) :
    let p := independentCopies r (recordLaw initial C j)
    pushDist (cycleRead v id) p = p ∧
    shannonEntropy p = r * shannonEntropy (recordLaw initial C j) := by
  intro p
  refine ⟨?_,(copy_prices _ (0 : Fin r)).1⟩
  have eq : pushDist id (recordLaw initial C j) = recordLaw initial C j := pushDist_id' _
  rw [cycle_law _ _ _ unit,eq]

theorem atom_gap (p : ProbDist X) (pos : 0 < shannonEntropy p) (x : X) :
    p.prob x < 1 := by
  by_contra! h
  have e : p.prob x = 1 := le_antisymm (p.prob_le_one _) h
  have same : p = ProbDist.pointMass x := by
    ext y
    by_cases b : y = x
    · simp [b,e,ProbDist.pointMass]
    have g := Finset.sum_erase_add _ p.prob (Finset.mem_univ x)
    rw [p.sum_eq_one,e] at g
    have l := Finset.single_le_sum (f := p.prob) (fun z _ => p.nonneg z)
      (Finset.mem_erase.mpr ⟨b,Finset.mem_univ y⟩)
    simp only [ProbDist.pointMass,ite_eq_right b]
    linarith [p.nonneg y]
  rw [same,shannonEntropy_pointMass] at pos
  exact lt_irrefl _ pos

omit [DecidableEq X] in
theorem image_mass {Z : Type} [Fintype Z] (p : ProbDist Z)
    (f : X → Z) :
    eventMass p (fun y => ∃ x, f x = y) ≤ ∑ x, p.prob (f x) := by
  have rhs (x : X) := singleton_event p (f x)
  simp_rw [← rhs]
  unfold eventMass
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  apply Finset.sum_le_sum
  intro y _
  have g (x : X) (_ : x ∈ Finset.univ) : 0 ≤ if y = f x then p.prob y else 0 := by
    split <;> first | exact p.nonneg _ | exact le_rfl
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    have l := Finset.single_le_sum g (Finset.mem_univ x)
    rwa [ite_eq_left hx.symm] at l
  exact Finset.sum_nonneg g

omit [DecidableEq X] in
theorem finite_support_limit {Z : Type} [Fintype Z] [DecidableEq Z] (p : ProbDist Z)
    (pos : 0 < shannonEntropy p) (f : ∀ m : ℕ, X → Fin m → Z) :
    Tendsto (fun m => eventMass (independentCopies m p) (fun y => ∃ x, f m x = y))
      atTop (𝓝 0) := by
  have ne : Nonempty Z := Fintype.card_pos_iff.mp (by exact_mod_cast p.card_pos_real)
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ p.prob Finset.univ_nonempty
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (p.nonneg z) (atom_gap p pos z)).const_mul
    (Fintype.card X : ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro m
    apply Finset.sum_nonneg
    intro w _
    split <;> first | exact (independentCopies m p).nonneg _ | exact le_rfl
  intro m
  refine (image_mass _ (f m)).trans ?_
  calc
    _ ≤ ∑ _ : X, (p.prob z)^m := by
      apply Finset.sum_le_sum
      intro x _
      change ∏ i : Fin m, p.prob (f m x i) ≤ _
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => p.prob (f m x i))
        (g := fun _ => p.prob z) (fun _ _ => p.nonneg _) (fun _ _ => hz _ (Finset.mem_univ _))
    _ = _ := by simp


omit [DecidableEq X] in
theorem finite_separation {Z : Type} [Fintype Z] [DecidableEq Z] (p : ProbDist Z)
    (pos : 0 < shannonEntropy p) (law : ProbDist X) (f : ∀ m : ℕ, X → Fin m → Z) :
    Tendsto (fun m => eventMass (pushDist (f m) law) (fun y => ∃ x, f m x = y) -
      eventMass (independentCopies m p) (fun y => ∃ x, f m x = y)) atTop (𝓝 1) := by
  have full (m : ℕ) : eventMass (pushDist (f m) law) (fun y => ∃ x, f m x = y) = 1 := by
    rw [← mapped_event]
    unfold eventMass
    exact (Finset.sum_congr rfl fun x _ => ite_eq_left (show ∃ z, f m z = f m x from
      ⟨x,rfl⟩)).trans law.sum_eq_one
  simp only [full]
  simpa only [sub_zero] using (finite_support_limit p pos f).const_sub 1

omit [DecidableEq X] in
theorem record_separation (hn : 0 < n) {j : ℕ} (hj : 0 < j) (law : ProbDist X)
    (f : ∀ m : ℕ, X → Fin m → ArrayTape n j) :
    Tendsto (fun m => eventMass (pushDist (f m) law) (fun y => ∃ x, f m x = y) -
      eventMass (independentCopies m (recordLaw initial C j)) (fun y => ∃ x, f m x = y))
      atTop (𝓝 1) := by
  exact finite_separation _ (lt_of_lt_of_le
    (mul_pos (by unfold trialCount; positivity) (batch_positive initial C hn))
    (record_floor initial C hj)) law f


section Direction

variable {r : ℕ} [NeZero r] {A M : Type}

/-- The controller may remember, overwrite, pause or choose a stride.
The sign of the physical advance is hidden from the program. -/
abbrev Program (M A : Type) := M → A → M × A × ℕ

abbrev Device (r : ℕ) (M A : Type) := M × (Fin r → A)

def reflectRing (r : ℕ) [NeZero r] : Equiv.Perm (Device r M A) where
  toFun x := (x.1,fun i => x.2 (-i))
  invFun x := (x.1,fun i => x.2 (-i))
  left_inv x := by simp
  right_inv x := by simp

def operate (P : Program M A) (v : Fin r) (x : Device r M A) : Device r M A :=
  let u := P x.1 (x.2 0)
  (u.1,supplyStep (u.2.2 • v) (Function.update x.2 0 u.2.1))

theorem operate_reflect (P : Program M A) (v : Fin r) (x : Device r M A) :
    operate P (-v) (reflectRing r x) = reflectRing r (operate P v x) := by
  apply Prod.ext
  · simp [operate,reflectRing]
  funext i
  simp only [operate,reflectRing,Equiv.coe_fn_mk,neg_zero,supplyStep,smul_neg]
  simp [Function.update_apply,← sub_eq_add_neg,sub_eq_zero,neg_add_eq_zero]
  rw [sub_eq_add_neg,add_comm _ (-i)]

theorem feedback_reflect (P : Program M A) (v : Fin r) (x : Device r M A) (t : ℕ) :
    (operate P (-v))^[t] (reflectRing r x) = reflectRing r ((operate P v)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,operate_reflect]

def visibleTrace (P : Program M A) (v : Fin r) (x : Device r M A) (t : ℕ) :=
  let y := (operate P v)^[t] x
  (y.1,y.2 0)

theorem trace_reflect (P : Program M A) (v : Fin r) (x : Device r M A) :
    visibleTrace P (-v) (reflectRing r x) = visibleTrace P v x := by
  funext t
  simp only [visibleTrace,feedback_reflect]
  simp [reflectRing]

variable [Fintype M] [Fintype A]

def directionGap (p : ProbDist (Device r M A)) :=
  ∑ x, max (p.prob x - p.prob (reflectRing r x)) 0

def advantage (p : ProbDist (Device r M A)) (P : Program M A) (v : Fin r)
    (test : (ℕ → M × A) → Prop) :=
  eventMass p (fun x => test (visibleTrace P v x)) -
    eventMass p (fun x => test (visibleTrace P (-v) x))

theorem advantage_sum (p : ProbDist (Device r M A)) (P : Program M A) (v : Fin r)
    (test : (ℕ → M × A) → Prop) :
    advantage p P v test = ∑ x, if test (visibleTrace P v x)
      then p.prob x - p.prob (reflectRing r x) else 0 := by
  unfold advantage eventMass
  conv_lhs => rhs; rw [← Equiv.sum_comp (reflectRing r)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [trace_reflect]
  split <;> simp

theorem feedback_bound (p : ProbDist (Device r M A)) (P : Program M A) (v : Fin r)
    (test : (ℕ → M × A) → Prop) :
    advantage p P v test ≤ directionGap p := by
  rw [advantage_sum]
  exact Finset.sum_le_sum fun x _ => by split <;> first | exact le_max_left _ _ | exact le_max_right _ _

theorem feedback_balanced (p : ProbDist (Device r M A)) (P : Program M A) (v : Fin r)
    (symm : ∀ x, p.prob (reflectRing r x) = p.prob x)
    (test : (ℕ → M × A) → Prop) :
    advantage p P v test = 0 := by
  rw [advantage_sum]
  simp [symm]

theorem independent_feedback (p : ProbDist A) (memory : ProbDist M)
    (P : Program M A) (v : Fin r) (test : (ℕ → M × A) → Prop) :
    advantage (memory.prod (independentCopies r p)) P v test = 0 := by
  apply feedback_balanced
  intro x
  exact congrArg (memory.prob x.1 * ·)
    (Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (x.2 i)))


def passive : Program M A := fun m a => (m,a,1)

omit [Fintype M] [Fintype A] in
theorem passive_move (v : Fin r) (x : Device r M A) (t : ℕ) :
    (operate passive v)^[t] x = (x.1,(supplyStep v)^[t] x.2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (supplyStep v)]
    simp [operate,passive]

def inspect (r : ℕ) (tr : ℕ → M × A) : Device r M A :=
  ((tr 0).1,fun i => (tr i.val).2)

open scoped Fin.NatCast in
omit [Fintype M] [Fintype A] in
theorem inspect_passive (x : Device r M A) :
    inspect r (visibleTrace passive 1 x) = x := by
  apply Prod.ext
  · rfl
  funext i
  simp [inspect,visibleTrace,passive_move,advance_iterate,nsmul_one]

def directionTest (p : ProbDist (Device r M A)) (tr : ℕ → M × A) :=
  p.prob (reflectRing r (inspect r tr)) < p.prob (inspect r tr)

theorem direction_optimal (p : ProbDist (Device r M A)) :
    advantage p passive 1 (directionTest p) = directionGap p := by
  rw [advantage_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [directionTest,inspect_passive]
  split
  · rename_i h
    exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · rename_i h
    exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm

theorem direction_iff (p : ProbDist (Device r M A)) :
    (∀ P test, advantage p P 1 test = 0) ↔ ∀ x, p.prob (reflectRing r x) = p.prob x := by
  constructor
  · intro h
    have zero := (direction_optimal p).symm.trans (h _ _)
    have le (x : Device r M A) : p.prob x ≤ p.prob (reflectRing r x) := by
      have b : max (p.prob x - p.prob (reflectRing r x)) 0 ≤ directionGap p :=
        Finset.single_le_sum (f := fun z => max (p.prob z - p.prob (reflectRing r z)) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
      rw [zero] at b
      exact sub_nonpos.mp ((le_max_left _ _).trans b)
    intro x
    exact le_antisymm (by simpa [reflectRing] using le (reflectRing r x)) (le x)
  exact fun h P test => feedback_balanced p P 1 h test


variable [DecidableEq A]

def referenced (r : ℕ) [NeZero r] (p : ProbDist A) : ProbDist (Device r A A) :=
  pushDist (fun z : Fin r → A => (z 1,z)) (independentCopies r p)

theorem reference_marginals (r : ℕ) [NeZero r] (p : ProbDist A) :
    pushDist Prod.fst (referenced r p) = p ∧
    pushDist Prod.snd (referenced r p) = independentCopies r p := by
  unfold referenced
  rw [pushDist_pushDist,pushDist_pushDist]
  exact ⟨(copy_marginals p (1 : Fin r)).1,pushDist_id' _⟩

omit [NeZero r] in
theorem pair_match (p : ProbDist A) (i j : Fin r) (ne : i ≠ j) :
    eventMass (independentCopies r p) (fun z => z i = z j) = ∑ a, p.prob a ^ 2 := by
  let g (a : A) (k : Fin r) (x : A) :=
    if (k = i ∨ k = j) ∧ x ≠ a then (0 : ℝ) else p.prob x
  have e (z : Fin r → A) (a : A) :
      (if z i = a ∧ z j = a then ∏ k, p.prob (z k) else 0) = ∏ k, g a k (z k) := by
    split
    · rename_i h
      apply Finset.prod_congr rfl
      intro k _
      by_cases hi : k = i
      · simp [g,hi,h]
      by_cases hj : k = j
      · simp [g,hj,h]
      simp [g,hi,hj]
    · rename_i h
      by_cases hi : z i = a
      · have hj : z j ≠ a := fun hj => h ⟨hi,hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g,hj])).symm
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,hi])).symm
  have mass (z : Fin r → A) :
      (if z i = z j then ∏ k, p.prob (z k) else 0) =
        ∑ a, ∏ k, g a k (z k) := by
    simp_rw [← e]
    rw [Finset.sum_eq_single (z j)]
    · simp
    · intro a _ h
      simp [Ne.symm h]
    · simp
  unfold eventMass
  trans ∑ z : Fin r → A, ∑ a, ∏ k, g a k (z k)
  · apply Finset.sum_congr rfl
    intro z _
    rw [← mass]
    by_cases h : z i = z j <;> simp [h,independentCopies,ProbDist.pi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_sum (g a),← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_single j]
  · simp [g,ite_not,sq]
  · intro k hk hj
    simp [g,(Finset.mem_erase.mp hk).1,hj,p.sum_eq_one]
  · simp [ne.symm]

def matchesRef (tr : ℕ → A × A) := (tr 0).1 = (tr 1).2

theorem reference_gap (p : ProbDist A) (ne : (1 : Fin r) ≠ -1) :
    advantage (referenced r p) passive 1 matchesRef = 1 - ∑ a, p.prob a ^ 2 := by
  rw [advantage,referenced,← mapped_event,← mapped_event]
  simp only [matchesRef,visibleTrace,passive_move,advance_iterate,zero_smul,one_smul,zero_add]
  rw [pair_match p _ _ ne]
  simp [eventMass,ProbDist.sum_eq_one]


theorem reference_positive (p : ProbDist A) (pos : 0 < shannonEntropy p)
    (ne : (1 : Fin r) ≠ -1) :
    0 < advantage (referenced r p) passive 1 matchesRef := by
  rw [reference_gap p ne,sub_pos]
  have support : ∃ a, 0 < p.prob a := by
    by_contra! h
    have e := Finset.sum_nonpos (s := Finset.univ) (fun a _ => h a)
    rw [p.sum_eq_one] at e
    norm_num at e
  obtain ⟨a,ha⟩ := support
  refine lt_of_lt_of_eq (b := ∑ x, p.prob x) ?_ p.sum_eq_one
  apply Finset.sum_lt_sum
  · intro x _
    rw [sq]
    exact mul_le_of_le_one_right (p.nonneg x) (p.prob_le_one x)
  exact ⟨a,Finset.mem_univ _,by rw [sq]; exact mul_lt_of_lt_one_right ha (atom_gap p pos a)⟩

theorem calibration_direction (hn : 0 < n) {j : ℕ} (hj : 0 < j) (ne : (1 : Fin r) ≠ -1) :
    let p := pushDist (visit j) (forestLaw initial C j)
    (∀ (P : Program (ArrayTape n j) (ArrayTape n j)) test,
      advantage (p.prod (independentCopies r p)) P 1 test = 0) ∧
    pushDist Prod.fst (referenced r p) = p ∧
    pushDist Prod.snd (referenced r p) = independentCopies r p ∧
    0 < advantage (referenced r p) passive 1 matchesRef := by
  intro p
  refine ⟨fun P test => independent_feedback p p P _ test,
    (reference_marginals r p).1,(reference_marginals r p).2,reference_positive p ?_ ne⟩
  unfold p
  rw [visit_law]
  exact lt_of_lt_of_le (mul_pos (by unfold trialCount; positivity) (batch_positive initial C hn))
    (record_floor initial C hj)


/-- Translate by -v, apply the controlled memory transposition at
the contact, then translate by -v again. -/
def contactMove (blank : A) (v : Fin r) (x : Device r A A) : Device r A A :=
  (Equiv.swap blank (x.2 (-v)) x.1,supplyStep (-v) (supplyStep (-v) x.2))

omit [Fintype A] in
theorem contact_undo (blank : A) (v : Fin r) (x : Device r A A) :
    contactMove blank (-v) (contactMove blank v x) = x := by
  simp [contactMove,supplyStep]

def contactPerm (blank : A) (v : Fin r) : Equiv.Perm (Device r A A) where
  toFun := contactMove blank v
  invFun := contactMove blank (-v)
  left_inv := contact_undo blank v
  right_inv x := by simpa using contact_undo blank (-v) x

omit [Fintype A] in
theorem contact_mirror (blank : A) (v : Fin r) (x : Device r A A) :
    (contactPerm blank v).symm (reflectRing r x) =
      reflectRing r (contactPerm blank v x) := by
  apply Prod.ext
  · simp [contactPerm,contactMove,reflectRing]
  funext i
  simp [contactPerm,contactMove,reflectRing,supplyStep,add_comm,add_assoc,add_left_comm]

omit [Fintype A] in
theorem contact_reverse (blank : A) (v : Fin r) (x : Device r A A) (t : ℕ) :
    ((contactPerm blank v).symm)^[t] (reflectRing r x) =
      reflectRing r ((contactPerm blank v)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,contact_mirror]

omit [Fintype A] in
theorem contact_ready (blank : A) (v : Fin r) (z : Fin r → A) :
    contactPerm blank v (blank,z) =
      let w := supplyStep (-v) (supplyStep (-v) z)
      (w v,w) := by
  simp [contactPerm,contactMove,supplyStep]

theorem supply_invariant (p : ProbDist A) (v : Fin r) :
    pushDist (supplyStep v) (independentCopies r p) = independentCopies r p := by
  ext w
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single ((supplyStep v).symm w)]
  · simp only [Equiv.apply_symm_apply,ite_true]
    exact Equiv.prod_comp (Equiv.subRight v) (fun i => p.prob (w i))
  · intro y _ h
    exact ite_eq_right (fun e => h ((supplyStep v).eq_symm_apply.mpr e))
  · simp

def readyLaw (r : ℕ) (p : ProbDist A) (blank : A) :=
  pushDist (fun z => (blank,z)) (independentCopies r p)

theorem contact_law (p : ProbDist A) (blank : A) (v : Fin r) :
    pushDist (contactPerm blank v) (readyLaw r p blank) =
      pushDist (fun z : Fin r → A => (z v,z)) (independentCopies r p) := by
  have inv := supply_invariant p (-v)
  calc
    _ = pushDist (fun z : Fin r → A => (z v,z))
        (pushDist (supplyStep (-v)) (pushDist (supplyStep (-v)) (independentCopies r p))) := by
      rw [readyLaw,pushDist_pushDist,pushDist_pushDist,pushDist_pushDist]
      exact congrArg (fun f => pushDist f (independentCopies r p)) (funext (contact_ready blank v))
    _ = _ := by rw [inv,inv]


def headTrace (U : Equiv.Perm (Device r A A)) (x : Device r A A) (t : ℕ) :=
  let y := U^[t] x
  (y.1,y.2 0)

omit [Fintype A] in
theorem head_reflected (blank : A) (v : Fin r) (z : Fin r → A) :
    headTrace (contactPerm blank v).symm (blank,fun i => z (-i)) =
      headTrace (contactPerm blank v) (blank,z) := by
  funext t
  change headTrace (contactPerm blank v).symm (reflectRing r (blank,z)) t = _
  simp only [headTrace,contact_reverse]
  simp [reflectRing]

theorem local_balance (p : ProbDist A) (blank : A) (v : Fin r)
    (test : (ℕ → A × A) → Prop) :
    eventMass (readyLaw r p blank) (fun x => test (headTrace (contactPerm blank v) x)) =
    eventMass (readyLaw r p blank) (fun x => test (headTrace (contactPerm blank v).symm x)) := by
  rw [readyLaw,← mapped_event,← mapped_event]
  unfold eventMass
  conv_rhs => rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.neg (Fin r)) (Equiv.refl A))]
  apply Finset.sum_congr rfl
  intro z _
  have same : (independentCopies r p).prob (fun i => z (-i)) = (independentCopies r p).prob z :=
    Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
  change (if test (headTrace (contactPerm blank v) (blank,z)) then _ else _) =
    if test (headTrace (contactPerm blank v).symm (blank,fun i => z (-i))) then
      (independentCopies r p).prob (fun i => z (-i)) else 0
  rw [head_reflected,same]

theorem oriented_probe (p : ProbDist A) (blank : A) (ne : (1 : Fin r) ≠ -1) :
    let U := contactPerm blank (1 : Fin r)
    let q := readyLaw r p blank
    let test := fun x : Device r A A => x.1 = x.2 1
    eventMass (pushDist U q) test - eventMass (pushDist U.symm q) test =
      1 - ∑ a, p.prob a ^ 2 := by
  have inv : (contactPerm blank (1 : Fin r)).symm = contactPerm blank (-1 : Fin r) := by
    ext x <;> rfl
  dsimp only
  rw [inv,contact_law,contact_law,← mapped_event,← mapped_event]
  change eventMass (independentCopies r p) (fun z => z 1 = z 1) -
    eventMass (independentCopies r p) (fun z => z (-1) = z 1) = _
  rw [pair_match p _ _ ne.symm]
  simp [eventMass,ProbDist.sum_eq_one]

theorem contact_price (p : ProbDist A) (blank : A) (v : Fin r) (bath : ThermalBath) (Q : ℝ) :
    let q := pushDist (contactPerm blank v) (readyLaw r p blank)
    (RecordRecovery.ClearGiven bath q Prod.fst (fun x => x.2 v) blank Q ↔ 0 ≤ Q) ∧
    (RecordRecovery.ClearGiven bath q Prod.fst (fun _ => ()) blank Q ↔
      bath.kT * shannonEntropy p ≤ Q) := by
  dsimp only
  rw [contact_law,RecordRecovery.clear_given_iff,RecordRecovery.clear_given_iff,
    pushDist_const,shannonEntropy_pointMass,pushDist_pushDist,pushDist_pushDist,pushDist_pushDist]
  have e := (copy_marginals p v).1
  have first := shannonEntropy_push_of_injective
    (show Function.Injective (fun a : A => (a,a)) from fun _ _ h => congrArg Prod.fst h)
    (pushDist (fun z : Fin r → A => z v) (independentCopies r p))
  have second := shannonEntropy_push_of_injective
    (show Function.Injective (fun a : A => (a,())) from fun _ _ h => congrArg Prod.fst h)
    (pushDist (fun z : Fin r → A => z v) (independentCopies r p))
  rw [pushDist_pushDist,e] at first second
  simp only [Function.comp_def] at first second ⊢
  rw [first,second,e,sub_self,mul_zero,sub_zero]
  exact ⟨Iff.rfl,Iff.rfl⟩


theorem calibration_inverse (hn : 0 < n) {j : ℕ} (hj : 0 < j) (ne : (1 : Fin r) ≠ -1)
    (blank : ArrayTape n j) (bath : ThermalBath) :
    let p := pushDist (visit j) (forestLaw initial C j)
    let q := readyLaw r p blank
    let U := contactPerm blank (1 : Fin r)
    let test := fun x : Device r (ArrayTape n j) (ArrayTape n j) => x.1 = x.2 1
    (∀ E : (ℕ → ArrayTape n j × ArrayTape n j) → Prop, eventMass q (fun x => E (headTrace U x)) =
      eventMass q (fun x => E (headTrace U.symm x))) ∧
    eventMass (pushDist U.symm q) test < eventMass (pushDist U q) test ∧
    RecordRecovery.ClearGiven bath (pushDist U q) Prod.fst (fun x => x.2 1) blank 0 ∧
    ∀ Q, RecordRecovery.ClearGiven bath (pushDist U q) Prod.fst (fun _ => ()) blank Q →
      bath.kT * (trialCount j * batchEntropy initial C) ≤ Q := by
  intro p q U test
  refine ⟨local_balance p blank 1,?_,(contact_price p blank (1 : Fin r) bath 0).1.mpr le_rfl,?_⟩
  · have gap := (calibration_direction initial C hn hj ne).2.2.2
    rw [reference_gap _ ne] at gap
    apply sub_pos.mp
    exact lt_of_lt_of_eq gap (oriented_probe p blank ne).symm
  intro Q clear
  have bound := (contact_price p blank (1 : Fin r) bath Q).2.mp clear
  unfold p at bound
  rw [visit_law] at bound
  exact (mul_le_mul_of_nonneg_left (record_floor initial C hj) bath.kT_pos.le).trans bound


def mixedContact (μ p : ProbDist A) (blank : A) (v : Fin r) :=
  pushDist (contactPerm blank v) (μ.prod (independentCopies r p))

theorem mixed_density (μ p : ProbDist A) (blank : A) (v : Fin r) (a : A) (z : Fin r → A) :
    (mixedContact μ p blank v).prob (a,z) =
      μ.prob (Equiv.swap blank (z v) a) * (independentCopies r p).prob z := by
  let U := contactPerm blank v
  have inv (w : Fin r → A) :
      (independentCopies r p).prob (supplyStep v w) = (independentCopies r p).prob w :=
    Equiv.prod_comp (Equiv.addRight v) (fun i => p.prob (w i))
  rw [mixedContact,pushDist_prob,Finset.sum_filter,Finset.sum_eq_single (U.symm (a,z))]
  · rw [ite_eq_left (U.apply_symm_apply _)]
    change μ.prob (Equiv.swap blank (z (- -v)) a) *
      (independentCopies r p).prob (supplyStep (- -v) (supplyStep (- -v) z)) = _
    rw [neg_neg,inv,inv]
  · intro y _ h
    exact ite_eq_right (fun e => h (U.eq_symm_apply.mpr e))
  · simp

theorem mixed_ring (μ p : ProbDist A) (blank : A) (v : Fin r) :
    FeedbackBound.sndMarginal (mixedContact μ p blank v) = independentCopies r p := by
  ext z
  simp only [FeedbackBound.sndMarginal,mixed_density,← Finset.sum_mul]
  rw [Equiv.sum_comp (Equiv.swap blank (z v)) μ.prob,μ.sum_eq_one,one_mul]

theorem mixed_info (μ p : ProbDist A) (blank : A) (v : Fin r) :
    FeedbackBound.mutualInfo (mixedContact μ p blank v) =
      shannonEntropy (FeedbackBound.fstMarginal (mixedContact μ p blank v)) -
        shannonEntropy μ := by
  have h := shannonEntropy_push_of_injective (contactPerm blank v).injective
    (μ.prod (independentCopies r p))
  rw [FeedbackBound.mutualInfo,mixed_ring,mixedContact,h,shannonEntropy_prod]
  ring

def sameResponse (μ p : ProbDist A) (blank : A) :=
  ∀ a x y, 0 < p.prob x → 0 < p.prob y →
    μ.prob (Equiv.swap blank x a) = μ.prob (Equiv.swap blank y a)

theorem mixed_symmetry (μ p : ProbDist A) (blank : A) (v : Fin r) (ne : v ≠ -v)
    (symm : ∀ x, (mixedContact μ p blank v).prob (reflectRing r x) =
      (mixedContact μ p blank v).prob x) :
    sameResponse μ p blank := by
  intro a x y hx hy
  let z : Fin r → A := fun i => if i = v then y else x
  have pos : 0 < (independentCopies r p).prob z := by
    change 0 < ∏ i, p.prob (z i)
    apply Finset.prod_pos
    intro i _
    change 0 < p.prob (if i = v then y else x)
    split <;> assumption
  have h := symm (a,z)
  change (mixedContact μ p blank v).prob (a,fun i => z (-i)) = _ at h
  have inv : (independentCopies r p).prob (fun i => z (-i)) = (independentCopies r p).prob z :=
    Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
  rw [mixed_density,mixed_density,inv] at h
  simpa [z,ne.symm] using mul_right_cancel₀ pos.ne' h

theorem mixed_product (μ p : ProbDist A) (blank : A) (v : Fin r)
    (same : sameResponse μ p blank) :
    mixedContact μ p blank v =
      (FeedbackBound.fstMarginal (mixedContact μ p blank v)).prod (independentCopies r p) := by
  have cond (z : Fin r → A) (a : A) (hz : 0 < p.prob (z v)) (w : Fin r → A) :
      (mixedContact μ p blank v).prob (a,w) =
        μ.prob (Equiv.swap blank (z v) a) * (independentCopies r p).prob w := by
    rw [mixed_density]
    by_cases hw : 0 < p.prob (w v)
    · rw [same a _ _ hw hz]
    have zero : (independentCopies r p).prob w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (le_antisymm (le_of_not_gt hw) (p.nonneg _))
    rw [zero,mul_zero,mul_zero]
  ext ⟨a,z⟩
  simp only [ProbDist.prod,FeedbackBound.fstMarginal]
  by_cases hz : 0 < p.prob (z v)
  · simp only [cond z a hz,← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]
  have zero : (independentCopies r p).prob z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ v) (le_antisymm (le_of_not_gt hz) (p.nonneg _))
  rw [mixed_density,zero,mul_zero,mul_zero]


def blind (q : ProbDist (Device r A A)) :=
  ∀ P test, advantage q P 1 test = 0

theorem mixed_blind (μ p : ProbDist A) (blank : A) (v : Fin r) (ne : v ≠ -v) :
    blind (mixedContact μ p blank v) ↔ sameResponse μ p blank := by
  constructor
  · intro h
    exact mixed_symmetry μ p blank v ne ((direction_iff _).mp h)
  intro same
  rw [mixed_product μ p blank v same]
  exact fun P test => independent_feedback _ _ P _ test

theorem entropy_direction (μ p : ProbDist A) (blank : A) (v : Fin r) (ne : v ≠ -v) :
    ¬ blind (mixedContact μ p blank v) ↔
      shannonEntropy μ < shannonEntropy (FeedbackBound.fstMarginal (mixedContact μ p blank v)) := by
  let q := mixedContact μ p blank v
  have zero : blind q ↔ FeedbackBound.mutualInfo q = 0 := by
    rw [FeedbackBound.mutualInfo_eq_zero_iff]
    unfold q
    rw [mixed_ring]
    constructor
    · exact fun h => mixed_product μ p blank v ((mixed_blind μ p blank v ne).mp h)
    intro eq
    rw [eq]
    exact fun P test => independent_feedback _ _ P _ test
  rw [zero,← sub_pos,← mixed_info]
  exact (FeedbackBound.mutualInfo_nonneg q).lt_iff_ne'.symm

theorem full_support_blind (μ p : ProbDist A) (blank : A) (v : Fin r)
    (ne : v ≠ -v) (full : ∀ a, 0 < p.prob a) :
    blind (mixedContact μ p blank v) ↔ ∀ x y, μ.prob x = μ.prob y := by
  rw [mixed_blind μ p blank v ne]
  refine ⟨fun h x y => ?_,fun h _ _ _ _ _ => h _ _⟩
  simpa only [Equiv.swap_apply_left] using h blank x y (full x) (full y)

theorem mixed_clear (μ p : ProbDist A) (blank : A) (v : Fin r) (bath : ThermalBath) (Q : ℝ) :
    let q := mixedContact μ p blank v
    (RecordRecovery.ClearGiven bath q Prod.fst Prod.snd blank Q ↔
      bath.kT * shannonEntropy μ ≤ Q) ∧
    (RecordRecovery.ClearGiven bath q Prod.fst (fun _ => ()) blank Q ↔
      bath.kT * (shannonEntropy μ + FeedbackBound.mutualInfo q) ≤ Q) := by
  intro q
  have snd : pushDist Prod.snd q = independentCopies r p := by
    apply Eq.trans _ (mixed_ring μ p blank v)
    ext z
    simp [q,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,FeedbackBound.sndMarginal]
  have fst : pushDist Prod.fst q = FeedbackBound.fstMarginal q := by
    ext a
    simp [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,FeedbackBound.fstMarginal]
    rw [Finset.sum_comm]
    simp
  have h : shannonEntropy q = shannonEntropy μ + shannonEntropy (independentCopies r p) :=
    (shannonEntropy_push_of_injective (contactPerm blank v).injective _).trans (shannonEntropy_prod _ _)
  have both : pushDist (fun x : Device r A A => (x.1,x.2)) q = q := pushDist_id' _
  have e := shannonEntropy_push_of_injective
    (show Function.Injective (fun a : A => (a,())) from fun _ _ h => congrArg Prod.fst h)
    (pushDist Prod.fst q)
  rw [pushDist_pushDist,fst] at e
  have info : FeedbackBound.mutualInfo q =
      shannonEntropy (FeedbackBound.fstMarginal q) - shannonEntropy μ := mixed_info μ p blank v
  rw [RecordRecovery.clear_given_iff,RecordRecovery.clear_given_iff,both,snd,h,pushDist_const,
    shannonEntropy_pointMass,sub_zero,add_sub_cancel_right,info,add_sub_cancel]
  exact ⟨Iff.rfl,by rw [Function.comp_def] at e; rw [e]⟩


theorem supported_blind (μ p : ProbDist A) (blank : A) (v : Fin r)
    (ne : v ≠ -v) (active : 0 < shannonEntropy p) :
    blind (mixedContact μ p blank v) ↔ ∀ x, 0 < p.prob x → μ.prob x = μ.prob blank := by
  rw [mixed_blind μ p blank v ne]
  constructor
  · intro h x hx
    by_cases b : x = blank
    · rw [b]
    have other : ∃ y, y ≠ x ∧ 0 < p.prob y := by
      by_contra! no
      have e := Finset.sum_eq_single (s := Finset.univ) (f := p.prob) x
        (fun y _ hy => le_antisymm (no y hy) (p.nonneg _)) (by simp)
      rw [p.sum_eq_one] at e
      exact (atom_gap p active x).ne e.symm
    obtain ⟨y,hy,py⟩ := other
    have e := h x x y hx py
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne b hy.symm] at e
    exact e.symm
  intro h a x y hx hy
  have invariant (z : A) (hz : 0 < p.prob z) :
      μ.prob (Equiv.swap blank z a) = μ.prob a := by
    by_cases b : a = blank
    · rw [b,Equiv.swap_apply_left,h z hz]
    by_cases c : a = z
    · rw [c,Equiv.swap_apply_right,h z hz]
    rw [Equiv.swap_apply_of_ne_of_ne b c]
  exact (invariant x hx).trans (invariant y hy).symm

theorem direction_surcharge (μ p : ProbDist A) (blank : A) (v : Fin r)
    (ne : v ≠ -v) (bath : ThermalBath) :
    let q := mixedContact μ p blank v
    ¬ blind q ↔ ∃ Q, RecordRecovery.ClearGiven bath q Prod.fst Prod.snd blank Q ∧
      ¬ RecordRecovery.ClearGiven bath q Prod.fst (fun _ => ()) blank Q := by
  intro q
  rw [entropy_direction μ p blank v ne]
  have cost (Q : ℝ) := mixed_clear μ p blank v bath Q
  simp only [q,(cost _).1,(cost _).2,mixed_info,add_sub_cancel,not_le]
  constructor
  · intro pos
    exact ⟨_,le_rfl,mul_lt_mul_of_pos_left pos bath.kT_pos⟩
  rintro ⟨Q,h,g⟩
  exact lt_of_mul_lt_mul_left (h.trans_lt g) bath.kT_pos.le

theorem noisy_calibration (hn : 0 < n) {j : ℕ} (hj : 0 < j) (v : Fin r) (ne : v ≠ -v)
    (μ : ProbDist (ArrayTape n j)) (blank : ArrayTape n j) (bath : ThermalBath) :
    let p := pushDist (visit j) (forestLaw initial C j)
    let q := mixedContact μ p blank v
    (∃ x, 0 < p.prob x ∧ μ.prob x ≠ μ.prob blank) ↔
      ∃ Q, RecordRecovery.ClearGiven bath q Prod.fst Prod.snd blank Q ∧
        ¬ RecordRecovery.ClearGiven bath q Prod.fst (fun _ => ()) blank Q := by
  intro p q
  have pos : 0 < shannonEntropy p := by
    unfold p
    rw [visit_law]
    exact lt_of_lt_of_le (mul_pos (by unfold trialCount; positivity) (batch_positive initial C hn))
      (record_floor initial C hj)
  refine Iff.trans ?_ (direction_surcharge μ p blank v ne bath)
  rw [supported_blind μ p blank v ne pos]
  push Not
  rfl


theorem mixed_local_balance (μ p : ProbDist A) (blank : A) (v : Fin r)
    (test : (ℕ → A × A) → Prop) :
    eventMass (μ.prod (independentCopies r p)) (fun x => test (headTrace (contactPerm blank v) x)) =
    eventMass (μ.prod (independentCopies r p)) (fun x => test (headTrace (contactPerm blank v).symm x)) := by
  unfold eventMass
  conv_rhs => rw [← Equiv.sum_comp (reflectRing r)]
  apply Finset.sum_congr rfl
  intro x _
  have same : (μ.prod (independentCopies r p)).prob (reflectRing r x) =
      (μ.prod (independentCopies r p)).prob x :=
    congrArg (μ.prob x.1 * ·) (Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (x.2 i)))
  have mirror : headTrace (contactPerm blank v).symm (reflectRing r x) =
      headTrace (contactPerm blank v) x := by
    funext t
    simp only [headTrace,contact_reverse]
    simp [reflectRing]
  simp only [mirror,same]


def polarity (b : Bool) : ℝ := if b then -1 else 1

theorem swap_polarity (b a : Bool) :
    polarity (Equiv.swap false b a) = polarity a * polarity b := by
  cases b <;> cases a <;> norm_num [polarity,Equiv.swap_apply_def]

def site (v : Fin r) (i : ℕ) := (2*i+1) • (-v)

theorem contact_walk (v : Fin r) (x : Device r Bool Bool) (t : ℕ) :
    let y := (contactPerm false v)^[t] x
    (∀ i, y.2 i = x.2 (i + (2*t) • (-v))) ∧
    polarity y.1 = polarity x.1 * ∏ i ∈ Finset.range t, polarity (x.2 (site v i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [contactPerm,Equiv.coe_fn_mk,contactMove,supplyStep]
    simp only [contactPerm,Equiv.coe_fn_mk] at ih
    have step : 2 * (t+1) = 2*t+1+1 := by omega
    constructor
    · intro i
      rw [ih.1,step,add_smul,add_smul,one_smul]
      ac_rfl
    rw [swap_polarity,ih.2,ih.1,Finset.prod_range_succ,site,add_smul,one_smul,
      add_comm (-v),mul_assoc]

theorem contact_echo (v : Fin r) (m : ℕ) (lap : (2*m) • (-v) = 0)
    (x : Device r Bool Bool) : (contactPerm false v)^[m+m] x = x := by
  let U := contactPerm false v
  have fix (y : Device r Bool Bool) : (U^[m] y).2 = y.2 := by
    funext i
    simpa [lap] using (contact_walk v y m).1 i
  rw [Function.iterate_add_apply]
  apply Prod.ext
  · have eq := (contact_walk v (U^[m] x) m).2
    rw [fix,(contact_walk v x m).2,mul_assoc,← Finset.prod_mul_distrib] at eq
    have one (b : Bool) : polarity b * polarity b = 1 := by cases b <;> norm_num [polarity]
    simp only [one,Finset.prod_const_one,mul_one] at eq
    have inj : Function.Injective polarity := by
      intro a b h
      cases a <;> cases b <;> norm_num [polarity] at *
    exact inj eq
  exact (fix _).trans (fix _)

theorem lap_symmetry (v : Fin r) (m : ℕ) (lap : (2*m) • (-v) = 0)
    (x : Device r Bool Bool) :
    (contactPerm false v)^[m] (reflectRing r x) =
      reflectRing r ((contactPerm false v)^[m] x) := by
  let U := contactPerm false v
  have eq (y : Device r Bool Bool) : U^[m] y = (U.symm)^[m] y := by
    have cancel : Function.LeftInverse U.symm U := U.left_inv
    have h := cancel.iterate m (U^[m] y)
    rw [← Function.iterate_add_apply,contact_echo v m lap] at h
    exact h.symm
  exact (eq _).trans (contact_reverse _ _ _ _)

def walkLaw (p : ProbDist Bool) (v : Fin r) (t : ℕ) :=
  pushDist ((contactPerm false v)^[t]) (readyLaw r p false)

theorem lap_blind (p : ProbDist Bool) (v : Fin r) (m : ℕ) (lap : (2*m) • (-v) = 0) :
    blind (walkLaw p v m) := by
  let U := contactPerm false v
  let e : Equiv.Perm (Fin r → Bool) := Equiv.arrowCongr (Equiv.neg _) (Equiv.refl _)
  apply (direction_iff _).mpr
  intro x
  rw [walkLaw,readyLaw,pushDist_pushDist]
  simp only [pushDist_prob,Finset.sum_filter,Function.comp_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  change (if U^[m] (reflectRing r (false,z)) = reflectRing r x then
      (independentCopies r p).prob (e z) else 0) = _
  have inv : (independentCopies r p).prob (e z) = (independentCopies r p).prob z :=
    Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
  unfold U
  simp only [lap_symmetry v m lap,Equiv.apply_eq_iff_eq,inv]


def memoryLaw (p : ProbDist Bool) (v : Fin r) (t : ℕ) :=
  pushDist Prod.fst (walkLaw p v t)

omit [NeZero r] in
theorem product_polarity (p : ProbDist Bool) (S : Finset (Fin r)) :
    (∑ z : Fin r → Bool, (independentCopies r p).prob z * ∏ i ∈ S, polarity (z i)) =
      (1 - 2 * p.prob true)^S.card := by
  let g (i : Fin r) (b : Bool) := p.prob b * (if i ∈ S then polarity b else 1)
  have f (z : Fin r → Bool) : (independentCopies r p).prob z * ∏ i ∈ S, polarity (z i) =
      ∏ i, g i (z i) := by
    unfold g
    rw [Finset.prod_mul_distrib,← Finset.prod_filter]
    simp [independentCopies,ProbDist.pi]
  simp_rw [f]
  rw [← Fintype.prod_sum g,← Finset.prod_subset (Finset.subset_univ S)]
  · have eq (i : Fin r) (hi : i ∈ S) : ∑ b, g i b = 1 - 2 * p.prob true := by
      have h := p.sum_eq_one
      rw [Fintype.sum_bool] at h
      simp [g,hi,polarity]
      linarith
    rw [Finset.prod_congr rfl eq,Finset.prod_const]
  · intro i _ h
    simp only [g,ite_eq_right h,mul_one,p.sum_eq_one]

theorem memory_bias (p : ProbDist Bool) (v : Fin r) (t : ℕ)
    (fresh : Set.InjOn (site v) (Finset.range t)) :
    (memoryLaw p v t).prob true = (1 - (1 - 2 * p.prob true)^t)/2 := by
  let f := fun z : Fin r → Bool => ((contactPerm false v)^[t] (false,z)).1
  let q := independentCopies r p
  have eq (z : Fin r → Bool) : polarity (f z) =
      ∏ i ∈ (Finset.range t).image (site v), polarity (z i) := by
    rw [Finset.prod_image fresh]
    simpa only [f,polarity,reduceCtorEq,ite_false,one_mul] using (contact_walk v (false,z) t).2
  have e := product_polarity p ((Finset.range t).image (site v))
  rw [Finset.card_image_of_injOn fresh,Finset.card_range] at e
  simp_rw [← eq] at e
  have split (z : Fin r → Bool) : q.prob z * polarity (f z) =
      q.prob z - 2 * (if f z = true then q.prob z else 0) := by
    cases h : f z <;> simp [polarity]
    ring
  change (∑ z, q.prob z * polarity (f z)) = _ at e
  simp_rw [split] at e
  rw [Finset.sum_sub_distrib,q.sum_eq_one,← Finset.mul_sum] at e
  rw [memoryLaw,walkLaw,readyLaw,pushDist_pushDist,pushDist_pushDist]
  change (pushDist f q).prob true = _
  rw [pushDist_prob,Finset.sum_filter]
  linarith


theorem memory_growth (p : ProbDist Bool) (v : Fin r) (m : ℕ)
    (fresh : Set.InjOn (site v) (Finset.range m))
    (lo : 0 < p.prob true) (hi : p.prob true < 1/2) :
    StrictMonoOn (fun t => shannonEntropy (memoryLaw p v t)) (Set.Iic m) := by
  have formula (t : ℕ) (ht : t ≤ m) :
      shannonEntropy (memoryLaw p v t) =
        Real.binEntropy ((1 - (1 - 2 * p.prob true)^t)/2) := by
    rw [← memory_bias p v t (fresh.mono (Finset.range_mono ht)),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,shannonEntropy,Fintype.sum_bool]
    have e := (memoryLaw p v t).sum_eq_one
    rw [Fintype.sum_bool] at e
    rw [show 1 - (memoryLaw p v t).prob true = (memoryLaw p v t).prob false by linarith]
  have hp : 0 < 1 - 2 * p.prob true := by linarith
  have lt : 1 - 2 * p.prob true < 1 := by linarith
  have mem (t : ℕ) : (1 - (1 - 2 * p.prob true)^t)/2 ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    constructor <;> linarith [pow_pos hp t,pow_le_one₀ hp.le lt.le (n := t)]
  intro a ha b hb ab
  dsimp only
  rw [formula a ha,formula b hb]
  exact Real.binEntropy_strictMonoOn (mem a) (mem b)
    (by linarith [pow_lt_pow_right_of_lt_one₀ hp lt ab])

open scoped Fin.NatCast in
theorem even_walk (m : ℕ) [NeZero (2*m)] :
    Set.InjOn (site (-1 : Fin (2*m))) (Finset.range m) ∧
    (2*m) • (-(-1 : Fin (2*m))) = 0 := by
  constructor
  · intro i hi j hj eq
    have a : i < m := Finset.mem_range.mp hi
    have b : j < m := Finset.mem_range.mp hj
    have e := congrArg Fin.val eq
    simp only [site,neg_neg,nsmul_one,Fin.val_natCast,
      Nat.mod_eq_of_lt (show 2*i+1 < 2*m by omega),
      Nat.mod_eq_of_lt (show 2*j+1 < 2*m by omega)] at e
    omega
  · rw [neg_neg,nsmul_one]
    ext
    simp only [Fin.val_natCast,Nat.mod_self,Fin.val_zero]

theorem gate_walk (P : LadderState ℕ) (k m : ℕ) [NeZero (2*m)] :
    let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
    let v := (-1 : Fin (2*m))
    StrictMonoOn (fun t => shannonEntropy (memoryLaw p v t)) (Set.Iic m) ∧
    blind (walkLaw p v m) ∧
    ∀ x, (contactPerm false v)^[m+m] x = x := by
  intro p v
  obtain ⟨fresh,lap⟩ := even_walk m
  have e : p.prob true = (5/9 : ℝ)^(k+2) := by
    change tieRate P _ _ _ _ = _
    rw [tie_rate,collision_eq]
    norm_num [centre,fullBand]
  refine ⟨memory_growth p v m fresh ?_ ?_,lap_blind p v m lap,contact_echo v m lap⟩
  · rw [e]; positivity
  rw [e,pow_add]
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 5/9) (by norm_num : (5 : ℝ)/9 ≤ 1) (n := k)
  linarith


theorem memory_reflection (p : ProbDist Bool) (v : Fin r) (m : ℕ)
    (lap : (2*m) • (-v) = 0) (t : ℕ) (ht : t ≤ m+m) :
    memoryLaw p v (m+m-t) = memoryLaw p v t := by
  let U := contactPerm false v
  have eq (x : Device r Bool Bool) : U^[m+m-t] x = (U.symm)^[t] x := by
    have cancel : Function.LeftInverse U.symm U := U.left_inv
    have h := cancel.iterate t (U^[m+m-t] x)
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le ht,contact_echo v m lap] at h
    exact h.symm
  ext a
  have e := local_balance p false v (fun tr => (tr t).1 = a)
  simp only [headTrace] at e
  rw [memoryLaw,memoryLaw,walkLaw,walkLaw,pushDist_pushDist,pushDist_pushDist]
  rw [← singleton_event,← singleton_event _ a,← mapped_event,← mapped_event]
  simp only [Function.comp_apply,show (contactPerm false v)^[m+m-t] =
    ((contactPerm false v).symm)^[t] from funext eq]
  exact e.symm

theorem walk_price (p : ProbDist Bool) (v : Fin r) (t : ℕ) (bath : ThermalBath) (Q : ℝ) :
    (RecordRecovery.ClearGiven bath (walkLaw p v t) Prod.fst Prod.snd false Q ↔ 0 ≤ Q) ∧
    (RecordRecovery.ClearGiven bath (walkLaw p v t) Prod.fst (fun _ => ()) false Q ↔
      bath.kT * shannonEntropy (memoryLaw p v t) ≤ Q) := by
  let q := walkLaw p v t
  let f := fun z : Fin r → Bool => (contactPerm false v)^[t] (false,z)
  have gen : walkLaw p v t = pushDist f (independentCopies r p) := by
    rw [walkLaw,readyLaw,pushDist_pushDist]
    rfl
  have inj : Function.Injective (Prod.snd ∘ f) := by
    intro x y h
    funext i
    have e := congrFun h (i - (2*t) • (-v))
    change ((contactPerm false v)^[t] (false,x)).2 _ =
      ((contactPerm false v)^[t] (false,y)).2 _ at e
    simpa only [(contact_walk v (false,x) t).1,(contact_walk v (false,y) t).1,
      sub_add_cancel] using e
  have pair : Function.Injective f := fun _ _ h => inj (congrArg Prod.snd h)
  have both : pushDist (fun x : Device r Bool Bool => (x.1,x.2)) q = q := pushDist_id' _
  constructor
  · unfold q at both
    rw [RecordRecovery.clear_given_iff,both,gen,pushDist_pushDist,
      shannonEntropy_push_of_injective inj,shannonEntropy_push_of_injective pair,sub_self,mul_zero]
  have e := shannonEntropy_push_of_injective
    (show Function.Injective (fun b : Bool => (b,())) from fun _ _ h => congrArg Prod.fst h)
    (pushDist Prod.fst q)
  rw [pushDist_pushDist,Function.comp_def] at e
  rw [RecordRecovery.clear_given_iff,pushDist_const,shannonEntropy_pointMass,sub_zero,e]
  rfl


theorem gate_peak (P : LadderState ℕ) (k m : ℕ) [NeZero (2*m)] (hm : 1 < m)
    (bath : ThermalBath) :
    let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
    let v := (-1 : Fin (2*m))
    let price := fun t => bath.kT * shannonEntropy (memoryLaw p v t)
    ¬ blind (walkLaw p v 1) ∧ blind (walkLaw p v m) ∧
    price 1 < price m ∧ (∀ t ≤ m+m, price (m+m-t) = price t) := by
  intro p v price
  obtain ⟨inc,peak,_⟩ := gate_walk P k m
  refine ⟨?_,peak,mul_lt_mul_of_pos_left (inc (Set.mem_Iic.mpr hm.le) (Set.mem_Iic.mpr le_rfl) hm) bath.kT_pos,?_⟩
  · have ne : v ≠ -v := by
      change (-1 : Fin (2*m)) ≠ - -1
      rw [neg_neg]
      intro h
      have e : (1 : Fin (2*m)) + 1 = 0 := by simpa only [h] using neg_add_cancel (1 : Fin (2*m))
      have a := congrArg Fin.val e
      have h1 : (1 : Fin (2*m)).val = 1 := by exact Nat.mod_eq_of_lt (by omega : 1 < 2*m)
      rw [Fin.val_add,h1,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at a
      omega
    have pos : 0 < shannonEntropy p := first_positive P k
    intro b
    have h := b passive matchesRef
    rw [walkLaw,Function.iterate_one,contact_law,advantage,← mapped_event,← mapped_event] at h
    simp only [matchesRef,visibleTrace,passive_move,advance_iterate,zero_smul,one_smul,zero_add] at h
    unfold v at h
    rw [pair_match p _ _ (by simpa [v] using ne)] at h
    have g := reference_positive p pos (show (1 : Fin (2*m)) ≠ -1 by simpa [v] using ne.symm)
    rw [reference_gap p (show (1 : Fin (2*m)) ≠ -1 by simpa [v] using ne.symm)] at g
    simp [eventMass,ProbDist.sum_eq_one] at h
    rw [Fintype.sum_bool] at g
    linarith
  intro t ht
  unfold price
  rw [memory_reflection p v m (even_walk m).2 t ht]


section Latch
variable {L : ℕ}

abbrev Latched (r L : ℕ) := Device r Bool Bool × Bool × ZMod L

/-- Gate both edges adjacent to phase zero so that reversing the phase
exchanges the two writes. -/
def latchBit (c : ZMod L) (b : Bool) :=
  if c = 0 ∨ c + 1 = 0 then b else false

def latchStep (v : Fin r) : Equiv.Perm (Latched r L) where
  toFun x := (contactPerm false v x.1,
    xor x.2.1 (latchBit x.2.2 (x.1.2 (-v))),x.2.2+1)
  invFun x := ((contactPerm false v).symm x.1,
    xor x.2.1 (latchBit (x.2.2-1) (x.1.2 v)),x.2.2-1)
  left_inv x := by simp [contactPerm,contactMove,supplyStep]
  right_inv x := by simp [contactPerm,contactMove,supplyStep]

def latchMirror (x : Latched r L) : Latched r L :=
  (reflectRing r x.1,x.2.1,-x.2.2)

theorem latch_reverse (v : Fin r) (x : Latched r L) (t : ℕ) :
    ((latchStep v).symm)^[t] (latchMirror x) = latchMirror ((latchStep v)^[t] x) := by
  have one (y : Latched r L) : (latchStep v).symm (latchMirror y) =
      latchMirror (latchStep v y) := by
    have e : -y.2.2 - 1 = -(y.2.2 + 1) := by abel
    simp only [latchMirror,latchStep,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,contact_mirror]
    simp [latchBit,reflectRing,sub_add_cancel,show -y.2.2 - 1 = 0 ↔ y.2.2 + 1 = 0 by
      rw [e,neg_eq_zero],or_comm]
    abel
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,one]

theorem latch_run (v : Fin r) (x : Device r Bool Bool) (a : Bool)
    (t : ℕ) (pos : 0 < t) (short : t < L) :
    (latchStep v)^[t] (x,a,(0 : ZMod L)) =
      ((contactPerm false v)^[t] x,xor a (x.2 (-v)),(t : ZMod L)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      simp [latchStep,latchBit]
    have nz (i : ℕ) (hi : 0 < i) (hl : i < L) : (i : ZMod L) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff i L).mp (Nat.not_dvd_of_pos_of_lt hi hl)
    have e : (t : ZMod L) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact nz _ pos short
    rw [Function.iterate_succ_apply',ih (by omega) (by omega),Function.iterate_succ_apply']
    simp [latchStep,latchBit,nz t (by omega) (by omega),e]

theorem latch_lap (v : Fin r) (x : Device r Bool Bool) (a : Bool) (many : 1 < L)
    (closed : (contactPerm false v)^[L] x = x) :
    (latchStep v)^[L] (x,a,(0 : ZMod L)) =
      (x,xor (xor a (x.2 (-v))) (x.2 v),(0 : ZMod L)) := by
  have h : (L - 1).succ = L := by omega
  have c : ((L-1 : ℕ) : ZMod L) + 1 = 0 := by rw [← Nat.cast_succ,h,ZMod.natCast_self]
  have last : (contactPerm false v)^[L-1] x = (contactPerm false v).symm x := by
    apply (contactPerm false v).injective
    rw [← Function.iterate_succ_apply' (contactPerm false v),h,closed,Equiv.apply_symm_apply]
  have run := latch_run v x a (L-1) (by omega) (by omega : L-1 < L)
  rw [last] at run
  have e := congrArg (latchStep v) run
  rw [← Function.iterate_succ_apply' (latchStep v),h] at e
  rw [e]
  simp [latchStep,latchBit,c,contactPerm,contactMove,supplyStep]


theorem latch_echo (v : Fin r) (x : Device r Bool Bool) (a : Bool) (many : 1 < L)
    (closed : (contactPerm false v)^[L] x = x) :
    (latchStep v)^[L+L] (x,a,(0 : ZMod L)) = (x,a,0) := by
  rw [Function.iterate_add_apply,latch_lap v x a many closed,latch_lap v x _ many closed]
  cases a <;> cases x.2 v <;> cases x.2 (-v) <;> rfl

def savedView (L t : ℕ) (v : Fin r) (z : Fin r → Bool) : Device r Bool Bool :=
  let y := (latchStep v)^[t] ((false,z),false,(0 : ZMod L))
  (y.2.1,y.1.2)

theorem saved_law (p : ProbDist Bool) (v : Fin r) (t : ℕ) (pos : 0 < t) (short : t < L)
    (lap : (2*t) • (-v) = 0) :
    pushDist (savedView L t v) (independentCopies r p) =
      pushDist (fun z : Fin r → Bool => (z (-v),z)) (independentCopies r p) := by
  have eq (z : Fin r → Bool) : savedView L t v z = (z (-v),z) := by
    unfold savedView
    rw [latch_run v _ _ t pos short]
    apply Prod.ext
    · simp
    funext i
    simpa [lap] using (contact_walk v (false,z) t).1 i
  rw [funext eq]

theorem saved_gap (p : ProbDist Bool) (ne : (1 : Fin r) ≠ -1)
    (t : ℕ) (pos : 0 < t) (short : t < L) (lap : (2*t) • (-(-1 : Fin r)) = 0) :
    advantage (pushDist (savedView L t (-1)) (independentCopies r p)) passive 1 matchesRef =
      1 - ∑ a, p.prob a ^ 2 := by
  rw [saved_law p _ _ pos short lap,neg_neg]
  exact reference_gap p ne

theorem saved_price (p : ProbDist Bool) (v : Fin r) (t : ℕ) (pos : 0 < t)
    (short : t < L) (lap : (2*t) • (-v) = 0) (bath : ThermalBath) (Q : ℝ) :
    let q := pushDist (savedView L t v) (independentCopies r p)
    (RecordRecovery.ClearGiven bath q Prod.fst (fun x => x.2 (-v)) false Q ↔ 0 ≤ Q) ∧
    (RecordRecovery.ClearGiven bath q Prod.fst (fun _ => ()) false Q ↔
      bath.kT * shannonEntropy p ≤ Q) := by
  dsimp only
  rw [saved_law p _ _ pos short lap,← contact_law p false (-v)]
  exact contact_price _ _ _ _ _


theorem saved_closed (p : ProbDist Bool) (v : Fin r) (many : 1 < L)
    (closed : ∀ x, (contactPerm false v)^[L] x = x) :
    blind (pushDist (savedView L L v) (independentCopies r p)) := by
  let e : Equiv.Perm (Fin r → Bool) := Equiv.arrowCongr (Equiv.neg _) (Equiv.refl _)
  have mirror (z : Fin r → Bool) : savedView L L v (e z) =
      reflectRing r (savedView L L v z) := by
    unfold savedView
    rw [latch_lap v _ _ many (closed _),latch_lap v _ _ many (closed _)]
    apply Prod.ext
    · change xor (xor false (z (- -v))) (z (-v)) = xor (xor false (z (-v))) (z v)
      simp [Bool.xor_comm]
    rfl
  apply (direction_iff _).mpr
  intro x
  simp only [pushDist_prob,Finset.sum_filter]
  conv_lhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  have inv : (independentCopies r p).prob (e z) = (independentCopies r p).prob z :=
    Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
  simp only [mirror,Equiv.apply_eq_iff_eq,inv]

def latchTrace (U : Equiv.Perm (Latched r L)) (z : Fin r → Bool) (t : ℕ) :=
  let y := U^[t] ((false,z),false,0)
  (y.1.1,y.1.2 0,y.2.1)

theorem latch_balance (p : ProbDist Bool) (v : Fin r) (L : ℕ)
    (test : (ℕ → Bool × Bool × Bool) → Prop) :
    let U : Equiv.Perm (Latched r L) := latchStep v
    eventMass (independentCopies r p) (fun z => test (latchTrace U z)) =
    eventMass (independentCopies r p) (fun z => test (latchTrace U.symm z)) := by
  intro U
  let e : Equiv.Perm (Fin r → Bool) := Equiv.arrowCongr (Equiv.neg _) (Equiv.refl _)
  have tr (z : Fin r → Bool) : latchTrace U.symm (e z) = latchTrace U z := by
    funext t
    have eq : ((false,e z),false,(0 : ZMod L)) = latchMirror ((false,z),false,(0 : ZMod L)) := by
      unfold latchMirror
      rw [neg_zero]
      rfl
    unfold latchTrace U
    rw [eq,latch_reverse]
    simp [latchMirror,reflectRing]
  unfold eventMass
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  have inv : (independentCopies r p).prob (e z) = (independentCopies r p).prob z :=
    Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
  simp only [tr,inv]

theorem gate_latch (P : LadderState ℕ) (k m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (many : 1 < L) (multiple : m+m ∣ L) :
    let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
    let v := (-1 : Fin (2*m))
    let q := fun t => pushDist (savedView L t v) (independentCopies (2*m) p)
    blind (walkLaw p v m) ∧
    (∀ x, (contactPerm false v)^[m+m] x = x) ∧
    (∀ t, 0 < t → t < L → m ∣ t → 0 < advantage (q t) passive 1 matchesRef) ∧
    blind (q L) ∧
    ∀ x a, (latchStep v)^[L+L] (x,a,(0 : ZMod L)) = (x,a,0) := by
  intro p v q
  obtain ⟨_,peak,echo⟩ := gate_walk P k m
  have closed (x : Device (2*m) Bool Bool) : (contactPerm false v)^[L] x = x := by
    obtain ⟨d,rfl⟩ := multiple
    rw [Function.iterate_mul,show (contactPerm false v)^[m+m] = id from funext echo]
    simp
  refine ⟨peak,echo,?_,saved_closed p v many closed,fun x a => latch_echo v x a many (closed x)⟩
  intro t pos short div
  have lap : (2*t) • (-v) = 0 := by
    obtain ⟨d,rfl⟩ := div
    rw [← mul_assoc,mul_comm (2*m),mul_smul,(even_walk m).2,smul_zero]
  unfold q
  rw [saved_law p v t pos short lap,show -v = 1 from neg_neg _]
  exact reference_positive p (first_positive P k) ne


def phasedView (v : Fin r) (t : ℕ) (u : ZMod L × (Fin r → Bool)) : Device r Bool Bool :=
  let y := (latchStep v)^[t] ((false,u.2),false,u.1)
  (y.2.1,y.1.2)

def phaseFlip (t : ℕ) : Equiv.Perm (ZMod L) where
  toFun c := -(c + t)
  invFun c := -(c + t)
  left_inv c := by simp [add_comm]
  right_inv c := by simp [add_comm]

theorem latch_position (v : Fin r) (t : ℕ) (x : Latched r L) :
    let y := (latchStep v)^[t] x
    y.1 = (contactPerm false v)^[t] x.1 ∧ y.2.2 = x.2.2 + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change contactPerm false v _ = _ ∧ ((latchStep v)^[t] x).2.2 + 1 = _
    rw [ih.1,ih.2,Function.iterate_succ_apply',Nat.cast_succ,add_assoc]
    exact ⟨rfl,rfl⟩

theorem latch_offset (v : Fin r) (t : ℕ) (x y : Latched r L)
    (ring : x.1.2 = y.1.2) (phase : x.2.2 = y.2.2) :
    xor ((latchStep v)^[t] x).2.1 ((latchStep v)^[t] y).2.1 = xor x.2.1 y.2.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change xor (xor _ (latchBit _ _)) (xor _ (latchBit _ _)) = _
    rw [(latch_position v t x).1,(latch_position v t y).1,(latch_position v t x).2,
      (latch_position v t y).2,(contact_walk v x.1 t).1,(contact_walk v y.1 t).1,phase,ring]
    exact (show ∀ a b c : Bool, xor (xor a c) (xor b c) = xor a b by decide) _ _ _ |>.trans ih

theorem phased_mirror (v : Fin r) (t : ℕ) (lap : (2*t) • (-v) = 0)
    (c : ZMod L) (z : Fin r → Bool) :
    phasedView v t (phaseFlip t c,fun i => z (-i)) = reflectRing r (phasedView v t (c,z)) := by
  let U : Equiv.Perm (Latched r L) := latchStep v
  let x : Latched r L := ((false,z),false,c)
  let y := U^[t] x
  let w : Latched r L := ((false,fun i => z (-i)),false,phaseFlip t c)
  have fix (a : Latched r L) : (U^[t] a).1.2 = a.1.2 := by
    funext i
    unfold U
    rw [(latch_position v t a).1,(contact_walk v a.1 t).1,lap,add_zero]
  have rev : U^[t] (latchMirror y) = latchMirror x := by
    have e : (U.symm)^[t] (latchMirror x) = latchMirror y := latch_reverse v x t
    rw [← e]
    exact (show Function.LeftInverse U U.symm from U.right_inv).iterate t _
  have input : (latchMirror y).1.2 = w.1.2 := by
    change (fun i => (U^[t] x).1.2 (-i)) = _
    rw [fix]
  have h : (latchMirror y).2.2 = w.2.2 := by
    change -((latchStep v)^[t] x).2.2 = _
    rw [(latch_position v t x).2]
    rfl
  have b := latch_offset v t (latchMirror y) w input h
  change xor (U^[t] (latchMirror y)).2.1 (U^[t] w).2.1 = xor y.2.1 false at b
  rw [rev] at b
  change xor false (U^[t] w).2.1 = _ at b
  apply Prod.ext
  · exact (by simpa using b : (U^[t] w).2.1 = y.2.1)
  exact (fix w).trans input.symm


variable [NeZero L]

def timedLaw (μ : ProbDist (ZMod L)) (p : ProbDist Bool) (v : Fin r) (t : ℕ) :=
  pushDist (phasedView v t) (μ.prod (independentCopies r p))

def phaseGap (μ : ProbDist (ZMod L)) (t : ℕ) :=
  ∑ c, max (μ.prob c - μ.prob (phaseFlip t c)) 0

theorem phase_bound (μ : ProbDist (ZMod L)) (p : ProbDist Bool) (v : Fin r)
    (t : ℕ) (lap : (2*t) • (-v) = 0) (P : Program Bool Bool)
    (test : (ℕ → Bool × Bool) → Prop) :
    advantage (timedLaw μ p v t) P 1 test ≤ phaseGap μ t := by
  let e : Equiv.Perm (Fin r → Bool) := Equiv.arrowCongr (Equiv.neg _) (Equiv.refl _)
  let q := independentCopies r p
  let f (c : ZMod L) (z : Fin r → Bool) := test (visibleTrace P 1 (phasedView v t (c,z)))
  have eq (c : ZMod L) :
      eventMass q (fun z => test (visibleTrace P (-1) (phasedView v t (phaseFlip t c,z)))) =
        eventMass q (f c) := by
    unfold eventMass
    conv_lhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro z _
    have inv : q.prob (e z) = q.prob z :=
      Equiv.prod_comp (Equiv.neg (Fin r)) (fun i => p.prob (z i))
    have mirror : phasedView v t (phaseFlip t c,e z) =
        reflectRing r (phasedView v t (c,z)) := phased_mirror v t lap c z
    simp only [f,mirror,trace_reflect,inv]
  rw [advantage,timedLaw,← mapped_event,← mapped_event,product_event,product_event]
  conv_lhs => rhs; rw [← Equiv.sum_comp (phaseFlip t)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro c _
  change μ.prob c * eventMass q (f c) - μ.prob (phaseFlip t c) *
    eventMass q (fun z => test (visibleTrace P (-1) (phasedView v t (phaseFlip t c,z)))) ≤ _
  rw [eq,← sub_mul]
  have lo : 0 ≤ eventMass q (f c) := by
    apply Finset.sum_nonneg
    intro z _
    split <;> first | exact q.nonneg _ | exact le_rfl
  have hi : eventMass q (f c) ≤ 1 := by
    rw [← q.sum_eq_one]
    apply Finset.sum_le_sum
    intro z _
    split <;> first | exact q.nonneg _ | exact le_rfl
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) lo).trans
    (mul_le_of_le_one_right (le_max_right _ _) hi)

theorem random_phase (p : ProbDist Bool) (v : Fin r) (t : ℕ) (lap : (2*t) • (-v) = 0) :
    blind (timedLaw (ProbDist.uniform (Ω := ZMod L)) p v t) := by
  let q := timedLaw (ProbDist.uniform (Ω := ZMod L)) p v t
  have a := phase_bound (ProbDist.uniform (Ω := ZMod L)) p v t lap passive (directionTest q)
  rw [direction_optimal q] at a
  have zero : phaseGap (ProbDist.uniform (Ω := ZMod L)) t = 0 := by
    simp [phaseGap,ProbDist.uniform]
  rw [zero] at a
  apply (direction_iff q).mpr
  have le (x : Device r Bool Bool) : q.prob x ≤ q.prob (reflectRing r x) := by
    have b : max (q.prob x - q.prob (reflectRing r x)) 0 ≤ directionGap q :=
      Finset.single_le_sum (f := fun z => max (q.prob z - q.prob (reflectRing r z)) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
    exact sub_nonpos.mp ((le_max_left _ _).trans (b.trans a))
  intro x
  exact le_antisymm (by simpa [reflectRing] using le (reflectRing r x)) (le x)


theorem phase_reset (L : ℕ) [NeZero L] (bath : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (ProbDist.uniform (Ω := ZMod L)) id (fun _ => ()) 0 Q ↔
      bath.kT * Real.log L ≤ Q := by
  have inj : Function.Injective (fun c : ZMod L => (id c,())) := fun _ _ h => congrArg Prod.fst h
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,pushDist_const,
    shannonEntropy_pointMass,sub_zero,shannonEntropy_uniform,ZMod.card]

theorem prepared_phase (p : ProbDist Bool) (v : Fin r) (L t : ℕ) [NeZero L] :
    timedLaw (ProbDist.pointMass (0 : ZMod L)) p v t =
      pushDist (savedView L t v) (independentCopies r p) := by
  ext x
  rw [← singleton_event,← singleton_event _ x,timedLaw,← mapped_event,← mapped_event,product_event]
  simp only [ProbDist.pointMass,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rfl

theorem phase_first (μ : ProbDist (ZMod L)) (p : ProbDist Bool) (ne : (1 : Fin r) ≠ -1)
    (many : 1 < L) :
    advantage (timedLaw μ p (1 : Fin r) 1) passive 1 matchesRef =
      (μ.prob 0 + μ.prob (-1)) * (1 - ∑ a, p.prob a ^ 2) := by
  let q := independentCopies r p
  let D := 1 - ∑ a, p.prob a ^ 2
  let f (c : ZMod L) (v : Fin r) := eventMass q (fun z =>
    matchesRef (visibleTrace passive v (phasedView 1 1 (c,z))))
  have each (c : ZMod L) :
      f c 1 - f c (-1) = if c = 0 ∨ c + 1 = 0 then D else 0 := by
    have e (z : Fin r → Bool) : phasedView 1 1 (c,z) =
        (latchBit c (z (-1)),supplyStep (-1) (supplyStep (-1) z)) := by
      simp [phasedView,latchStep,contactPerm,contactMove]
    simp only [f,e,matchesRef,visibleTrace,passive_move,advance_iterate,one_smul,zero_add]
    by_cases h : c = 0 ∨ c + 1 = 0
    · simp only [latchBit,h,ite_true]
      have right (v : Fin r) :
          eventMass q (fun z => z (-1) = supplyStep (-1) (supplyStep (-1) z) v) =
            eventMass q (fun z => z 1 = z v) := by
        have inv : pushDist (supplyStep (-1)) (pushDist (supplyStep (-1)) q) = q := by
          unfold q
          rw [supply_invariant,supply_invariant]
        have a := congrArg (fun law => eventMass law (fun z => z 1 = z v)) inv
        rw [← mapped_event,← mapped_event] at a
        simpa [supplyStep] using a
      rw [right,right,pair_match p _ _ ne]
      simp [q,eventMass,ProbDist.sum_eq_one,D]
    simp only [latchBit,h,ite_false]
    have same (v : Fin r) : eventMass q (fun z => false = supplyStep (-1) (supplyStep (-1) z) v) =
        eventMass p (fun b => false = b) :=
      mode_event (fun _ => p) (v + -1 + -1) (fun b => false = b)
    rw [same,same,sub_self]
  rw [advantage,timedLaw,← mapped_event,← mapped_event,product_event,product_event,
    ← Finset.sum_sub_distrib]
  have hn : (0 : ZMod L) ≠ -1 := by
    have : Fact (1 < L) := ⟨many⟩
    simp
  trans ∑ c, ((if c = 0 then μ.prob c * D else 0) + (if c = -1 then μ.prob c * D else 0))
  · apply Finset.sum_congr rfl
    intro c _
    change μ.prob c * f c 1 - μ.prob c * f c (-1) = _
    rw [← mul_sub,each]
    simp only [add_eq_zero_iff_eq_neg]
    by_cases a : c = 0
    · simp [a,hn]
    simp [a,mul_ite]
  simp [Finset.sum_add_distrib,add_mul,D]


theorem phase_contrast (P : LadderState ℕ) (k m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) (longer : m+m < L) :
    let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
    let u := ProbDist.uniform (Ω := ZMod L)
    let v := (1 : Fin (2*m))
    0 < advantage (timedLaw u p v 1) passive 1 matchesRef ∧
    blind (timedLaw u p v (m+m)) ∧
    ¬ blind (timedLaw (ProbDist.pointMass (0 : ZMod L)) p v (m+m)) := by
  intro p u v
  have pos : 0 < shannonEntropy p := first_positive P k
  have gap := reference_positive p pos ne
  rw [reference_gap p ne] at gap
  have one : (2*m) • v = 0 := by
    simpa [v] using (even_walk m).2
  have lap : (2*(m+m)) • (-v) = 0 := by
    rw [mul_add,add_smul,smul_neg,one,neg_zero,add_zero]
  refine ⟨?_,random_phase p v _ lap,?_⟩
  · rw [phase_first u p ne (by omega)]
    apply mul_pos _ gap
    simp only [u,ProbDist.uniform,ZMod.card]
    have hp : 0 < L := by omega
    positivity
  intro b
  have h := b passive matchesRef
  rw [prepared_phase,saved_law p v _ (by omega) longer lap,advantage,← mapped_event,
    ← mapped_event] at h
  simp only [v,matchesRef,visibleTrace,passive_move,advance_iterate,zero_smul,one_smul,zero_add] at h
  rw [pair_match p _ _ ne.symm] at h
  simp [eventMass,ProbDist.sum_eq_one] at h
  rw [Fintype.sum_bool] at gap
  linarith


abbrev PhasePair (L : ℕ) := ZMod L × ZMod L

def relative (z : PhasePair L) := z.2 - z.1

def alignCoords (L : ℕ) : Equiv.Perm (PhasePair L) where
  toFun z := (z.1,z.2 + z.1)
  invFun z := (z.1,z.2 - z.1)
  left_inv z := by simp
  right_inv z := by simp

def sharedPhase (ν : ProbDist (ZMod L)) :=
  pushDist (alignCoords L) (ProbDist.uniform.prod ν)

theorem shared_density (ν : ProbDist (ZMod L)) (z : PhasePair L) :
    (sharedPhase ν).prob z = (L : ℝ)⁻¹ * ν.prob (relative z) := by
  rw [sharedPhase,pushDist_prob,Finset.sum_filter,Finset.sum_eq_single ((alignCoords L).symm z)]
  · simp [ProbDist.prod,ProbDist.uniform,ZMod.card,relative,alignCoords]
  · intro y _ h
    exact ite_eq_right (fun e => h ((alignCoords L).eq_symm_apply.mpr e))
  · simp

theorem shared_marginals (ν : ProbDist (ZMod L)) :
    FeedbackBound.fstMarginal (sharedPhase ν) = ProbDist.uniform ∧
    FeedbackBound.sndMarginal (sharedPhase ν) = ProbDist.uniform ∧
    pushDist relative (sharedPhase ν) = ν := by
  refine ⟨?_,?_,?_⟩
  · ext a
    simp only [FeedbackBound.fstMarginal,shared_density,relative,← Finset.mul_sum,
      ProbDist.uniform,ZMod.card]
    rw [show ∑ i, ν.prob (i - a) = ∑ i, ν.prob i from Equiv.sum_comp (Equiv.subRight a) ν.prob,ν.sum_eq_one,mul_one]
  · ext a
    simp only [FeedbackBound.sndMarginal,shared_density,relative,← Finset.mul_sum,
      ProbDist.uniform,ZMod.card]
    rw [show ∑ i, ν.prob (a - i) = ∑ i, ν.prob i from Equiv.sum_comp (Equiv.subLeft a) ν.prob,ν.sum_eq_one,mul_one]
  rw [sharedPhase,pushDist_pushDist]
  have e : relative ∘ alignCoords L = Prod.snd := by funext z; simp [relative,alignCoords]
  rw [e]
  exact sndDist_prod _ _

theorem shared_information (ν : ProbDist (ZMod L)) :
    FeedbackBound.mutualInfo (sharedPhase ν) = Real.log L - shannonEntropy ν := by
  obtain ⟨a,b,_⟩ := shared_marginals ν
  rw [FeedbackBound.mutualInfo,a,b,sharedPhase,shannonEntropy_push_of_injective
    (alignCoords L).injective,shannonEntropy_prod,shannonEntropy_uniform,ZMod.card]
  ring

variable {J : Type} [Fintype J] [DecidableEq J] (speed : J → ZMod L)

def pairMotion (t : ℕ) : Equiv.Perm (J × PhasePair L) where
  toFun x := (x.1,x.2.1 + t • speed x.1,x.2.2 + t • speed x.1)
  invFun x := (x.1,x.2.1 - t • speed x.1,x.2.2 - t • speed x.1)
  left_inv x := by simp
  right_inv x := by simp

def pairState (ν : ProbDist (ZMod L)) (t : ℕ) (ρ : DensityMatrix J) :
    DensityMatrix (J × PhasePair L) where
  mat := (ρ.mat ⊗ₖ (classicalState (sharedPhase ν)).mat).submatrix
    (pairMotion speed t).symm (pairMotion speed t).symm
  posSemidef := (ρ.posSemidef.kronecker (classicalState (sharedPhase ν)).posSemidef).submatrix _
  trace_eq_one := by
    let A := ρ.mat ⊗ₖ (classicalState (sharedPhase ν)).mat
    change (∑ p, A ((pairMotion speed t).symm p) ((pairMotion speed t).symm p)) = 1
    rw [Equiv.sum_comp (pairMotion speed t).symm (fun p => A p p)]
    change A.trace = 1
    unfold A
    rw [trace_kronecker,ρ.trace_eq_one,(classicalState (sharedPhase ν)).trace_eq_one,one_mul]

theorem pair_average (ν : ProbDist (ZMod L)) (t : ℕ) (ρ : DensityMatrix J) :
    partialTraceRight (pairState speed ν t ρ).mat = average (tone speed t) L ρ.mat := by
  rw [← effective_average speed ν,reduce_eq]
  ext i j
  rw [partialTraceRight_apply,pinch_apply]
  by_cases h : t • speed i = t • speed j
  · simp only [pairState,submatrix_apply,pairMotion,Equiv.coe_fn_symm_mk,kroneckerMap_apply,
      h,ite_true,← Finset.mul_sum]
    let e := (Equiv.subRight (t • speed j)).prodCongr (Equiv.subRight (t • speed j))
    refine (congrArg (ρ.mat i j * ·) (Equiv.sum_comp e
      (fun z => (classicalState (sharedPhase ν)).mat z z))).trans ?_
    change ρ.mat i j * (classicalState (sharedPhase ν)).mat.trace = _
    rw [(classicalState _).trace_eq_one,mul_one]
  simp only [h,ite_false]
  apply Finset.sum_eq_zero
  intro z _
  simp only [nsmul_eq_mul] at h
  simp [pairState,pairMotion,classicalState,h]

theorem pair_preserved (ν : ProbDist (ZMod L)) (t : ℕ) (ρ : DensityMatrix J) :
    diagDist (margM (pairState speed ν t ρ)) = sharedPhase ν := by
  ext z
  change (partialTraceLeft (pairState speed ν t ρ).mat z z).re = _
  rw [partialTraceLeft_apply]
  simp only [pairState,submatrix_apply,pairMotion,Equiv.coe_fn_symm_mk,kroneckerMap_apply,
    classicalState,diagonal_apply_eq,shared_density,relative,sub_sub_sub_cancel_right,
    ← Finset.sum_mul]
  change (ρ.mat.trace * _).re = _
  rw [ρ.trace_eq_one,one_mul,Complex.ofReal_re]


def phaseExchange (L : ℕ) : Equiv.Perm (PhasePair L × ZMod L) where
  toFun x := ((x.1.1,x.2 + x.1.1),relative x.1)
  invFun x := ((x.1.1,x.2 + x.1.1),relative x.1)
  left_inv x := by simp [relative]
  right_inv x := by simp [relative]

theorem shared_uniform (L : ℕ) [NeZero L] :
    sharedPhase (ProbDist.uniform (Ω := ZMod L)) = ProbDist.uniform.prod ProbDist.uniform := by
  ext z
  rw [shared_density]
  simp [ProbDist.prod,ProbDist.uniform,ZMod.card]

theorem exchange_law (μ ν : ProbDist (ZMod L)) :
    pushDist (phaseExchange L) ((sharedPhase μ).prod ν) = (sharedPhase ν).prod μ := by
  ext z
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single ((phaseExchange L).symm z)]
  · rw [ite_eq_left ((phaseExchange L).apply_symm_apply _)]
    simp only [ProbDist.prod,shared_density,phaseExchange,Equiv.coe_fn_symm_mk,relative,
      add_sub_cancel_right]
    ring
  · intro y _ h
    exact ite_eq_right (fun e => h ((phaseExchange L).eq_symm_apply.mpr e))
  · simp

theorem exchange_bill (ν : ProbDist (ZMod L)) (bath : ThermalBath) (Q : ℝ) :
    let u := ProbDist.uniform (Ω := ZMod L)
    let out := pushDist (phaseExchange L) ((u.prod u).prod ν)
    pushDist Prod.snd out = u ∧
    bath.kT * FeedbackBound.mutualInfo (pushDist Prod.fst out) =
      bath.kT * (shannonEntropy (pushDist Prod.snd out) - shannonEntropy ν) ∧
    (RecordRecovery.ClearGiven bath out Prod.snd Prod.fst 0 Q ↔ bath.kT * Real.log L ≤ Q) := by
  dsimp only
  rw [← shared_uniform L,exchange_law]
  have snd := sndDist_prod (sharedPhase ν) (ProbDist.uniform (Ω := ZMod L))
  have fst := fstDist_prod (sharedPhase ν) (ProbDist.uniform (Ω := ZMod L))
  unfold sndDist at snd
  unfold fstDist at fst
  rw [snd,fst,shared_information,shannonEntropy_uniform,ZMod.card]
  refine ⟨rfl,rfl,?_⟩
  have inj : Function.Injective (fun x : PhasePair L × ZMod L => (x.2,x.1)) :=
    fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,fst,
    shannonEntropy_prod,shannonEntropy_uniform,ZMod.card,add_sub_cancel_left]

def outputPhase (ν : ProbDist (ZMod L)) (t : ℕ) (ρ : DensityMatrix J) :=
  pushDist relative (diagDist (margM (pairState speed ν t ρ)))

theorem pair_contrast (P : LadderState ℕ) (k m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) (longer : m+m < L)
    (t : ℕ) (ρ : DensityMatrix J) :
    let u := ProbDist.uniform (Ω := ZMod L)
    let b := ProbDist.pointMass (0 : ZMod L)
    let p := gateTies P (centre_inside fullBand).1 (k+2) 0 0
    let scan := fun ν => timedLaw (outputPhase speed ν t ρ) p (1 : Fin (2*m)) (m+m)
    (∀ ν, partialTraceRight (pairState speed ν t ρ).mat = average (tone speed t) L ρ.mat) ∧
    blind (scan u) ∧ ¬ blind (scan b) := by
  intro u b p scan
  have e (ν : ProbDist (ZMod L)) : outputPhase speed ν t ρ = ν := by
    rw [outputPhase,pair_preserved]
    exact (shared_marginals ν).2.2
  refine ⟨fun ν => pair_average speed ν t ρ,?_⟩
  unfold scan
  rw [e,e]
  exact (phase_contrast P k m ne hm longer).2


/-- The entropy increase in the rest of a closed finite device must
cover all correlations created between initially uniform phases. -/
theorem phase_resource {B : Type} [Fintype B] [DecidableEq B] (aux : ProbDist B)
    (U : Equiv.Perm (PhasePair L × B)) :
    let u := ProbDist.uniform (Ω := ZMod L)
    let out := pushDist U ((u.prod u).prod aux)
    FeedbackBound.mutualInfo (FeedbackBound.fstMarginal out) ≤
      shannonEntropy (FeedbackBound.sndMarginal out) - shannonEntropy aux := by
  intro u out
  have inv : shannonEntropy out =
      shannonEntropy u + shannonEntropy u + shannonEntropy aux := by
    unfold out
    rw [shannonEntropy_push_of_injective U.injective,shannonEntropy_prod,shannonEntropy_prod]
  have h := FeedbackBound.mutualInfo_nonneg out
  have a := shannonEntropy_le_log_card (FeedbackBound.fstMarginal (FeedbackBound.fstMarginal out))
  have b := shannonEntropy_le_log_card (FeedbackBound.sndMarginal (FeedbackBound.fstMarginal out))
  have cap : shannonEntropy u = Real.log (Fintype.card (ZMod L)) := shannonEntropy_uniform
  rw [FeedbackBound.mutualInfo] at h ⊢
  linarith

theorem pair_resource (ν : ProbDist (ZMod L)) (t : ℕ) (ρ : DensityMatrix J) :
    let u := ProbDist.uniform (Ω := ZMod L)
    let out := pushDist (phaseExchange L) ((u.prod u).prod ν)
    let phase := diagDist (margM (pairState speed (pushDist relative (pushDist Prod.fst out)) t ρ))
    FeedbackBound.fstMarginal phase = u ∧ FeedbackBound.sndMarginal phase = u ∧
    pushDist relative phase = ν ∧
    FeedbackBound.mutualInfo phase = shannonEntropy (pushDist Prod.snd out) - shannonEntropy ν := by
  dsimp only
  rw [← shared_uniform L,exchange_law,pair_preserved]
  have snd := sndDist_prod (sharedPhase ν) (ProbDist.uniform (Ω := ZMod L))
  have fst := fstDist_prod (sharedPhase ν) (ProbDist.uniform (Ω := ZMod L))
  unfold sndDist at snd
  unfold fstDist at fst
  rw [fst,snd,(shared_marginals ν).2.2,shared_information,shannonEntropy_uniform,ZMod.card]
  exact ⟨(shared_marginals ν).1,(shared_marginals ν).2.1,(shared_marginals ν).2.2,rfl⟩


section PairHistory

variable {B : Type} [Fintype B] [DecidableEq B] (G : QuantumHistory J B)
  (ν : ProbDist (ZMod L)) (drive : ℕ → J → ZMod L)

def movePair (ρ : DensityMatrix (J × PhasePair L)) : DensityMatrix (J × PhasePair L) where
  mat := ρ.mat.submatrix (pairMotion speed 1).symm (pairMotion speed 1).symm
  posSemidef := ρ.posSemidef.submatrix _
  trace_eq_one := by
    change (∑ p, ρ.mat ((pairMotion speed 1).symm p) ((pairMotion speed 1).symm p)) = 1
    rw [Equiv.sum_comp (pairMotion speed 1).symm (fun p => ρ.mat p p)]
    exact ρ.trace_eq_one

theorem movePair_entropy (ρ : DensityMatrix (J × PhasePair L)) :
    vonNeumannEntropy (movePair speed ρ) = vonNeumannEntropy ρ := by
  let σ := (pairMotion speed 1)⁻¹
  apply entropy_conj (U := σ.permMatrix ℂ)
  · rw [conjTranspose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]
  rw [conjTranspose_permMatrix]
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

omit [Fintype B] [DecidableEq B] in
theorem pair_extended (m : ℕ) :
    let U := G.U m ⊗ₖ (1 : Matrix (PhasePair L) (PhasePair L) ℂ)
    Uᴴ * U = 1 := by
  simp only [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
    G.unitary m,Matrix.one_mul,one_kronecker_one]

def pairRun : ℕ → DensityMatrix (J × PhasePair L)
  | 0 => kronDensity G.ρ₀ (classicalState (sharedPhase ν))
  | m+1 => movePair (drive m) (unitaryConjDensity (pair_extended (L := L) G m) (pairRun m))

omit [Fintype B] [DecidableEq B] in
theorem pair_total (m : ℕ) :
    vonNeumannEntropy (pairRun G ν drive m) =
      vonNeumannEntropy G.ρ₀ + vonNeumannEntropy (classicalState (sharedPhase ν)) := by
  induction m with
  | zero => rw [pairRun,entropy_kron]
  | succ m ih =>
    rw [pairRun,movePair_entropy,← ih]
    exact entropy_conj (pair_extended (L := L) G m) rfl

theorem pair_local (U : Matrix J J ℂ) (R : Matrix (J × PhasePair L) (J × PhasePair L) ℂ)
    (a b : PhasePair L) (i j : J) :
    unitaryConj (U ⊗ₖ (1 : Matrix (PhasePair L) (PhasePair L) ℂ)) R (i,a) (j,b) =
      ∑ l, (∑ h, U i h * R (h,a) (l,b)) * Uᴴ l j := by
  simp [unitaryConj,conjTranspose_kronecker,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype B] [DecidableEq B] in
theorem pair_factor (m : ℕ) (i j : J) (a b : PhasePair L) :
    (pairRun G ν drive m).mat (i,a) (j,b) =
      (stored ProbDist.uniform G drive m).mat (i,a.1) (j,b.1) *
        (classicalState ν).mat (relative a) (relative b) := by
  induction m generalizing i j a b with
  | zero =>
    rcases a with ⟨x,y⟩
    rcases b with ⟨w,z⟩
    by_cases h : x = w
    · subst w
      by_cases g : y = z
      · subst z
        simp [pairRun,kronDensity,stored,joint,shift,classicalState,shared_density,
          relative,ProbDist.uniform,ZMod.card,mul_assoc]
      simp [pairRun,kronDensity,stored,joint,shift,classicalState,relative,g]
    simp [pairRun,kronDensity,stored,joint,shift,classicalState,h]
  | succ m ih =>
    simp only [pairRun,stored,movePair,moved,unitaryConjDensity,submatrix_apply,
      pairMotion,shift,Equiv.coe_fn_symm_mk,one_smul,pair_local,local_entry,ih,
      relative,sub_sub_sub_cancel_right]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_right_comm _ ((G.U m)ᴴ l j),Finset.sum_mul]
    simp only [mul_assoc,Finset.sum_mul]


omit [Fintype B] [DecidableEq B] in
theorem pair_system (m : ℕ) :
    margL (pairRun G ν drive m) = margL (stored ProbDist.uniform G drive m) := by
  apply DensityMatrix.ext
  ext i j
  simp only [margL,partialTraceRight_apply,Fintype.sum_prod_type,pair_factor,relative,
    ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have norm : (∑ b, (classicalState ν).mat (b-a) (b-a)) = 1 :=
    (Equiv.sum_comp (Equiv.subRight a) (fun b => (classicalState ν).mat b b)).trans
      (classicalState ν).trace_eq_one
  rw [norm,mul_one]

omit [Fintype B] [DecidableEq B] in
theorem pair_register (m : ℕ) :
    margM (pairRun G ν drive m) = classicalState (sharedPhase ν) := by
  apply DensityMatrix.ext
  ext ⟨a,b⟩ ⟨c,e⟩
  have h := congrArg (fun R => R.mat a c) (blind_register G drive m)
  simp only [margM,partialTraceLeft_apply] at h
  simp only [margM,partialTraceLeft_apply,pair_factor,← Finset.sum_mul,h]
  by_cases eq : a = c
  · subst c
    by_cases g : b = e
    · subst e
      simp [classicalState,relative,ProbDist.uniform,shared_density,ZMod.card]
    simp [classicalState,relative,g]
  simp [classicalState,eq]

omit [Fintype B] [DecidableEq B] in
theorem pair_information (m : ℕ) :
    CutStationarity.mutualInfo (pairRun G ν drive m) =
      CutStationarity.mutualInfo (stored ProbDist.uniform G drive m) := by
  rw [accumulated,CutStationarity.mutualInfo,pair_register,pair_system,pair_total]
  ring

omit [Fintype B] [DecidableEq B] in
theorem pair_timing (m : ℕ) :
    pushDist relative (diagDist (margM (pairRun G ν drive m))) = ν := by
  rw [pair_register]
  have e : diagDist (classicalState (sharedPhase ν)) = sharedPhase ν := by
    ext z
    simp [diagDist,classicalState]
  rw [e]
  exact (shared_marginals ν).2.2


theorem pair_window {a b : ℕ} (h : a ≤ b) (size : places G b ∣ L) :
    let run := pairRun G ν (stride G L)
    CutStationarity.mutualInfo (run b) - CutStationarity.mutualInfo (run a) =
      vonNeumannEntropy (G.state b) - vonNeumannEntropy (G.state a) := by
  dsimp only
  have safe := safe_schedule G size
  rw [pair_information,pair_information,accumulated,accumulated,
    reuse _ _ _ safe le_rfl,reuse _ _ _ safe h]
  ring

def pairGain {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (law : ProbDist (ZMod L)) :=
  let hist := (D.quantum.quantum k).hist
  let run := pairRun hist law (stride hist L)
  CutStationarity.mutualInfo (run (D.cut.pencil k).q) -
    CutStationarity.mutualInfo (run (D.cut.pencil k).p)

def requiredSlots {H : Measurer d} (D : Reading H) (k : Fin d → ℝ) :=
  places (D.quantum.quantum k).hist (D.cut.pencil k).q

theorem pair_gain_eq {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (size : requiredSlots D k ∣ L) :
    pairGain D k ν = entropy D k := by
  unfold pairGain
  dsimp only
  rw [pair_window _ ν (D.cut.pencil k).hpq size]
  simp only [entropy,produced,density_eq]

theorem pair_field {M : Type} {region : Geometry.Region M d} {ms : MeasurerField region}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (floor : ℕ) :
    (∃ Λ : ℝ, ∀ x : M,
      region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • region.T x) ↔
      ∀ x k, IsNull k → ∀ (N : ℕ) [NeZero N], floor < N → requiredSlots (R x) k ∣ N →
        ∀ law : ProbDist (ZMod N), pairGain (R x) k law =
          (ms.measurer x).η * (ms.measurer x).deltaA k := by
  rw [field R E hd]
  constructor
  · intro area x k hk N _ _ enough law
    rw [pair_gain_eq law _ _ enough,area x k hk]
  intro all x k hk
  let n := requiredSlots (R x) k
  have pos : 0 < n := places_pos _ _
  have ge : floor < n * (floor+1) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self floor) (Nat.le_mul_of_pos_left _ pos)
  let : NeZero (n * (floor+1)) := ⟨(Nat.zero_lt_of_lt ge).ne'⟩
  have dv : requiredSlots (R x) k ∣ n * (floor+1) := dvd_mul_right _ _
  have a := all x k hk _ ge dv ProbDist.uniform
  rwa [pair_gain_eq _ _ _ dv] at a


def endPhase {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (law : ProbDist (ZMod L)) :=
  let hist := (D.quantum.quantum k).hist
  pushDist relative (diagDist (margM (pairRun hist law (stride hist L) (D.cut.pencil k).q)))

def contrastingRecords {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (p : ProbDist Bool) (m N : ℕ) [NeZero (2*m)] [NeZero N] :=
  let scan := fun law : ProbDist (ZMod N) =>
    timedLaw (endPhase D k law) p (1 : Fin (2*m)) (m+m)
  blind (scan ProbDist.uniform) ∧ ¬ blind (scan (ProbDist.pointMass 0))

theorem pair_contrast_field {M : Type} {region : Geometry.Region M d} {ms : MeasurerField region}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (P : LadderState ℕ) (extra m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) :
    (∃ Λ : ℝ, ∀ x : M,
      region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • region.T x) ↔
      ∀ x k, IsNull k → ∀ (N : ℕ) [NeZero N], m+m < N → requiredSlots (R x) k ∣ N →
        (∀ law : ProbDist (ZMod N), pairGain (R x) k law =
          (ms.measurer x).η * (ms.measurer x).deltaA k) ∧
        contrastingRecords (R x) k (gateTies P (centre_inside fullBand).1 (extra+2) 0 0) m N := by
  rw [pair_field R E hd (m+m)]
  constructor
  · intro area x k hk N _ long enough
    refine ⟨area x k hk N long enough,?_⟩
    simp only [contrastingRecords,endPhase,pair_timing]
    exact (phase_contrast P extra m ne hm long).2
  exact fun h x k hk N _ long enough => (h x k hk N long enough).1


section Readout

def gateBit (P : LadderState ℕ) (k : ℕ) :=
  gateTies P (centre_inside fullBand).1 (k+2) 0 0

def bitRead (k : ℕ) (x : Fin (9^(k+2))) : Bool := decide (x.val < 5^(k+2))

def ringSizeNeeded (k r : ℕ) : ℕ := (9^(k+2))^r

theorem bit_chance (P : LadderState ℕ) (k : ℕ) :
    (gateBit P k).prob true = (5/9 : ℝ)^(k+2) := by
  change tieRate P _ _ _ _ = _
  rw [tie_rate,collision_eq]
  norm_num [centre,fullBand]

theorem bit_readout (P : LadderState ℕ) (k : ℕ) :
    pushDist (bitRead k) ProbDist.uniform = gateBit P k := by
  let q := pushDist (bitRead k) ProbDist.uniform
  have yes : q.prob true = (gateBit P k).prob true := by
    rw [bit_chance]
    unfold q
    rw [pushDist_prob]
    simp only [bitRead,decide_eq_true_eq,ProbDist.uniform,Finset.sum_const,
      nsmul_eq_mul,Fintype.card_fin,Fin.card_filter_val_lt,
      min_eq_right (Nat.pow_le_pow_left (by decide : 5 ≤ 9) (k+2))]
    simp [div_eq_mul_inv,mul_pow]
  change q = _
  ext b
  cases b
  · have u := q.sum_eq_one
    have v := (gateBit P k).sum_eq_one
    rw [Fintype.sum_bool] at u v
    linarith
  exact yes

theorem uniform_split {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    [DecidableEq Y] [DecidableEq Z] (e : ZMod L ≃ Y × Z) :
    pushDist e ProbDist.uniform = ProbDist.uniform.prod ProbDist.uniform := by
  ext x
  rw [pushDist_prob,Finset.sum_filter,Finset.sum_eq_single (e.symm x)]
  · simp [ProbDist.uniform,ProbDist.prod,Fintype.card_congr e,Fintype.card_prod,mul_comm]
  · intro y _ h
    exact ite_eq_right (fun g => h (e.eq_symm_apply.mpr g))
  · simp

theorem ring_readout (P : LadderState ℕ) (k r : ℕ) {s : ℕ} [NeZero s]
    (e : ZMod L ≃ (Fin r → Fin (9^(k+2))) × Fin s) :
    pushDist (fun a i => bitRead k ((e a).1 i)) ProbDist.uniform =
      independentCopies r (gateBit P k) := by
  have h : pushDist (fun a => (e a).1) ProbDist.uniform =
      independentCopies r (ProbDist.uniform (Ω := Fin (9^(k+2)))) := by
    have g := congrArg (pushDist Prod.fst) (uniform_split e)
    rw [pushDist_pushDist] at g
    refine g.trans ((fstDist_prod _ _).trans ?_)
    ext w
    simp [ProbDist.uniform,independentCopies,ProbDist.pi]
  have z := congrArg (pushDist (fun w : Fin r → Fin (9^(k+2)) => fun i => bitRead k (w i))) h
  rw [pushDist_pushDist,independentCopies,map_product,bit_readout P] at z
  exact z

theorem ring_required (P : LadderState ℕ) (k r : ℕ) (f : ZMod L → Fin r → Bool)
    (law : pushDist f ProbDist.uniform = independentCopies r (gateBit P k)) :
    ringSizeNeeded k r ∣ L := by
  let count := (Finset.univ.filter (fun a => f a = fun _ => true)).card
  have e := congrArg (fun q => q.prob (fun _ => true)) law
  simp only [pushDist_prob,ProbDist.uniform,Finset.sum_const,nsmul_eq_mul,ZMod.card,
    independentCopies,ProbDist.pi,bit_chance,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,div_pow] at e
  have h : (count : ℝ) / L = ((5:ℝ)^(k+2))^r / ((9:ℝ)^(k+2))^r := by
    rw [div_eq_mul_inv]
    exact e
  have nz : 0 < L := NeZero.pos _
  have g : count * (9^(k+2))^r = (5^(k+2))^r * L := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  have cop := ((show Nat.Coprime 9 5 by decide).pow (k+2) (k+2)).pow r r
  exact cop.dvd_of_dvd_mul_left (g ▸ dvd_mul_left _ _ : (9^(k+2))^r ∣ (5^(k+2))^r * L)


def phaseRead {r : ℕ} (f : ZMod L → Fin r → Bool) (z : PhasePair L) :=
  (relative z,f z.1)

theorem split_readout {r : ℕ} (f : ZMod L → Fin r → Bool) (law : ProbDist (ZMod L)) :
    pushDist (phaseRead f) (sharedPhase law) =
      law.prod (pushDist f ProbDist.uniform) := by
  ext ⟨c,w⟩
  rw [sharedPhase,pushDist_pushDist,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Function.comp_apply,phaseRead,alignCoords,Equiv.coe_fn_mk,relative,
    add_sub_cancel_right,Prod.mk.injEq,ProbDist.prod,pushDist_prob,Finset.sum_filter,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = w <;> simp [h,mul_comm]

def supplies (P : LadderState ℕ) (k r : ℕ) (f : ZMod L → Fin r → Bool) :=
  ∀ law : ProbDist (ZMod L), pushDist (phaseRead f) (sharedPhase law) =
    law.prod (independentCopies r (gateBit P k))

theorem supply_size (P : LadderState ℕ) (k r : ℕ) :
    (∃ f : ZMod L → Fin r → Bool, supplies P k r f) ↔ ringSizeNeeded k r ∣ L := by
  constructor
  · rintro ⟨f,h⟩
    apply ring_required P k r f
    have e := h ProbDist.uniform
    rw [split_readout] at e
    simpa only [sndDist_prod] using congrArg sndDist e
  rintro ⟨s,h⟩
  have : NeZero s := ⟨by intro z; rw [z,mul_zero] at h; exact NeZero.ne L h⟩
  let e : ZMod L ≃ (Fin r → Fin (9^(k+2))) × Fin s :=
    Fintype.equivOfCardEq (by simpa [ZMod.card,Fintype.card_prod,ringSizeNeeded] using h)
  refine ⟨fun a i => bitRead k ((e a).1 i),fun law => ?_⟩
  rw [split_readout,ring_readout P k r e]

def phaseScan {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (law : ProbDist (ZMod L)) (f : ZMod L → Fin r → Bool) (t : ℕ) :=
  let hist := (D.quantum.quantum k).hist
  let last := pairRun hist law (stride hist L) (D.cut.pencil k).q
  pushDist (phasedView (1 : Fin r) t ∘ phaseRead f) (diagDist (margM last))

theorem scan_law {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (law : ProbDist (ZMod L)) (P : LadderState ℕ) (extra : ℕ)
    (f : ZMod L → Fin r → Bool) (h : supplies P extra r f) (t : ℕ) :
    phaseScan D k law f t = timedLaw law (gateBit P extra) (1 : Fin r) t := by
  have e : diagDist (classicalState (sharedPhase law)) = sharedPhase law := by
    ext z
    simp [diagDist,classicalState]
  unfold phaseScan
  dsimp only
  rw [pair_register,e,← pushDist_pushDist,h]
  rfl


theorem pair_required (P : LadderState ℕ) (k r : ℕ) (g : PhasePair L → Fin r → Bool)
    (law : pushDist g (sharedPhase (ProbDist.pointMass 0)) = independentCopies r (gateBit P k)) :
    ringSizeNeeded k r ∣ L := by
  apply ring_required P k r (fun a => g (a,a))
  rw [← law,sharedPhase,pushDist_pushDist]
  ext w
  rw [← singleton_event,← singleton_event _ w,← mapped_event,← mapped_event,product_event]
  simp only [point_event,Function.comp_apply,alignCoords,Equiv.coe_fn_mk,zero_add,mul_ite,
    mul_one,mul_zero]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : g (x,x) = w <;> simp [e]

theorem ring_entropy (P : LadderState ℕ) (k r : ℕ) (f : ZMod L → Fin r → Bool)
    (h : supplies P k r f) :
    r * firstEntropy P k ≤ Real.log L := by
  have e := h ProbDist.uniform
  rw [split_readout] at e
  have g : pushDist f ProbDist.uniform = independentCopies r (gateBit P k) := by
    simpa only [sndDist_prod] using congrArg sndDist e
  have b := independent_budget _ _ f g
  rw [shannonEntropy_uniform,ZMod.card] at b
  exact b

theorem readout_contrast {H : Measurer d} (D : Reading H) (k : Fin d → ℝ)
    (P : LadderState ℕ) (extra m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) (longer : m+m < L)
    (fit : ringSizeNeeded extra (2*m) ∣ L) :
    ∃ f : ZMod L → Fin (2*m) → Bool, supplies P extra (2*m) f ∧
      blind (phaseScan D k ProbDist.uniform f (m+m)) ∧
      ¬ blind (phaseScan D k (ProbDist.pointMass 0) f (m+m)) := by
  obtain ⟨f,h⟩ := (supply_size P extra (2*m)).mpr fit
  refine ⟨f,h,?_⟩
  rw [scan_law D k _ P extra f h,scan_law D k _ P extra f h]
  exact (phase_contrast P extra m ne hm longer).2

theorem readout_field {M : Type} {region : Geometry.Region M d} {ms : MeasurerField region}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (P : LadderState ℕ) (extra m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) :
    (∃ Λ : ℝ, ∀ x : M,
      region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • region.T x) ↔
      ∀ x k, IsNull k → ∃ (N : ℕ) (_ : NeZero N), m+m < N ∧ requiredSlots (R x) k ∣ N ∧
        (∀ law : ProbDist (ZMod N), pairGain (R x) k law =
          (ms.measurer x).η * (ms.measurer x).deltaA k) ∧
        ∃ f : ZMod N → Fin (2*m) → Bool, supplies P extra (2*m) f ∧
          blind (phaseScan (R x) k ProbDist.uniform f (m+m)) ∧
          ¬ blind (phaseScan (R x) k (ProbDist.pointMass 0) f (m+m)) := by
  constructor
  · intro h x k hk
    let a := requiredSlots (R x) k
    let b := ringSizeNeeded extra (2*m)
    let N := a*b*(m+m+1)
    have ha : 0 < a := places_pos _ _
    have hb : 0 < b := by unfold b ringSizeNeeded; positivity
    have big : m+m < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb))
    have inst : NeZero N := ⟨(Nat.zero_lt_of_lt big).ne'⟩
    have size : a ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have fit : b ∣ N := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact ⟨N,inst,big,size,(pair_field R E hd (m+m)).mp h x k hk N big size,
      readout_contrast (R x) k P extra m ne hm big fit⟩
  intro h
  apply (field R E hd).mpr
  intro x k hk
  obtain ⟨N,inst,_,size,area,_⟩ := h x k hk
  have e := area ProbDist.uniform
  rwa [pair_gain_eq _ _ _ size] at e


section WordReadout
open PairBalance PairBalance.Supply

abbrev TritWord (k : ℕ) := Fin k → Fin 3
abbrev TritPair (k : ℕ) := TritWord k × TritWord k

def tritBit (a : Fin 3) : Bool := decide (a = 0)

def wordRead {k : ℕ} (a : TritWord k) : Bits k := fun i => tritBit (a i)

def auxRead {k : ℕ} (a : TritPair k) : Aux k := (wordRead a.1,wordRead a.2)

def wordMatch {k : ℕ} (a : Aux k) : Bool := decide (a.1 = a.2)

theorem trit_law (b : Bool) :
    (pushDist tritBit ProbDist.uniform).prob b = Supply.bit (centre fullBand) b := by
  rw [pushDist_prob,Finset.sum_filter,Fin.sum_univ_three]
  cases b <;> norm_num [tritBit,ProbDist.uniform,Supply.bit,centre,fullBand]

theorem word_law (k : ℕ) :
    pushDist (wordRead (k := k)) ProbDist.uniform = words (centre_inside fullBand).1 k := by
  have eq : (ProbDist.uniform (Ω := TritWord k)) =
      independentCopies k (ProbDist.uniform (Ω := Fin 3)) := by
    ext w
    simp [ProbDist.uniform,independentCopies,ProbDist.pi,TritWord]
  unfold wordRead
  rw [eq,independentCopies,map_product]
  ext w
  simp only [ProbDist.pi,trit_law,words,Supply.source]

theorem aux_law (k : ℕ) :
    pushDist (auxRead (k := k)) ProbDist.uniform = reservoir (centre_inside fullBand).1 k := by
  have eq : (ProbDist.uniform (Ω := TritPair k)) =
      (ProbDist.uniform (Ω := TritWord k)).prod ProbDist.uniform := by
    ext w
    simp [ProbDist.uniform,ProbDist.prod,TritPair]
  rw [eq,reservoir,← word_law]
  ext ⟨x,y⟩
  simp only [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,auxRead,Prod.mk.injEq,
    ProbDist.prod]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : wordRead a = x <;> by_cases g : wordRead b = y <;> simp [h,g]

theorem word_match_law (P : LadderState ℕ) (k : ℕ) :
    pushDist wordMatch (reservoir (centre_inside fullBand).1 (k+2)) = gateBit P k := by
  let q := pushDist wordMatch (reservoir (centre_inside fullBand).1 (k+2))
  have yes : q.prob true = (gateBit P k).prob true := by
    change q.prob true = tieRate P (centre_inside fullBand).1 (k+2) 0 0
    rw [tie_rate,← ties (centre_inside fullBand).1]
    simp [q,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,wordMatch]
  change q = _
  ext b
  cases b
  · have u := q.sum_eq_one
    have v := (gateBit P k).sum_eq_one
    rw [Fintype.sum_bool] at u v
    linarith
  exact yes

theorem trit_size (k : ℕ) : Fintype.card (TritPair k) = 9^k := by
  simp [TritPair,TritWord,← mul_pow]


def wordBank {k r s : ℕ} (e : ZMod L ≃ (Fin r → TritPair (k+2)) × Fin s)
    (a : ZMod L) (i : Fin r) := auxRead ((e a).1 i)

theorem bank_reservoir (k r : ℕ) {s : ℕ} [NeZero s]
    (e : ZMod L ≃ (Fin r → TritPair (k+2)) × Fin s) :
    pushDist (wordBank e) ProbDist.uniform =
      independentCopies r (reservoir (centre_inside fullBand).1 (k+2)) := by
  have h : pushDist (fun a => (e a).1) ProbDist.uniform =
      independentCopies r (ProbDist.uniform (Ω := TritPair (k+2))) := by
    have g := congrArg (pushDist Prod.fst) (uniform_split e)
    rw [pushDist_pushDist] at g
    refine g.trans ((fstDist_prod _ _).trans ?_)
    ext w
    simp [ProbDist.uniform,independentCopies,ProbDist.pi,mul_pow]
  have z := congrArg (pushDist (fun w : Fin r → TritPair (k+2) => fun i => auxRead (w i))) h
  rw [pushDist_pushDist,independentCopies,map_product,aux_law] at z
  exact z

def compares {k r : ℕ} (f : ZMod L → Fin r → Aux k) (a : ZMod L) (i : Fin r) :=
  wordMatch (f a i)

theorem compare_supply (P : LadderState ℕ) (k r : ℕ)
    (f : ZMod L → Fin r → Aux (k+2))
    (hf : pushDist f ProbDist.uniform =
      independentCopies r (reservoir (centre_inside fullBand).1 (k+2))) :
    supplies P k r (compares f) := by
  have z := congrArg (pushDist (fun w : Fin r → Aux (k+2) => fun i => wordMatch (w i))) hf
  rw [pushDist_pushDist,independentCopies,map_product,word_match_law P] at z
  intro law
  rw [split_readout]
  exact congrArg (ProbDist.prod law) z


def fullWords (k r : ℕ) (f : ZMod L → Fin r → Aux (k+2)) :=
  pushDist f ProbDist.uniform = independentCopies r (reservoir (centre_inside fullBand).1 (k+2))

theorem words_fit (P : LadderState ℕ) (k r : ℕ) :
    (∃ f : ZMod L → Fin r → Aux (k+2), fullWords k r f) ↔ ringSizeNeeded k r ∣ L := by
  constructor
  · rintro ⟨f,h⟩
    exact (supply_size P k r).mp ⟨_,compare_supply P k r f h⟩
  rintro ⟨s,h⟩
  have : NeZero s := ⟨by intro z; rw [z,mul_zero] at h; exact NeZero.ne L h⟩
  let e : ZMod L ≃ (Fin r → TritPair (k+2)) × Fin s :=
    Fintype.equivOfCardEq (by
      rw [ZMod.card,Fintype.card_prod,Fintype.card_fun,trit_size,Fintype.card_fin,Fintype.card_fin]
      exact h)
  exact ⟨wordBank e,bank_reservoir k r e⟩

def endWords {H : Measurer d} (D : Reading H) (u : Fin d → ℝ)
    (law : ProbDist (ZMod L)) {k r : ℕ} (f : ZMod L → Fin r → Aux k) :=
  let hist := (D.quantum.quantum u).hist
  let last := pairRun hist law (stride hist L) (D.cut.pencil u).q
  pushDist (f ∘ Prod.fst) (diagDist (margM last))

theorem end_reservoir {H : Measurer d} (D : Reading H) (u : Fin d → ℝ)
    (law : ProbDist (ZMod L)) {k r : ℕ} (f : ZMod L → Fin r → Aux (k+2))
    (hf : fullWords k r f) :
    endWords D u law f = independentCopies r (reservoir (centre_inside fullBand).1 (k+2)) := by
  have e : diagDist (classicalState (sharedPhase law)) = sharedPhase law := by
    ext z
    simp [diagDist,classicalState]
  unfold endWords
  dsimp only
  rw [pair_register,e,sharedPhase,pushDist_pushDist]
  have first : pushDist Prod.fst ((ProbDist.uniform (Ω := ZMod L)).prod law) = ProbDist.uniform :=
    fstDist_prod _ _
  have g := congrArg (pushDist f) first
  rw [pushDist_pushDist] at g
  exact g.trans hf

theorem word_dephase {H : Measurer d} (D : Reading H) (u : Fin d → ℝ)
    (law : ProbDist (ZMod L)) {k r : ℕ} (f : ZMod L → Fin r → Aux (k+2))
    (hf : fullWords k r f) (i : Fin r) (ρ : Matrix Qubit Qubit ℂ) :
    let aux := pushDist (fun w => w i) (endWords D u law f)
    trMem (unitaryConj (gate (k+2) (angle (centre fullBand) (k+2)))
      (ρ ⊗ₖ (classicalState aux).mat)) = pinch id ρ := by
  dsimp only
  rw [end_reservoir D u law f hf,(copy_marginals _ i).1]
  apply ContactField.dephase (centre_inside fullBand).1
  rw [collision_eq]
  have h : (1 + centre fullBand ^ 2) / (1 + centre fullBand) ^ 2 = 5/9 := by
    norm_num [centre,fullBand]
  rw [h,pow_add]
  have b := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 5/9) (by norm_num : (5 : ℝ)/9 ≤ 1) (n := k)
  linarith


theorem word_field {M : Type} {region : Geometry.Region M d} {ms : MeasurerField region}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (P : LadderState ℕ) (extra m : ℕ) [NeZero (2*m)]
    (ne : (1 : Fin (2*m)) ≠ -1) (hm : 1 < m) :
    (∃ Λ : ℝ, ∀ x : M,
      region.R x - ((1 / 2 : ℝ) * minkowskiTrace (region.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • region.T x) ↔
      ∀ x k, IsNull k → ∃ (N : ℕ) (_ : NeZero N), m+m < N ∧ requiredSlots (R x) k ∣ N ∧
        (∀ law : ProbDist (ZMod N), pairGain (R x) k law =
          (ms.measurer x).η * (ms.measurer x).deltaA k) ∧
        ∃ f : ZMod N → Fin (2*m) → Aux (extra+2), fullWords extra (2*m) f ∧
          supplies P extra (2*m) (compares f) ∧
          (∀ (law : ProbDist (ZMod N)) (i : Fin (2*m)) (ρ : Matrix Qubit Qubit ℂ),
            let aux := pushDist (fun w => w i) (endWords (R x) k law f)
            trMem (unitaryConj (gate (extra+2) (angle (centre fullBand) (extra+2)))
              (ρ ⊗ₖ (classicalState aux).mat)) = pinch id ρ) ∧
          blind (phaseScan (R x) k ProbDist.uniform (compares f) (m+m)) ∧
          ¬ blind (phaseScan (R x) k (ProbDist.pointMass 0) (compares f) (m+m)) := by
  rw [readout_field R E hd P extra m ne hm]
  constructor
  · intro h x u hu
    obtain ⟨N,inst,big,size,area,g,hg,_⟩ := h x u hu
    have fit := (supply_size P extra (2*m)).mp ⟨g,hg⟩
    obtain ⟨f,hf⟩ := (words_fit P extra (2*m)).mpr fit
    have good := compare_supply P extra (2*m) f hf
    refine ⟨N,inst,big,size,area,f,hf,good,(fun law i ρ => word_dephase (R x) u law f hf i ρ),?_⟩
    rw [scan_law (R x) u _ P extra _ good,scan_law (R x) u _ P extra _ good]
    exact (phase_contrast P extra m ne hm big).2
  intro h x u hu
  obtain ⟨N,inst,big,size,area,f,_,good,_,contrast⟩ := h x u hu
  exact ⟨N,inst,big,size,area,compares f,good,contrast⟩


section Quarter
variable {q : ℝ} (hq : 0 < q)

theorem swap_cancel {k : ℕ} (z : Aux k) (h : wordMatch z = false) (a : ℝ) :
    tag a z + tag a z.swap = 0 ↔ Real.cos a = 0 := by
  have ne : z.1 ≠ z.2 := by simpa [wordMatch] using h
  rw [ContactField.reflected]
  simp [ne,-Complex.ofReal_cos]

theorem quarter_mean (k : ℕ) :
    ∑ z : Aux k, (reservoir hq k).prob z * tag (Real.pi/2) z =
      ((collision q ^ k : ℝ) : ℂ) := by
  let a := Real.pi/2
  let p := fun z : Aux k => ((reservoir hq k).prob z : ℂ)
  have flip : (∑ z, p z * tag a z.swap) = ∑ z, p z * tag a z := by
    rw [← (Equiv.prodComm (Bits k) (Bits k)).sum_comp (fun z => p z * tag a z)]
    apply Finset.sum_congr rfl
    intro z _
    simp [p,reservoir,ProbDist.prod,mul_comm]
  have e : (∑ z, p z * tag a z) + (∑ z, p z * tag a z.swap) =
      2 * ((collision q ^ k : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    have sym (z : Aux k) : tag a z + tag a z.swap = if z.1 = z.2 then 2 else 0 := by
      by_cases h : z.1 = z.2
      · simp [ContactField.reflected,h]
      rw [ite_eq_right h]
      exact (swap_cancel z (by simp [wordMatch,h]) a).mpr Real.cos_pi_div_two
    simp only [← mul_add,sym]
    rw [Fintype.sum_prod_type,← ties hq k,Complex.ofReal_sum]
    simp [p,mul_ite,Finset.mul_sum,mul_comm _ (2:ℂ)]
  rw [flip,← two_mul] at e
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e

def quarterJoint {k : ℕ} (p : ProbDist (Aux k)) (ρ : Matrix Qubit Qubit ℂ) :=
  unitaryConj (gate k (Real.pi/2)) (ρ ⊗ₖ (classicalState p).mat)

def flagged {k : ℕ} (b : Bool) (σ : Matrix (Joint k) (Joint k) ℂ) :
    Matrix Qubit Qubit ℂ :=
  Matrix.of fun i j => ∑ z : Aux k, if wordMatch z = b then σ (i,z) (j,z) else 0

theorem flag_total {k : ℕ} (σ : Matrix (Joint k) (Joint k) ℂ) :
    flagged true σ + flagged false σ = trMem σ := by
  ext i j
  simp only [flagged,Matrix.add_apply,Matrix.of_apply,trMem,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases wordMatch z <;> simp

theorem flag_tie (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) :
    flagged true (quarterJoint (reservoir hq k) ρ) = (collision q ^ k) • ρ := by
  ext i j
  rw [flagged,Matrix.of_apply,Fintype.sum_prod_type,Matrix.smul_apply,Complex.real_smul,
    ← ties hq k,Complex.ofReal_sum,Finset.sum_mul]
  simp [wordMatch,quarterJoint,entry,phase,tag,classicalState,Matrix.kroneckerMap_apply,mul_comm]

theorem quarter_total (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) :
    trMem (quarterJoint (reservoir hq k) ρ) =
      (collision q ^ k) • ρ + (1 - collision q ^ k) • pinch id ρ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sub,
    Complex.ofReal_one,quarterJoint]
  by_cases same : i = j
  · subst j
    simp only [trMem,unchanged,Matrix.kroneckerMap_apply,classicalState,diagonal_apply_eq,
      ← Finset.mul_sum,← Complex.ofReal_sum,ProbDist.sum_eq_one,Complex.ofReal_one,
      mul_one,pinch_apply,ite_true]
    ring
  have e := quarter_mean hq k
  have ec := congrArg (conj : ℂ → ℂ) e
  simp only [map_sum,map_mul,Complex.conj_ofReal] at ec
  fin_cases i <;> fin_cases j <;> try contradiction
  · simp [trMem,entry,phase,classicalState,Matrix.kroneckerMap_apply,pinch_apply,mul_assoc,
      ← Finset.mul_sum,ec]
    ring
  · simp [trMem,entry,phase,classicalState,Matrix.kroneckerMap_apply,pinch_apply,
      mul_comm (tag _ _),mul_assoc,← Finset.mul_sum,e]
    ring

theorem flag_mismatch (k : ℕ) (ρ : Matrix Qubit Qubit ℂ) :
    flagged false (quarterJoint (reservoir hq k) ρ) =
      (1 - collision q ^ k) • pinch id ρ := by
  apply add_left_cancel (a := flagged true (quarterJoint (reservoir hq k) ρ))
  rw [flag_total,quarter_total,flag_tie]

end Quarter


theorem quarter_limit {q : ℝ} (hq : 0 < q) (ρ : Matrix Qubit Qubit ℂ) :
    Tendsto (fun k => trMem (quarterJoint (reservoir hq k) ρ)) atTop (𝓝 (pinch id ρ)) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (collision_bounds hq).1 (collision_bounds hq).2
  simp_rw [quarter_total]
  simpa using (t.smul (tendsto_const_nhds (x := ρ))).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub t).smul (tendsto_const_nhds (x := pinch id ρ)))

theorem word_quarter {H : Measurer d} (D : Reading H) (u : Fin d → ℝ)
    (law : ProbDist (ZMod L)) {k r : ℕ} (f : ZMod L → Fin r → Aux (k+2))
    (hf : fullWords k r f) (i : Fin r) (ρ : Matrix Qubit Qubit ℂ) :
    let aux := pushDist (fun w => w i) (endWords D u law f)
    let σ := quarterJoint aux ρ
    flagged true σ = ((5/9 : ℝ) ^ (k+2)) • ρ ∧
    flagged false σ = (1 - (5/9 : ℝ) ^ (k+2)) • pinch id ρ ∧
    trMem σ = ((5/9 : ℝ) ^ (k+2)) • ρ + (1 - (5/9 : ℝ) ^ (k+2)) • pinch id ρ := by
  dsimp only
  rw [end_reservoir D u law f hf,(copy_marginals _ i).1,flag_tie,flag_mismatch,quarter_total]
  have h : collision (centre fullBand) = 5/9 := by
    rw [collision_eq]
    norm_num [centre,fullBand]
  simp [h]


section QuarterCost
variable {q : ℝ} (hq : 0 < q)

def quarterState (k : ℕ) (ρ : DensityMatrix Qubit) :=
  unitaryConjDensity (ContactField.unit k (Real.pi/2))
    (kronDensity ρ (classicalState (reservoir hq k)))

def fullGain (ρ : DensityMatrix Qubit) :=
  vonNeumannEntropy (pinchDensity id ρ) - vonNeumannEntropy ρ

theorem quarter_account (k : ℕ) (ρ : DensityMatrix Qubit) :
    let J := quarterState hq k ρ
    margM J = classicalState (reservoir hq k) ∧
    CutStationarity.mutualInfo J = vonNeumannEntropy (margL J) - vonNeumannEntropy ρ ∧
    0 ≤ fullGain ρ - CutStationarity.mutualInfo J ∧
    fullGain ρ - CutStationarity.mutualInfo J ≤ collision q ^ k * fullGain ρ := by
  let J := quarterState hq k ρ
  let V := margL J
  have a : margM J = classicalState (reservoir hq k) :=
    DensityMatrix.ext (fixed_aux (Real.pi/2) hq ρ)
  have e : vonNeumannEntropy J = vonNeumannEntropy (kronDensity ρ (classicalState (reservoir hq k))) :=
    vonNeumann_unitaryConj (ContactField.unit k (Real.pi/2)) _
  have info : CutStationarity.mutualInfo J = vonNeumannEntropy V - vonNeumannEntropy ρ := by
    rw [CutStationarity.mutualInfo,a,e,entropy_kron]
    unfold V
    ring
  have eq : V.mat = _ := quarter_total hq k ρ.mat
  have diag : ∀ i, V.mat i i = ρ.mat i i := by
    intro i
    rw [eq]
    simp [pinch_apply,Complex.real_smul]
    ring
  have off : V.mat 1 0 = ρ.mat 1 0 * ((collision q ^ k : ℝ) : ℂ) := by
    rw [eq]
    simp [pinch_apply,Complex.real_smul,mul_comm]
  obtain ⟨p,h⟩ := collision_bounds hq
  have ab := abs_of_nonneg (pow_nonneg p k)
  have hr : |collision q ^ k| ≤ 1 := ab.trans_le (pow_le_one₀ p h.le)
  have z : fullGain ρ - CutStationarity.mutualInfo J = fullGain V := by
    rw [info,fullGain,fullGain,same_pinching ρ V diag]
    ring
  refine ⟨a,info,?_,?_⟩
  · rw [z]
    exact sub_nonneg.mpr (vonNeumann_pinch_ge id V)
  rw [z]
  simpa only [ab,fullGain] using residual_cost ρ V _ hr diag off

theorem quarter_information (ρ : DensityMatrix Qubit) :
    Tendsto (fun k => CutStationarity.mutualInfo (quarterState hq k ρ)) atTop (𝓝 (fullGain ρ)) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (collision_bounds hq).1 (collision_bounds hq).2
  have low := (tendsto_const_nhds (x := fullGain ρ)).sub (t.mul_const (fullGain ρ))
  rw [zero_mul,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_ ?_
  · intro k
    exact sub_le_comm.mp (quarter_account hq k ρ).2.2.2
  intro k
  exact sub_nonneg.mp (quarter_account hq k ρ).2.2.1

def comparisonLaw (k : ℕ) := pushDist wordMatch (reservoir hq k)

theorem comparison_entropy (k : ℕ) :
    shannonEntropy (comparisonLaw hq k) = Real.binEntropy (collision q ^ k) := by
  have yes : (comparisonLaw hq k).prob true = collision q ^ k := by
    rw [← ties hq k]
    simp [comparisonLaw,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,wordMatch]
  have no := (comparisonLaw hq k).sum_eq_one
  rw [Fintype.sum_bool,yes] at no
  rw [shannonEntropy,Fintype.sum_bool,yes,show (comparisonLaw hq k).prob false =
    1 - collision q ^ k by linarith,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem comparison_limit :
    Tendsto (fun k => shannonEntropy (comparisonLaw hq k)) atTop (𝓝 0) := by
  simp_rw [comparison_entropy]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (collision_bounds hq).1 (collision_bounds hq).2
  simpa [Function.comp_def] using Real.binEntropy_continuous.continuousAt.tendsto.comp t

theorem comparison_price (k : ℕ) (bath : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (reservoir hq k) wordMatch (fun _ => ()) false Q ↔
      bath.kT * shannonEntropy (comparisonLaw hq k) ≤ Q := by
  have e := shannonEntropy_push_of_injective
    (show Function.Injective (fun b : Bool => (b,())) from fun _ _ h => congrArg Prod.fst h)
    (pushDist wordMatch (reservoir hq k))
  rw [pushDist_pushDist,Function.comp_def] at e
  rw [RecordRecovery.clear_given_iff,pushDist_const,shannonEntropy_pointMass,sub_zero,e]
  rfl

theorem comparison_shortfall (ρ : DensityMatrix Qubit) (bath : ThermalBath) :
    (∃ i j : Qubit, i ≠ j ∧ ρ.mat i j ≠ 0) ↔
    ∀ᶠ k in atTop, ∃ Q : ℝ, RecordRecovery.ClearGiven bath (reservoir hq k)
      wordMatch (fun _ => ()) false Q ∧
      Q < bath.kT * CutStationarity.mutualInfo (quarterState hq k ρ) := by
  have pos : 0 < fullGain ρ ↔ ∃ i j : Qubit, i ≠ j ∧ ρ.mat i j ≠ 0 :=
    sub_pos.trans (vonNeumann_pinch_gt_iff id ρ)
  rw [← pos]
  constructor
  · intro active
    filter_upwards [(comparison_limit hq).eventually_lt (quarter_information hq ρ) active] with k hk
    exact ⟨_,(comparison_price hq k bath _).mpr le_rfl,mul_lt_mul_of_pos_left hk bath.kT_pos⟩
  intro ev
  obtain ⟨k,Q,clear,small⟩ := ev.exists
  have lt := lt_of_le_of_lt ((comparison_price hq k bath _).mp clear) small
  have h := lt_of_mul_lt_mul_left lt bath.kT_pos.le
  exact lt_of_le_of_lt (shannonEntropy_nonneg _) (h.trans_le
    (sub_nonneg.mp (quarter_account hq k ρ).2.2.1))

end QuarterCost

end WordReadout

end Readout

end PairHistory

end Latch

end Direction

end Inference

end Chart

section QuarterField
open Filter Topology Unification.Unruh InfiniteLadder ThermalDigits ThermalDigits.ContactField
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare.Online.Repeat.Clock.Stop.Memory.History.Scatter.WaveSpace.Joint.Spectrum


open ThermalDigits.Response LedgerFromRecords PairBalance PairBalance.Supply

variable {q : ℝ} (P : LadderState ℕ) (hq : 0 < q)
  {depth size : ℝ → ℕ} {n : ℕ}

def quarterProbe (k l : ℕ) (x : ℝ) :=
  quarterState hq k (unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l)))

theorem quarter_gap (k l : ℕ) (x : ℝ) :
    let g := ContactField.gain P hq l x
    let I := CutStationarity.mutualInfo (quarterProbe P hq k l x)
    0 ≤ g - I ∧ g - I ≤ collision q ^ k * g := by
  let A := classicalState (pair P hq l)
  let U := unitaryConjDensity (Response.unitary x) A
  have g : ContactField.gain P hq l x = fullGain U := by
    rw [fullGain,show vonNeumannEntropy U = vonNeumannEntropy A from vonNeumann_unitaryConj _ _]
    rfl
  dsimp only
  rw [g]
  exact (quarter_account hq k U).2.2

theorem quarter_response (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (a : ℝ) :
    Tendsto (fun t => CutStationarity.mutualInfo
      (quarterProbe P hq (size t) (depth t) (t*a)) / t^2)
      (𝓝[≠] 0) (𝓝 (Response.contrast q * a^2 * (-Real.log q))) := by
  let g := fun t => ContactField.gain P hq (depth t) (t*a)
  let I := fun t => CutStationarity.mutualInfo (quarterProbe P hq (size t) (depth t) (t*a))
  have lim := weak_gain P hq lt deep a
  have vanish := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (collision_bounds hq).1 (collision_bounds hq).2).comp large
  have bound := vanish.mul lim
  rw [zero_mul] at bound
  have gap : Tendsto (fun t => (g t - I t) / t^2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound ?_ ?_
    · intro t
      exact div_nonneg (quarter_gap P hq (size t) (depth t) (t*a)).1 (sq_nonneg _)
    · intro t
      dsimp only [Function.comp_apply]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (quarter_gap P hq (size t) (depth t) (t*a)).2 (sq_nonneg _)
  have e := lim.sub gap
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with t
  rw [sub_div,sub_sub_cancel]

variable (D : ArrayData d n) (initial : Fin n → LadderState ℕ)

def quarterSignal (depth size : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, CutStationarity.mutualInfo (quarterProbe (initial i) (D.valid i).1
      (size t) (depth t) (t * (D.row i ⬝ᵥ k))) / t^2

def quarterFlux (depth size : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * D.ω i *
    (((diagDist (margL (quarterProbe (initial i) (D.valid i).1 (size t)
      (depth t) (t * (D.row i ⬝ᵥ k))))).prob 1 -
      last (initial i) (D.valid i).1 (depth t)) / t^2)

theorem quarter_flux (depth size : ℝ → ℕ) (u : Fin d → ℝ) :
    quarterFlux D initial depth size u = ContactField.heat D initial depth u := by
  funext t
  unfold quarterFlux ContactField.heat
  apply Finset.sum_congr rfl
  intro i _
  have diag (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (l k : ℕ) (x : ℝ) :
      diagDist (margL (quarterProbe P hq k l x)) = observed P hq l x := by
    ext b
    simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
    apply congrArg Complex.re
    let U := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
    change trMem (quarterJoint (reservoir hq k) U.mat) b b = U.mat b b
    rw [quarter_total]
    simp [pinch_apply,Complex.real_smul]
    ring
  rw [diag]

theorem quarter_correlations (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (u : Fin d → ℝ) :
    Tendsto (quarterSignal D initial depth size u)
      (𝓝[≠] 0) (𝓝 (u ⬝ᵥ (D.form D.entropyWeight *ᵥ u))) := by
  rw [ArrayData.quadratic]
  unfold quarterSignal
  apply tendsto_finsetSum
  intro i _
  rw [ArrayData.entropyWeight,mul_right_comm]
  exact quarter_response (initial i) (D.valid i).1 (D.valid i).2 deep large (D.row i ⬝ᵥ u)

theorem quarter_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size u t -
        quarterFlux (modes x) (seed x) depth size u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (quarterFlux (modes x) (seed x) depth size k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [quarter_flux] at test flux
  have bridge (x : M) (u : Fin d → ℝ) :
      Tendsto (fun t => excessSignal (modes x) (seed x) (bath x) depth u t -
        (bath x).kT * quarterSignal (modes x) (seed x) depth size u t) (𝓝[≠] 0) (𝓝 0) := by
    have e := (excess_limit (modes x) (seed x) (bath x) deep u).sub
      ((quarter_correlations (modes x) (seed x) deep large u).const_mul (bath x).kT)
    rw [sub_self] at e
    exact e
  have check : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => excessSignal (modes x) (seed x)
        (bath x) depth u t - ContactField.heat (modes x) (seed x) depth u t) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    obtain ⟨u,i,hit,e⟩ := test x
    refine ⟨u,i,hit,?_⟩
    simpa only [zero_add,sub_add_sub_cancel] using (bridge x u).add e
  rw [← finite_field hd F modes seed deep bath temp check flux]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  constructor
  · intro h
    simpa only [zero_add,sub_add_cancel] using (bridge x k).add h
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using h.sub (bridge x k)

/-- In thermal units the energy gap is -log q. A free coupling can mask
any choice of q in both limiting readings. -/
theorem quarter_fit (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) {target : ℝ} (pos : 0 < target) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun t => CutStationarity.mutualInfo
        (quarterProbe P hq (size t) (depth t) (t*a)) / t^2) (𝓝[≠] 0) (𝓝 target) ∧
      Tendsto (fun t => (pop (last P hq (depth t)) (t*a) - last P hq (depth t)) / t^2 *
        (-Real.log q)) (𝓝[≠] 0) (𝓝 target) := by
  have c : 0 < Response.contrast q := by
    change 0 < 1 - 2 * (q / (1 + q))
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have l := neg_pos.mpr (Real.log_neg hq lt)
  let a := Real.sqrt (target / (Response.contrast q * (-Real.log q)))
  have e : Response.contrast q * a^2 * (-Real.log q) = target := by
    rw [mul_right_comm,show a^2 = _ from Real.sq_sqrt (div_pos pos (mul_pos c l)).le]
    exact mul_div_cancel₀ _ (mul_pos c l).ne'
  refine ⟨a,Real.sqrt_pos.mpr (div_pos pos (mul_pos c l)),?_,?_⟩
  · have h := quarter_response P hq lt deep large a
    rwa [e] at h
  have h := (ContactField.weak_pop P hq lt deep a).mul_const (-Real.log q)
  rwa [e] at h

theorem finite_comparison {y : ℝ} (hy : 0 < y) (lt : q < 1) (yl : y < 1)
    {k : ℕ} (hk : 0 < k) :
    comparisonLaw hq k = comparisonLaw hy k ↔ q = y := by
  have yes {x : ℝ} (hx : 0 < x) : (comparisonLaw hx k).prob true = collision x ^ k := by
    rw [← ties hx k]
    simp [comparisonLaw,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,wordMatch]
  constructor
  · intro h
    have e := congrArg (fun p : ProbDist Bool => p.prob true) h
    simp only [yes] at e
    rcases lt_trichotomy q y with a|a|a
    · exact False.elim ((pow_lt_pow_left₀ (declining hq.le a yl.le)
        (collision_bounds hy).1 hk.ne').ne e.symm)
    · exact a
    exact False.elim ((pow_lt_pow_left₀ (declining hy.le a lt.le)
      (collision_bounds hq).1 hk.ne').ne e)
  rintro rfl
  rfl


open Supply.Counter.Update (coin words)

def zipWords (k : ℕ) : Aux k ≃ (Fin k → Bool × Bool) where
  toFun z i := (z.1 i,z.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def localMatch (z : Bool × Bool) := decide (z.1 = z.2)

def comparisons {k : ℕ} (z : Aux k) := fun i => localMatch (zipWords k z i)

def localCoin := pushDist localMatch ((coin hq).prod (coin hq))

theorem local_rate : (localCoin hq).prob true = collision q := by
  simp [localCoin,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,localMatch,
    ProbDist.prod,coin,collision,pow_two]

theorem zip_law (k : ℕ) :
    pushDist (zipWords k) (reservoir hq k) =
      independentCopies k ((coin hq).prod (coin hq)) := by
  ext w
  rw [pushDist_prob,Finset.sum_filter,← (zipWords k).symm.sum_comp]
  simp [independentCopies,ProbDist.pi,reservoir,ProbDist.prod,words,Supply.source,
    coin,Finset.prod_mul_distrib,zipWords]

def outputPairs (k l : ℕ) (x : ℝ) :=
  diagDist (margM (quarterProbe P hq k l x))

theorem output_comparisons (k l : ℕ) (x : ℝ) :
    pushDist comparisons (outputPairs P hq k l x) =
      independentCopies k (localCoin hq) := by
  have e : outputPairs P hq k l x = reservoir hq k := by
    unfold outputPairs quarterProbe
    rw [(quarter_account _ _ _).1]
    ext z
    simp [diagDist,classicalState]
  rw [e]
  have h := congrArg (pushDist (fun w : Fin k → Bool × Bool => fun i => localMatch (w i)))
    (zip_law hq k)
  rw [pushDist_pushDist,independentCopies,map_product] at h
  exact h

def recoverOdds (r : ℝ) :=
  (1 - Real.sqrt (2*r-1)) / (1 + Real.sqrt (2*r-1))

theorem recover_collision (pos : 0 < q) (lt : q < 1) :
    recoverOdds (collision q) = q := by
  have a : 2 * collision q - 1 = ((1-q)/(1+q))^2 := by
    rw [collision_eq]
    field_simp
    ring
  rw [recoverOdds,a,Real.sqrt_sq (div_nonneg (sub_nonneg.mpr lt.le) (by positivity))]
  have e : 0 < (1-q)/(1+q) := div_pos (sub_pos.mpr lt) (by positivity)
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

def readRate (scale r : ℝ) := angularRate scale (recoverOdds r)

theorem read_rate (i : Fin n) : readRate D.κ (collision (D.base i)) = D.ω i := by
  rw [readRate,recover_collision (D.valid i).1 (D.valid i).2,angularRate,
    ArrayData.base,rindlerBase,Real.log_exp]
  have := D.kp
  field_simp

def modeRisk (i : Fin n) (k l : ℕ) (x tol : ℝ) :=
  eventMass (outputPairs (initial i) (D.valid i).1 k l x)
    (fun z => tol ≤ |readRate D.κ (empiricalTie (comparisons z)) - D.ω i|)

theorem output_risk (i : Fin n) {tol : ℝ} (pos : 0 < tol) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 0 < k → ∀ l x,
      modeRisk D initial i k l x tol ≤ 1 / (4 * k * δ^2) := by
  have odds : Continuous recoverOdds := by
    have h : Continuous (fun r : ℝ => Real.sqrt (2*r-1)) := by fun_prop
    exact (continuous_const.sub h).div (continuous_const.add h)
      (fun r => (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg (2*r-1))).ne')
  have nz : recoverOdds (collision (D.base i)) ≠ 0 := by
    rw [recover_collision (D.valid i).1 (D.valid i).2]
    exact (D.valid i).1.ne'
  have cont : ContinuousAt (readRate D.κ) (collision (D.base i)) :=
    continuousAt_const.mul (((odds.continuousAt.log nz).neg).div_const _)
  obtain ⟨δ,hδ,small⟩ := Metric.continuousAt_iff.mp cont tol pos
  refine ⟨δ,hδ,?_⟩
  intro k hk l x
  let E := fun w : Fin k → Bool => tol ≤ |readRate D.κ (empiricalTie w) - D.ω i|
  change eventMass _ (fun z => E (comparisons z)) ≤ _
  rw [mapped_event _ comparisons E,output_comparisons]
  apply tie_tail _ hk hδ
  intro w bad
  rw [local_rate,abs_sub_comm]
  apply le_of_not_gt
  intro h
  have e := small (show dist (empiricalTie w) (collision (D.base i)) < δ by
    rwa [Real.dist_eq])
  rw [Real.dist_eq,read_rate] at e
  exact e.not_ge bad


theorem mode_consistent (i : Fin n) (large : Tendsto size (𝓝[≠] 0) atTop)
    (depth : ℝ → ℕ) (drive : ℝ → ℝ) {tol : ℝ} (pos : 0 < tol) :
    Tendsto (fun t => modeRisk D initial i (size t) (depth t) (drive t) tol)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨δ,p,bound⟩ := output_risk D initial i pos
  have grow : Tendsto (fun t => 4 * (size t : ℝ) * δ^2) (𝓝[≠] 0) atTop :=
    ((tendsto_natCast_atTop_atTop.comp large).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)).atTop_mul_const (by positivity)
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop grow (a := (1 : ℝ)))
  · filter_upwards with t
    unfold modeRisk eventMass
    apply Finset.sum_nonneg
    intro w _
    split
    · exact ProbDist.nonneg _ _
    exact le_rfl
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with t ht
  exact bound _ ht _ _

def readsMode (i : Fin n) (size depth : ℝ → ℕ) (drive : ℝ → ℝ) (ω : ℝ) :=
  ∀ tol : ℝ, 0 < tol → Tendsto (fun t =>
    eventMass (outputPairs (initial i) (D.valid i).1 (size t) (depth t) (drive t))
      (fun z => tol ≤ |readRate D.κ (empiricalTie (comparisons z)) - ω|))
    (𝓝[≠] 0) (𝓝 0)

theorem mode_identified (i : Fin n) (large : Tendsto size (𝓝[≠] 0) atTop)
    (depth : ℝ → ℕ) (drive : ℝ → ℝ) (ω : ℝ) :
    readsMode D initial i size depth drive ω ↔ ω = D.ω i := by
  have ok : readsMode D initial i size depth drive (D.ω i) :=
    fun _ pos => mode_consistent D initial i large depth drive pos
  refine ⟨fun h => ?_,fun e => e.symm ▸ ok⟩
  by_contra ne
  let ε := |ω - D.ω i| / 2
  have p : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  have small := ((h ε p).add (ok ε p)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))
  obtain ⟨t,ht⟩ := small.exists
  obtain ⟨w,a,b⟩ := event_overlap _ _ _ ht
  have l := lt_of_not_ge a
  have r := lt_of_not_ge b
  rw [abs_sub_comm] at l
  have tri := abs_sub_le ω (readRate D.κ (empiricalTie (comparisons w))) (D.ω i)
  unfold ε at l r
  linarith


def readFlux (rates : Fin n → ℝ) (depth size : ℝ → ℕ) (k : Fin d → ℝ) (t : ℝ) :=
  ∑ i, D.ħ * rates i *
    (((diagDist (margL (quarterProbe (initial i) (D.valid i).1 (size t)
      (depth t) (t * (D.row i ⬝ᵥ k))))).prob 1 -
      last (initial i) (D.valid i).1 (depth t)) / t^2)

theorem read_rate_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (rates : M → Fin n → ℝ) (probe : M → Fin d → ℝ)
    (read : ∀ x i, readsMode (modes x) (seed x) i size depth
      (fun t => t * ((modes x).row i ⬝ᵥ probe x)) (rates x i))
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size u t -
        readFlux (modes x) (seed x) (rates x) depth size u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x, ∀ k ∈ fan hd, Tendsto (readFlux (modes x) (seed x) (rates x) depth size k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have eq : rates = fun x => (modes x).ω := by
    funext x i
    exact (mode_identified (modes x) (seed x) i large depth _ _).mp (read x i)
  subst rates
  exact quarter_field hd F modes seed deep large bath temp test flux


section RandomLimit
variable {Ω : ℝ → Type} [∀ t, Fintype (Ω t)] {p : ∀ t, ProbDist (Ω t)}
  {f g : ∀ t, Ω t → ℝ} {a b : ℝ}

def inProb (p : ∀ t, ProbDist (Ω t)) (f : ∀ t, Ω t → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun t =>
    eventMass (p t) (fun w => ε ≤ |f t w - a|)) (𝓝[≠] 0) (𝓝 0)

theorem certain_limit (p : ∀ t, ProbDist (Ω t)) {h : ℝ → ℝ}
    (l : Tendsto h (𝓝[≠] 0) (𝓝 a)) : inProb p (fun t _ => h t) a := by
  intro ε pos
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [Metric.tendsto_nhds.mp l ε pos] with t ht
  rw [Real.dist_eq] at ht
  simp [eventMass,ht.not_ge]

theorem prob_pair (hf : inProb p f a) (hg : inProb p g b)
    (F : ℝ → ℝ → ℝ) (cont : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (a,b)) :
    inProb p (fun t w => F (f t w) (g t w)) (F a b) := by
  intro ε pos
  obtain ⟨δ,pδ,small⟩ := Metric.continuousAt_iff.mp cont ε pos
  have cap := (hf δ pδ).add (hg δ pδ)
  rw [zero_add] at cap
  apply squeeze_zero' _ _ cap
  · filter_upwards with t
    unfold eventMass
    apply Finset.sum_nonneg
    intro w _
    split
    · exact (p t).nonneg w
    exact le_rfl
  filter_upwards with t
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have h := (p t).nonneg w
  by_cases u : δ ≤ |f t w - a|
  · rw [ite_eq_left u]
    split_ifs <;> linarith
  by_cases v : δ ≤ |g t w - b|
  · rw [ite_eq_left v]
    split_ifs <;> linarith
  have z := small (show dist (f t w,g t w) (a,b) < δ by
    simpa [Prod.dist_eq,Real.dist_eq] using And.intro (lt_of_not_ge u) (lt_of_not_ge v))
  rw [Real.dist_eq] at z
  simp [u,v,z.not_ge]

theorem prob_unique (hf : inProb p f a) (hg : inProb p f b) : a = b := by
  by_contra ne
  let ε := |a-b| / 2
  have pos : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨t,ht⟩ := (((hf ε pos).add (hg ε pos)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))).exists
  obtain ⟨w,u,v⟩ := event_overlap _ _ _ ht
  have l := lt_of_not_ge u
  have r := lt_of_not_ge v
  rw [abs_sub_comm] at l
  unfold ε at l r
  linarith [abs_sub_le a (f t w) b]

theorem prob_sum (s : Finset (Fin n)) (Y : Fin n → ∀ t, Ω t → ℝ) (z : Fin n → ℝ)
    (h : ∀ i, inProb p (Y i) (z i)) :
    inProb p (fun t w => ∑ i ∈ s, Y i t w) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact certain_limit p tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact prob_pair (h i) ih (· + ·) (by fun_prop)

theorem prob_transfer {h : ℝ → ℝ} (hf : inProb p f a)
    (l : Tendsto h (𝓝[≠] 0) (𝓝 a)) :
    inProb p f b ↔ Tendsto h (𝓝[≠] 0) (𝓝 b) := by
  constructor
  · intro hb
    rwa [← prob_unique hf hb]
  intro hb
  rwa [← tendsto_nhds_unique l hb]

end RandomLimit

def outputBank (depth size : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :=
  ProbDist.pi (fun i => outputPairs (initial i) (D.valid i).1 (size t)
    (depth t) (t * (D.row i ⬝ᵥ u)))

def sampleRates {m : ℕ} (w : Fin n → Aux m) (i : Fin n) :=
  readRate D.κ (empiricalTie (comparisons (w i)))

theorem bank_consistent (large : Tendsto size (𝓝[≠] 0) atTop)
    (depth : ℝ → ℕ) (u : Fin d → ℝ) (i : Fin n) :
    inProb (outputBank D initial depth size u) (fun _ w => sampleRates D w i) (D.ω i) := by
  intro ε pos
  have h := mode_consistent D initial i large depth (fun t => t * (D.row i ⬝ᵥ u)) pos
  apply h.congr'
  filter_upwards with t
  exact (mode_event (fun j => outputPairs (initial j) (D.valid j).1 (size t)
    (depth t) (t * (D.row j ⬝ᵥ u))) i (fun z => ε ≤ |readRate D.κ (empiricalTie (comparisons z)) - D.ω i|)).symm


def noisyFlux (depth size : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) (w : Fin n → Aux (size t)) :=
  readFlux D initial (sampleRates D w) depth size u t

theorem noisy_energy (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (u : Fin d → ℝ) :
    inProb (outputBank D initial depth size u) (noisyFlux D initial depth size u)
      (u ⬝ᵥ (D.form D.energyWeight *ᵥ u)) := by
  rw [ArrayData.quadratic]
  unfold noisyFlux readFlux
  apply prob_sum
  intro i
  have diag (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (l k : ℕ) (x : ℝ) :
      diagDist (margL (quarterProbe P hq k l x)) = observed P hq l x := by
    ext b
    simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
    apply congrArg Complex.re
    let U := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
    change trMem (quarterJoint (reservoir hq k) U.mat) b b = U.mat b b
    rw [quarter_total]
    simp [pinch_apply,Complex.real_smul]
    ring
  simp only [diag,ContactField.born,ArrayData.energyWeight,mul_assoc (D.ħ * D.ω i)]
  have l := ContactField.weak_pop (initial i) (D.valid i).1 (D.valid i).2 deep (D.row i ⬝ᵥ u)
  exact prob_pair (bank_consistent D initial large depth u i)
    (certain_limit _ l) (fun a b => D.ħ * a * b) (by fun_prop)

theorem noisy_flux_iff (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (u : Fin d → ℝ) (z : ℝ) :
    inProb (outputBank D initial depth size u) (noisyFlux D initial depth size u) z ↔
      Tendsto (quarterFlux D initial depth size u) (𝓝[≠] 0) (𝓝 z) := by
  rw [quarter_flux]
  exact prob_transfer (noisy_energy D initial deep large u) (ContactField.energy_limit D initial deep u)

theorem noisy_test_iff (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (u : Fin d → ℝ) (B : ThermalBath) :
    inProb (outputBank D initial depth size u)
      (fun t w => B.kT * quarterSignal D initial depth size u t -
        noisyFlux D initial depth size u t w) 0 ↔
      Tendsto (fun t => B.kT * quarterSignal D initial depth size u t -
        quarterFlux D initial depth size u t) (𝓝[≠] 0) (𝓝 0) := by
  have l := (quarter_correlations D initial deep large u).const_mul B.kT
  rw [quarter_flux]
  exact prob_transfer (prob_pair (certain_limit _ l)
    (noisy_energy D initial deep large u) (· - ·) (by fun_prop))
    (l.sub (ContactField.energy_limit D initial deep u))

theorem noisy_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      inProb (outputBank (modes x) (seed x) depth size u)
        (fun t w => (bath x).kT * quarterSignal (modes x) (seed x) depth size u t -
        noisyFlux (modes x) (seed x) depth size u t w) 0)
    (flux : ∀ x, ∀ k ∈ fan hd, inProb (outputBank (modes x) (seed x) depth size k)
      (noisyFlux (modes x) (seed x) depth size k) ((F.horizon x).deltaQ k)) :
    (∀ x, ∀ k ∈ fan hd, Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size k t)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  apply quarter_field hd F modes seed deep large bath temp
  · intro x
    obtain ⟨u,i,hit,h⟩ := test x
    exact ⟨u,i,hit,(noisy_test_iff _ _ deep large u _).mp h⟩
  intro x k hk
  exact (noisy_flux_iff _ _ deep large k _).mp (flux x k hk)


variable {shots : ℝ → ℕ}

def enoughCounts (shots : ℝ → ℕ) :=
  Tendsto (fun t : ℝ => (shots t : ℝ) * t^4) (𝓝[≠] 0) atTop

theorem count_error (p : ℝ → ProbDist Bool) (many : enoughCounts shots) :
    inProb (fun t => independentCopies (shots t) (p t))
      (fun t w => (empiricalTie w - (p t).prob true) / t^2) 0 := by
  intro ε pos
  unfold enoughCounts at many
  have grow := many.const_mul_atTop (show 0 < 4 * ε^2 by positivity)
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop grow (a := (1 : ℝ)))
  · filter_upwards with t
    unfold eventMass
    apply Finset.sum_nonneg
    intro w _
    split
    · exact ProbDist.nonneg _ _
    exact le_rfl
  filter_upwards [self_mem_nhdsWithin,many.eventually (eventually_gt_atTop 0)] with t ne h
  change t ≠ 0 at ne
  have hk : 0 < shots t := Nat.pos_of_ne_zero fun e => by simp [e] at h
  change _ ≤ 1 / (4 * ε^2 * ((shots t : ℝ) * t^4))
  rw [show 4 * ε^2 * ((shots t : ℝ) * t^4) = 4 * shots t * (ε*t^2)^2 by ring]
  apply tie_tail _ hk (show 0 < ε*t^2 by positivity)
  intro w bad
  rw [sub_zero,abs_div,abs_of_nonneg (sq_nonneg t),le_div_iff₀ (by positivity),abs_sub_comm] at bad
  exact bad

theorem prob_pull {X Y : ℝ → Type} [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    {p : ∀ t, ProbDist (X t)} {q : ∀ t, ProbDist (Y t)} (g : ∀ t, Y t → X t)
    (law : ∀ t E, eventMass (q t) (fun w => E (g t w)) = eventMass (p t) E)
    {f : ∀ t, X t → ℝ} {a : ℝ} (h : inProb p f a) :
    inProb q (fun t w => f t (g t w)) a := by
  intro ε pos
  apply (h ε pos).congr'
  filter_upwards with t
  exact (law t (fun w => ε ≤ |f t w - a|)).symm

def shotLaw (k l : ℕ) (x : ℝ) :=
  pushDist (fun b => decide (b = (1 : Qubit))) (diagDist (margL (quarterProbe P hq k l x)))

theorem shot_population (k l : ℕ) (x : ℝ) :
    (shotLaw P hq k l x).prob true = pop (last P hq l) x := by
  have diag (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (l k : ℕ) (x : ℝ) :
      diagDist (margL (quarterProbe P hq k l x)) = observed P hq l x := by
    ext b
    simp only [observed,QuantumHistory.state_succ,diagDist,pinchDensity_mat,pinch_apply,ite_true]
    apply congrArg Complex.re
    let U := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
    change trMem (quarterJoint (reservoir hq k) U.mat) b b = U.mat b b
    rw [quarter_total]
    simp [pinch_apply,Complex.real_smul]
    ring
  rw [shotLaw,diag,← ContactField.born]
  simp [pushDist_prob,Finset.sum_filter]

def shotPair (size depth shots : ℝ → ℕ) (a t : ℝ) :=
  (independentCopies (shots t) (shotLaw P hq (size t) (depth t) (t*a))).prod
    (independentCopies (shots t) (shotLaw P hq (size t) (depth t) 0))

def countedChange {m : ℕ} (t : ℝ) (w : Bits m × Bits m) :=
  (empiricalTie w.1 - empiricalTie w.2) / t^2

theorem counted_response (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) (a : ℝ) :
    inProb (shotPair P hq size depth shots a) (fun t w => countedChange t w)
      (Response.contrast q * a^2) := by
  let p := fun t => shotLaw P hq (size t) (depth t) (t*a)
  let r := fun t => shotLaw P hq (size t) (depth t) 0
  let law := shotPair P hq size depth shots a
  have l := prob_pull (q := law) (fun _ w => w.1)
    (fun t E => left_event _ _ E) (count_error p many)
  have b := prob_pull (q := law) (fun _ w => w.2)
    (fun t E => right_event _ _ E) (count_error r many)
  have c := prob_pair l b (· - ·) (by fun_prop)
  have lim : Tendsto (fun t => ((p t).prob true - (r t).prob true) / t^2)
      (𝓝[≠] 0) (𝓝 (Response.contrast q * a^2)) := by
    simp only [p,r,shot_population,show ∀ z, pop z 0 = z by simp [pop]]
    exact ContactField.weak_pop P hq lt deep a
  have total := prob_pair c (certain_limit law lim) (· + ·) (by fun_prop)
  rw [sub_zero,zero_add] at total
  convert total using 1
  funext t w
  unfold countedChange
  ring


def slopeRead (p : ℝ) := -Real.log (p / (1 - p))

theorem reference_count (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) (a : ℝ) :
    inProb (shotPair P hq size depth shots a) (fun _ w => empiricalTie w.2)
      (Response.excited q) := by
  let r := fun t => shotLaw P hq (size t) (depth t) 0
  let law := shotPair P hq size depth shots a
  have b := prob_pull (q := law) (fun _ w => w.2)
    (fun t E => right_event _ _ E) (count_error r many)
  have lim : Tendsto (fun t => (r t).prob true) (𝓝[≠] 0) (𝓝 (Response.excited q)) := by
    simp only [r,shot_population,show ∀ z, pop z 0 = z by simp [pop]]
    exact (ContactField.prepared P hq lt).comp deep
  have sq : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.pow 2
  have c := prob_pair b (certain_limit law sq) (· * ·) (by fun_prop)
  have total := prob_pair c (certain_limit law lim) (· + ·) (by fun_prop)
  rw [zero_mul,zero_add] at total
  intro ε pos
  apply (total ε pos).congr'
  filter_upwards [self_mem_nhdsWithin] with t ne
  change t ≠ 0 at ne
  simp only [law,div_mul_cancel₀ _ (pow_ne_zero 2 ne),sub_add_cancel]

theorem counted_information (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) (a : ℝ) :
    inProb (shotPair P hq size depth shots a)
      (fun t w => slopeRead (empiricalTie w.2) * countedChange t w)
      (Response.contrast q * (-Real.log q) * a^2) := by
  have h : 0 < 1 - Response.excited q := by
    change 0 < 1 - q / (1+q)
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have e : Response.excited q / (1 - Response.excited q) = q := by
    rw [div_eq_iff h.ne']
    unfold Response.excited
    field_simp
    ring
  have cont : ContinuousAt slopeRead (Response.excited q) := by
    unfold slopeRead
    exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h.ne').log
      (show Response.excited q / (1 - Response.excited q) ≠ 0 from e.trans_ne hq.ne')).neg
  have cc (v : ℝ) : ContinuousAt (fun z : ℝ × ℝ => slopeRead z.1 * z.2)
      (Response.excited q,v) := by
    have fst : ContinuousAt (fun z : ℝ × ℝ => slopeRead z.1) (Response.excited q,v) :=
      cont.tendsto.comp continuousAt_fst.tendsto
    exact fst.mul continuousAt_snd
  have d := prob_pair (reference_count P hq lt deep many size a)
    (counted_response P hq lt deep many size a) (fun p z => slopeRead p * z)
    (cc _)
  rw [show slopeRead (Response.excited q) = -Real.log q by rw [slopeRead,e],
    ← mul_assoc,mul_comm (-Real.log q)] at d
  exact d

def countBank (depth size shots : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :=
  (outputBank D initial depth size u t).prod (ProbDist.pi (fun i =>
    shotPair (initial i) (D.valid i).1 size depth shots (D.row i ⬝ᵥ u) t))

abbrev Counts (n k m : ℕ) := (Fin n → Aux k) × (Fin n → Bits m × Bits m)

def countEnergy {k m : ℕ} (t : ℝ) (w : Counts n k m) :=
  ∑ i, D.ħ * sampleRates D w.1 i * countedChange t (w.2 i)

def countInfo {k m : ℕ} (t : ℝ) (w : Counts n k m) :=
  ∑ i, slopeRead (empiricalTie (w.2 i).2) * countedChange t (w.2 i)

theorem count_marginal (depth size shots : ℝ → ℕ) (u : Fin d → ℝ) (i : Fin n)
    (t : ℝ) (E : Bits (shots t) × Bits (shots t) → Prop) :
    eventMass (countBank D initial depth size shots u t) (fun w => E (w.2 i)) =
      eventMass (shotPair (initial i) (D.valid i).1 size depth shots (D.row i ⬝ᵥ u) t) E := by
  let p := fun j => shotPair (initial j) (D.valid j).1 size depth shots (D.row j ⬝ᵥ u) t
  exact (right_event (outputBank D initial depth size u t) (ProbDist.pi p)
    (fun z => E (z i))).trans (mode_event p i E)

theorem count_energy_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (many : enoughCounts shots) (u : Fin d → ℝ) :
    inProb (countBank D initial depth size shots u) (fun t w => countEnergy D t w)
      (u ⬝ᵥ (D.form D.energyWeight *ᵥ u)) := by
  rw [ArrayData.quadratic]
  unfold countEnergy
  apply prob_sum
  intro i
  let law := countBank D initial depth size shots u
  have freq := prob_pull (q := law) (fun _ w => w.1) (fun _ E => left_event _ _ E)
    (bank_consistent D initial large depth u i)
  have delta := prob_pull (q := law) (fun _ w => w.2 i)
    (count_marginal D initial depth size shots u i)
    (counted_response (initial i) (D.valid i).1 (D.valid i).2 deep many size (D.row i ⬝ᵥ u))
  rw [ArrayData.energyWeight,mul_assoc (D.ħ * D.ω i)]
  exact prob_pair freq delta (fun x y => D.ħ * x * y) (by fun_prop)

theorem count_info_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) (u : Fin d → ℝ) :
    inProb (countBank D initial depth size shots u) (fun t w => countInfo t w)
      (u ⬝ᵥ (D.form D.entropyWeight *ᵥ u)) := by
  rw [ArrayData.quadratic]
  unfold countInfo
  apply prob_sum
  intro i
  have result := prob_pull (q := countBank D initial depth size shots u) (fun _ w => w.2 i)
    (count_marginal D initial depth size shots u i)
    (counted_information (initial i) (D.valid i).1 (D.valid i).2 deep many size (D.row i ⬝ᵥ u))
  rw [ArrayData.entropyWeight]
  exact result


theorem count_transfer (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (u : Fin d → ℝ) (B : ThermalBath) (z : ℝ) :
    inProb (countBank D initial depth size shots u)
      (fun t w => B.kT * countInfo t w) z ↔
      Tendsto (fun t => B.kT * quarterSignal D initial depth size u t)
        (𝓝[≠] 0) (𝓝 z) := by
  have h := count_info_limit D initial deep many size u
  exact prob_transfer (prob_pair h h (fun x _ => B.kT * x) (by fun_prop))
    ((quarter_correlations D initial deep large u).const_mul B.kT)

theorem counted_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      inProb (countBank (modes x) (seed x) depth size shots u)
        (fun t w => (bath x).kT * countInfo t w - countEnergy (modes x) t w) 0)
    (flux : ∀ x, ∀ k ∈ fan hd, inProb (countBank (modes x) (seed x) depth size shots k)
      (fun t w => countEnergy (modes x) t w) ((F.horizon x).deltaQ k)) :
    (∀ x, ∀ k ∈ fan hd, inProb (countBank (modes x) (seed x) depth size shots k)
      (fun t w => (bath x).kT * countInfo t w) ((bath x).kT * (F.η * (F.horizon x).deltaA k))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have check : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => (bath x).kT * quarterSignal (modes x) (seed x) depth size u t -
        quarterFlux (modes x) (seed x) depth size u t) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    obtain ⟨u,i,hit,h⟩ := test x
    refine ⟨u,i,hit,?_⟩
    rw [quarter_flux]
    have a := count_info_limit (modes x) (seed x) deep many size u
    have b := count_energy_limit (modes x) (seed x) deep large many u
    have c := prob_pair a b (fun y z => (bath x).kT * y - z) (by fun_prop)
    have l := ((quarter_correlations (modes x) (seed x) deep large u).const_mul
      (bath x).kT).sub (ContactField.energy_limit (modes x) (seed x) deep u)
    exact (prob_transfer c l).mp h
  have cross : ∀ x, ∀ k ∈ fan hd, Tendsto (quarterFlux (modes x) (seed x) depth size k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k)) := by
    intro x k hk
    rw [quarter_flux]
    exact (prob_transfer (count_energy_limit (modes x) (seed x) deep large many k)
      (ContactField.energy_limit (modes x) (seed x) deep k)).mp (flux x k hk)
  rw [← quarter_field hd F modes seed deep large bath temp check cross]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  exact count_transfer _ _ deep large many k _ _


/-- The measured source test and the curvature test share the same count law. -/
def sourceTest (hd : 3 ≤ d) (depth size shots : ℝ → ℕ) (c : ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) :=
  ∀ u ∈ fan hd, inProb (countBank D initial depth size shots u)
    (fun t w => countEnergy D t w) ((D.κ*c) * (u ⬝ᵥ (T *ᵥ u)))

def curvatureTest (hd : 3 ≤ d) (depth size shots : ℝ → ℕ) (η c : ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) :=
  ∀ u ∈ fan hd, inProb (countBank D initial depth size shots u)
    (fun t w => countInfo t w) ((η*c) * (u ⬝ᵥ (R *ᵥ u)))

theorem count_balance (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (many : enoughCounts shots) (u : Fin d → ℝ) :
    inProb (countBank D initial depth size shots u)
      (fun t w => D.temperature * countInfo t w - countEnergy D t w) 0 := by
  have h := prob_pair (count_info_limit D initial deep many size u)
    (count_energy_limit D initial deep large many u) (fun y z => D.temperature * y - z)
    (by fun_prop)
  rw [ArrayData.first_law,sub_self] at h
  exact h

theorem source_curvature (hd : 3 ≤ d) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (large : Tendsto size (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    {η c ħ : ℝ} (he : 0 < η) (hc : 0 < c) (hp : 0 < ħ) (same : D.ħ = ħ)
    {R T : Matrix (Fin d) (Fin d) ℝ} (sr : R.IsSymm) (st : T.IsSymm)
    (fitLaw : sourceTest D initial hd depth size shots c T) :
    curvatureTest D initial hd depth size shots η c R ↔
      ∃ f : ℝ, couplingConstant ħ η • T = R + f • minkowskiMatrix d := by
  have kt := D.kp
  have temp : 0 < D.temperature := by rw [ArrayData.temperature,same]; positivity
  have factor : D.temperature * (η*c) * couplingConstant ħ η = D.κ*c := by
    rw [ArrayData.temperature,same,couplingConstant]
    field_simp
  have one (u : Fin d → ℝ) (hu : u ∈ fan hd) :
      inProb (countBank D initial depth size shots u)
        (fun t w => countInfo t w) ((η*c) * (u ⬝ᵥ (R *ᵥ u))) ↔
      u ⬝ᵥ ((couplingConstant ħ η • T - R) *ᵥ u) = 0 := by
    have e := prob_unique (count_energy_limit D initial deep large many u) (fitLaw u hu)
    rw [ArrayData.first_law,← factor] at e
    have lim := count_info_limit D initial deep many size u
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      sub_eq_zero]
    have b := mul_left_cancel₀ temp.ne' (show D.temperature *
        (u ⬝ᵥ (D.form D.entropyWeight *ᵥ u)) = D.temperature *
        (η*c * (couplingConstant ħ η * (u ⬝ᵥ (T *ᵥ u)))) by
      simpa only [mul_assoc] using e)
    rw [b] at lim
    constructor
    · intro h
      exact mul_left_cancel₀ (mul_pos he hc).ne' (prob_unique lim h)
    intro h
    rwa [h] at lim
  constructor
  · intro test
    obtain ⟨f,e⟩ := symm_eq_smul_minkowski_of_fan_vanish hd _
      ((st.smul (couplingConstant ħ η)).sub sr)
      (fun u hu => (one u ((mem_fan hd u).mpr hu)).mp (test u ((mem_fan hd u).mpr hu)))
    exact ⟨f,by rw [← e]; abel⟩
  rintro ⟨f,e⟩ u hu
  apply (one u hu).mpr
  rw [e,add_sub_cancel_left,Matrix.smul_mulVec,dotProduct_smul,
    show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from (inFan_isNull hd ((mem_fan hd u).mp hu)).1,
    smul_zero]

variable {M : Type*}

theorem count_einstein (hd : 3 ≤ d) (S : SpacetimeDiffGeom M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) {η c ħ : ℝ} (he : 0 < η) (hc : 0 < c)
    (hp : 0 < ħ) (same : ∀ x, (modes x).ħ = ħ)
    (sr : ∀ x, (S.R x).IsSymm) (st : ∀ x, (S.T x).IsSymm)
    (source : ∀ x, sourceTest (modes x) (seed x) hd depth size shots c (S.T x)) :
    (∀ x, curvatureTest (modes x) (seed x) hd depth size shots η c (S.R x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        S.R x - ((1 / 2 : ℝ) * minkowskiTrace (S.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant ħ η • S.T x := by
  have localLaw := fun x => source_curvature (modes x) (seed x) hd deep large many
    he hc hp (same x) (sr x) (st x) (source x)
  constructor
  · intro h
    choose f hf using fun x => (localLaw x).mp (h x)
    exact einstein_of_proportional_and_bianchi S _ f hf
  rintro ⟨Λ,e⟩ x
  apply (localLaw x).mpr
  refine ⟨Λ - (1/2 : ℝ) * minkowskiTrace (S.R x),?_⟩
  rw [← e x,sub_smul]
  abel


def canonicalSource (S : SpacetimeDiffGeom M d) (ħ η : ℝ) :=
  (couplingConstant ħ η)⁻¹ • (S.R -
    (1/2 : ℝ) • scalarMetricField d (fun x => minkowskiTrace (S.R x)))

theorem canonical_conserved (S : SpacetimeDiffGeom M d) (ħ η : ℝ) :
    S.div (canonicalSource S ħ η) = 0 := by
  rw [canonicalSource,map_smul,map_sub,map_smul,S.div_scalar_metric,
    S.contracted_bianchi,sub_self,smul_zero]

theorem canonical_read (hd : 3 ≤ d) (S : SpacetimeDiffGeom M d) (x : M)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) {η c ħ : ℝ} (he : 0 < η) (hp : 0 < ħ) (same : D.ħ = ħ) :
    sourceTest D initial hd depth size shots c (canonicalSource S ħ η x) ↔
      curvatureTest D initial hd depth size shots η c (S.R x) := by
  have temp : 0 < D.temperature := by
    have := D.kp
    rw [ArrayData.temperature,same]
    positivity
  have factor : D.κ*c * (couplingConstant ħ η)⁻¹ = D.temperature * (η*c) := by
    rw [ArrayData.temperature,same,couplingConstant]
    field_simp
  unfold sourceTest curvatureTest
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  have hn := inFan_isNull hd ((mem_fan hd u).mp hu)
  simp only [canonicalSource,Pi.smul_apply,Pi.sub_apply,scalarMetricField,
    Matrix.smul_mulVec,Matrix.sub_mulVec,dotProduct_smul,dotProduct_sub,
    show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from hn.1,mul_zero,sub_zero,smul_eq_mul]
  rw [← mul_assoc,factor,mul_assoc]
  have e := count_energy_limit D initial deep large many u
  rw [ArrayData.first_law] at e
  have i := count_info_limit D initial deep many size u
  constructor
  · intro h
    have z := mul_left_cancel₀ temp.ne' (prob_unique e h)
    rwa [z] at i
  intro h
  rwa [prob_unique i h] at e

theorem conserved_shift (hd : 3 ≤ d) (S : SpacetimeDiffGeom M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (depth size shots : ℝ → ℕ) {c : ℝ} (hc : 0 < c)
    {A B : M → Matrix (Fin d) (Fin d) ℝ}
    (sa : ∀ x, (A x).IsSymm) (sb : ∀ x, (B x).IsSymm)
    (da : S.div A = 0) (db : S.div B = 0)
    (a : ∀ x, sourceTest (modes x) (seed x) hd depth size shots c (A x)) :
    (∀ x, sourceTest (modes x) (seed x) hd depth size shots c (B x)) ↔
      ∃ z : ℝ, ∀ x, B x = A x + z • minkowskiMatrix d := by
  constructor
  · intro b
    have diff (x : M) : ∃ f : ℝ, B x - A x = f • minkowskiMatrix d := by
      apply symm_eq_smul_minkowski_of_fan_vanish hd _ ((sb x).sub (sa x))
      intro u hu
      have mem := (mem_fan hd u).mpr hu
      rw [Matrix.sub_mulVec,dotProduct_sub,sub_eq_zero]
      exact mul_left_cancel₀ (mul_pos (modes x).kp hc).ne'
        (prob_unique (b x u mem) (a x u mem))
    choose f hf using diff
    have h : B - A = scalarMetricField d f := funext hf
    have flat : S.extDeriv f = 0 := by
      rw [← S.div_scalar_metric,h.symm,map_sub,db,da,sub_self]
    obtain ⟨z,hz⟩ := S.connected_const f flat
    exact ⟨z,fun x => by rw [← hz x,← hf x]; abel⟩
  rintro ⟨z,e⟩ x u hu
  have hn := inFan_isNull hd ((mem_fan hd u).mp hu)
  rw [e x,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    show u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = 0 from hn.1,smul_zero,add_zero]
  exact a x u hu


theorem source_family (hd : 3 ≤ d) (S : SpacetimeDiffGeom M d)
    (modes : M → ArrayData d n) (seed : M → Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (large : Tendsto size (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) {η c ħ : ℝ} (he : 0 < η) (hc : 0 < c)
    (hp : 0 < ħ) (same : ∀ x, (modes x).ħ = ħ) (sr : ∀ x, (S.R x).IsSymm)
    (fit : ∀ x, curvatureTest (modes x) (seed x) hd depth size shots η c (S.R x))
    (constants : ∀ z : ℝ, S.extDeriv (fun _ => z) = 0)
    (B : M → Matrix (Fin d) (Fin d) ℝ) (sb : ∀ x, (B x).IsSymm) :
    (S.div B = 0 ∧ ∀ x, sourceTest (modes x) (seed x) hd depth size shots c (B x)) ↔
      ∃ z : ℝ, ∀ x, B x = canonicalSource S ħ η x + z • minkowskiMatrix d := by
  have sm : (minkowskiMatrix d).IsSymm := by simp [minkowskiMatrix,Matrix.IsSymm]
  have sa (x : M) : (canonicalSource S ħ η x).IsSymm := by
    simp only [canonicalSource,Pi.smul_apply,Pi.sub_apply,scalarMetricField]
    exact ((sr x).sub ((sm.smul _).smul _)).smul _
  have a := fun x => (canonical_read (modes x) (seed x) hd S x deep large many he hp
    (same x)).mpr (fit x)
  have da := canonical_conserved S ħ η
  have eq := fun db => conserved_shift hd S modes seed depth size shots hc sa sb da db a
  constructor
  · rintro ⟨db,b⟩
    exact (eq db).mp b
  intro h
  have db : S.div B = 0 := by
    obtain ⟨z,e⟩ := h
    have field : B = canonicalSource S ħ η + scalarMetricField d (fun _ => z) := funext e
    rw [field,map_add,da,S.div_scalar_metric,zero_add]
    exact constants z
  exact ⟨db,(eq db).mpr h⟩


section CountMetric
open Geometry Geometry.ConformalTime ThermalDigits.ContactGeometry Conformal.Affine

variable (A : ArrayData 4 n) (initial : Fin n → LadderState ℕ) {p η c : ℝ}

def countCone (depth size shots : ℝ → ℕ) (p : ℝ) :=
  ∀ v ∈ fan (by decide : 3 ≤ 4), inProb (countBank A initial depth size shots v)
    (fun t w => countInfo t w) (p * v 0 ^ 2)

def countFocus (depth size shots : ℝ → ℕ) (η c : ℝ) (f : Profile) :=
  ∀ x v : Vec 4, IsNull v →
    inProb (countBank A initial depth size shots (Conformal.probe f x v))
      (fun t w => countInfo t w) (η * Conformal.area c f x v)

theorem cone_counts (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p) (v : Vec 4) (hv : IsNull v) :
    inProb (countBank A initial depth size shots v) (fun t w => countInfo t w) (p * v 0 ^ 2) := by
  have sym : (e00 4).IsSymm := by ext i j; simp [e00,mul_comm]
  have law (k : Vec 4) (_ : IsNull k) : p * k 0 ^ 2 = k ⬝ᵥ ((p • e00 4) *ᵥ k) := by
    simpa using (quad_comb 0 p k).symm
  have h := (fan_response (by decide : 3 ≤ 4) (A.symmetric A.entropyWeight) (sym.smul p)
    A.entropySignal _ A.entropy_limit law).mp (fun k hk =>
      (prob_transfer (count_info_limit A initial deep many size k) (A.entropy_limit k)).mp
        (scan k hk))
  rw [law v hv,← null_agree h hv]
  exact count_info_limit A initial deep many size v

theorem count_focus_iff (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p)
    (active : 0 < p) (he : 0 < η) (hc : 0 < c) (f : Profile) :
    countFocus A initial depth size shots η c f ↔
      Solves f (Real.sqrt (p / (2 * η * c))) := by
  have lim (x v : Vec 4) (hv : IsNull v) :
      inProb (countBank A initial depth size shots (Conformal.probe f x v))
        (fun t w => countInfo t w) (Real.exp (-2*f.1 (x 0)) * (p * v 0 ^ 2)) := by
    have e := count_info_limit A initial deep many size (Conformal.probe f x v)
    have h := prob_unique (count_info_limit A initial deep many size v)
      (cone_counts A initial deep many scan v hv)
    rw [← h]
    unfold Conformal.probe at e ⊢
    rw [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← Real.exp_add,show -f.1 (x 0) + -f.1 (x 0) = -2*f.1 (x 0) by ring] at e
    exact e
  have sq := Real.sq_sqrt (div_pos active (show 0 < 2*η*c by positivity)).le
  constructor
  · intro test s
    let x : Vec 4 := fun _ => s
    have e := prob_unique (lim x ray light) (test x ray light)
    rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized,one_pow,mul_one,mul_one] at e
    change Real.exp (-2*f.1 s) * p = η * (c * (2 * Real.exp (-2*f.1 s) *
      (f.d1.1 s ^ 2 - f.d1.d1.1 s))) at e
    rw [sq,eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (Real.exp_pos (-2*f.1 s)).ne'
    linear_combination -e
  intro ode x v hv
  rw [Conformal.focus _ _ _ _ hv,ode,sq]
  have eq : η * (c * (2 * Real.exp (-2 * f.1 (x 0)) * (p / (2*η*c)) * v 0 ^ 2)) =
      Real.exp (-2*f.1 (x 0)) * (p * v 0 ^ 2) := by field_simp
  rw [eq]
  exact lim x v hv

def forwardFit (depth size shots : ℝ → ℕ) (η c : ℝ) (f : Profile) :=
  f.1 0 = 0 ∧ countFocus A initial depth size shots η c f ∧
    ∃ C, OnRay f C ∧ Endless C

theorem forward_iff (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p)
    (active : 0 < p) (he : 0 < η) (hc : 0 < c) (f : Profile) :
    forwardFit A initial depth size shots η c f ↔
      f = Conformal.linear (Real.sqrt (p / (2 * η * c))) := by
  let a := Real.sqrt (p / (2 * η * c))
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos active (by positivity))
  rw [forwardFit,count_focus_iff A initial deep many scan active he hc]
  constructor
  · rintro ⟨init,ode,endless⟩
    exact (selection f ha ode init).mp endless
  rintro rfl
  have init : (Conformal.linear a).1 0 = 0 := by simp [Conformal.linear]
  have ode : Solves (Conformal.linear a) a := by
    intro t
    rw [Conformal.first,Conformal.second,sub_zero]
  exact ⟨init,ode,(selection _ ha ode init).mpr rfl⟩


def metricRead (η c : ℝ) (x : Vec 4) (p : ℝ) : FrameTensor :=
  Real.exp (2 * (Real.sqrt (p / (2 * η * c)) * x 0)) • minkowskiMatrix 4

theorem metric_counts (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p)
    (active : 0 < p) (he : 0 < η) (hc : 0 < c) (x : Vec 4) (i j : Fin 4) :
    ∃! f : Profile, forwardFit A initial depth size shots η c f ∧
      inProb (countBank A initial depth size shots ray)
        (fun t w => metricRead η c x (countInfo t w) i j)
        (atPoint x (ConformalTime.metric f).g i j) := by
  let f := Conformal.linear (Real.sqrt (p / (2 * η * c)))
  refine ⟨f,⟨(forward_iff A initial deep many scan active he hc f).mpr rfl,?_⟩,
    fun g hg => (forward_iff A initial deep many scan active he hc g).mp hg.1⟩
  have lim := cone_counts A initial deep many scan ray light
  rw [ContactGeometry.normalized,one_pow,mul_one] at lim
  have cont : ContinuousAt (fun z : ℝ × ℝ => metricRead η c x z.1 i j) (p,p) := by
    simp only [metricRead,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  exact prob_pair lim lim (fun r _ => metricRead η c x r i j) cont

theorem count_reversal (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p)
    (active : 0 < p) (he : 0 < η) (hc : 0 < c) (f : Profile)
    (fit : forwardFit A initial depth size shots η c f) :
    countFocus A initial depth size shots η c (Conformal.Affine.reverse f) ∧
      ¬ ∃ C, OnRay (Conformal.Affine.reverse f) C ∧ Endless C := by
  have ha := Real.sqrt_pos.mpr (div_pos active (show 0 < 2 * η * c by positivity))
  have eq := count_focus_iff A initial deep many scan active he hc
  have ode := (eq f).mp fit.2.1
  exact ⟨(eq _).mpr (reversed f ode),fun h => exclusive f ha ode fit.1 ⟨fit.2.2,h⟩⟩


theorem counted_triad (r : ℕ) (start : Fin 3 → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (size : ℝ → ℕ) (he : 0 < η) (hc : 0 < c) :
    let B := triad r
    let a := ContactGeometry.rate B η c
    let f := Conformal.linear a
    let S := stressFromEnergy B c a (1/2)
    forwardFit (modes B) start depth size shots η c f ∧
    countFocus (modes B) start depth size shots η c (Conformal.Affine.reverse f) ∧
    (∀ x i j, inProb (countBank (modes B) start depth size shots ray)
      (fun t w => metricRead η c x (countInfo t w) i j)
      (atPoint x (ConformalTime.metric f).g i j)) ∧
    Continuity B c a S ∧
    ∀ x : Vec 4, einsteinL f 0 x = couplingConstant (modes B).ħ η • S x := by
  intro B a f S
  obtain ⟨eq,pos⟩ := triad_form r
  have bal : Balanced B := ⟨_,eq⟩
  have scan : countCone (modes B) start depth size shots (power B) := by
    intro v hv
    have e := count_info_limit (modes B) start deep many size v
    rwa [← (cone B).mp bal v (inFan_isNull (by decide : 3 ≤ 4)
      ((mem_fan (by decide : 3 ≤ 4) v).mp hv))]
  have fit : forwardFit (modes B) start depth size shots η c f :=
    (forward_iff _ _ deep many scan pos he hc f).mpr rfl
  refine ⟨fit,(count_reversal _ _ deep many scan pos he hc f fit).1,?_,
    (triad_solution r start deep he hc).2.2⟩
  intro x i j
  obtain ⟨g,⟨hg,lim⟩,_⟩ := metric_counts _ _ deep many scan pos he hc x i j
  have e : g = f := (forward_iff _ _ deep many scan pos he hc g).mp hg
  rwa [e] at lim


def rayLevel (p : ℝ) (f : Profile) (s : ℝ) := Real.exp (-f.1 s)^2 * p

def sectionRay (f : Profile) (s : ℝ) := Conformal.probe f (fun _ => s) ray

theorem level_counts (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p) (f : Profile) (s : ℝ) :
    inProb (countBank A initial depth size shots (sectionRay f s))
      (fun t w => countInfo t w) (rayLevel p f s) := by
  have h := prob_unique (count_info_limit A initial deep many size ray)
    (cone_counts A initial deep many scan ray light)
  rw [ContactGeometry.normalized,one_pow,mul_one] at h
  have e := count_info_limit A initial deep many size (sectionRay f s)
  simp only [sectionRay,Conformal.probe,Matrix.mulVec_smul,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,h,← mul_assoc,← sq] at e
  exact e

def spanExp (a t : ℝ) := Real.exp (a*t) - Real.exp (-(a*t))

theorem span_pos {a s : ℝ} (ha : 0 < a) (hs : 0 < s) : 0 < spanExp a s :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_self (mul_pos ha hs)))

def interpolateWave (a s t w : ℝ) :=
  Real.exp (-(a*t)) + (w - Real.exp (-(a*s))) * spanExp a t / spanExp a s

theorem wave_interpolate {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (f : Profile) (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    interpolateWave a s t (Real.exp (-f.1 s)) = Real.exp (-f.1 t) := by
  have aux (r : ℝ) : 2*a * (Real.exp (-f.1 r) - Real.exp (-(a*r))) =
      (a - f.d1.1 0) * spanExp a r := by
    unfold spanExp
    linear_combination Conformal.Affine.shape f ode init r
  unfold interpolateWave
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff (span_pos ha hs).ne']
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  rw [← mul_assoc,aux,← mul_assoc (2*a),aux]
  ring

def inferWave (η c s t p y : ℝ) :=
  interpolateWave (Real.sqrt (p / (2*η*c))) s t (Real.sqrt (y/p))

theorem exact_wave {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (active : 0 < p)
    (rateEq : a = Real.sqrt (p / (2*η*c))) (f : Profile)
    (ode : Solves f a) (init : f.1 0 = 0) (t : ℝ) :
    inferWave η c s t p (rayLevel p f s) = Real.exp (-f.1 t) := by
  rw [inferWave,← rateEq,rayLevel,mul_div_cancel_right₀ _ active.ne',
    Real.sqrt_sq (Real.exp_pos _).le]
  exact wave_interpolate ha hs f ode init t

theorem level_unique {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (active : 0 < p)
    (f g : Profile) (of' : Solves f a) (og : Solves g a)
    (nf : f.1 0 = 0) (ng : g.1 0 = 0) :
    rayLevel p f s = rayLevel p g s ↔ f = g := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have e := congrArg (fun y => Real.sqrt (y/p)) h
  simp only [rayLevel,mul_div_cancel_right₀ _ active.ne',Real.sqrt_sq (Real.exp_pos _).le] at e
  apply Subtype.ext
  funext t
  apply neg_injective
  apply Real.exp_injective
  rw [← wave_interpolate ha hs f of' nf,← wave_interpolate ha hs g og ng,e]

theorem reversal_level {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (active : 0 < p)
    (f : Profile) (ode : Solves f a) (init : f.1 0 = 0) :
    rayLevel p f s = rayLevel p (Conformal.Affine.reverse f) s ↔ f.d1.1 0 = 0 := by
  rw [level_unique ha hs active f _ ode (reversed f ode) init
    (by change f.1 (-0) = 0; simpa)]
  constructor
  · intro h
    have e := congrArg (fun g : Profile => g.d1.1 0) h
    simp only [reverse_first,neg_zero] at e
    linarith
  intro h
  apply Subtype.ext
  funext t
  apply neg_injective
  apply Real.exp_injective
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  rw [Conformal.Affine.shape f ode init,Conformal.Affine.shape _ (reversed f ode)
    (by change f.1 (-0) = 0; simpa),reverse_first,neg_zero,h,neg_zero]


def twoBanks (depth size shots : ℝ → ℕ) (f : Profile) (s t : ℝ) :=
  (countBank A initial depth size shots ray t).prod
    (countBank A initial depth size shots (sectionRay f s) t)

def inferredEntry (η c s : ℝ) (x : Vec 4) (i j : Fin 4) (p y : ℝ) :=
  Real.exp (2 * -Real.log (inferWave η c s (x 0) p y)) * minkowskiMatrix 4 i j

theorem interpolate_cont {s : ℝ} (active : 0 < p) (he : 0 < η) (hc : 0 < c)
    (hs : 0 < s) (t y : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => inferWave η c s t z.1 z.2) (p,y) := by
  have ha := Real.sqrt_pos.mpr (div_pos active (show 0 < 2*η*c by positivity))
  have den := (span_pos ha hs).ne'
  unfold inferWave interpolateWave
  have expo (r : ℝ) : ContinuousAt
      (fun z : ℝ × ℝ => Real.exp (-(Real.sqrt (z.1 / (2*η*c))*r))) (p,y) := by fun_prop
  have root : ContinuousAt (fun z : ℝ × ℝ => Real.sqrt (z.2/z.1)) (p,y) :=
    (continuousAt_snd.div continuousAt_fst active.ne').sqrt
  have span (r : ℝ) : ContinuousAt
      (fun z : ℝ × ℝ => spanExp (Real.sqrt (z.1 / (2*η*c))) r) (p,y) := by
    unfold spanExp
    fun_prop
  exact (expo t).add (((root.sub (expo s)).mul (span t)).div (span s) den)

theorem two_point_metric (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p)
    (active : 0 < p) (he : 0 < η) (hc : 0 < c) (f : Profile)
    (init : f.1 0 = 0) (focus : countFocus A initial depth size shots η c f)
    {s : ℝ} (hs : 0 < s) (x : Vec 4) (i j : Fin 4) :
    inProb (twoBanks A initial depth size shots f s)
      (fun t w => inferredEntry η c s x i j (countInfo t w.1) (countInfo t w.2))
      (atPoint x (ConformalTime.metric f).g i j) := by
  have ha := Real.sqrt_pos.mpr (div_pos active (show 0 < 2*η*c by positivity))
  have ode := (count_focus_iff A initial deep many scan active he hc f).mp focus
  have value := exact_wave ha hs active (η := η) (c := c) rfl f ode init (x 0)
  have nz := value.trans_ne (Real.exp_pos _).ne'
  have cont : ContinuousAt (fun z : ℝ × ℝ => inferredEntry η c s x i j z.1 z.2)
      (p,rayLevel p f s) := by
    have l : ContinuousAt (fun z : ℝ × ℝ => Real.log (inferWave η c s (x 0) z.1 z.2))
        (p,rayLevel p f s) := (interpolate_cont active he hc hs (x 0) (rayLevel p f s)).log nz
    unfold inferredEntry
    fun_prop
  have origin := cone_counts A initial deep many scan ray light
  rw [ContactGeometry.normalized,one_pow,mul_one] at origin
  let law := twoBanks A initial depth size shots f s
  have l := prob_pull (q := law) (fun _ w => w.1) (fun _ E => left_event _ _ E) origin
  have r := prob_pull (q := law) (fun _ w => w.2) (fun _ E => right_event _ _ E)
    (level_counts A initial deep many scan f s)
  have h := prob_pair l r (inferredEntry η c s x i j) cont
  have eq : inferredEntry η c s x i j p (rayLevel p f s) =
      atPoint x (ConformalTime.metric f).g i j := by
    rw [inferredEntry,value,Real.log_exp,neg_neg]
    rfl
  rwa [eq] at h


section CurrentMetric
open scoped ContDiff
open Conformal.Inference
variable (B : Design 4 n) (y : Fin n → Fin 4 → ℝ → ℝ) (g : ℝ)

def loadRatio (t : ℝ) := 1 + (currentLoad B y 1 t - currentLoad B y 1 0) / g
def loadDrive (t : ℝ) := Real.sqrt (loadRatio B y g t)

/-- Proposed current law. The probe amplitude is a function of the currents alone. -/
def LoadRun :=
  (∀ t, 0 < loadRatio B y g t) ∧
  (∀ j k, visibleCurrent B y j k 0 = visibleCurrent B y 1 1 0 * spatialFrame j k) ∧
  ∀ i k t, HasDerivAt (y i k)
    (g * (modes B).energyWeight i * B.row i k * loadDrive B y g t) t

theorem load_deriv (pos : 0 < g) (run : LoadRun B y g) (t : ℝ) :
    HasDerivAt (loadDrive B y g) (visibleCurrent B y 1 1 t) t := by
  have h : HasDerivAt (currentLoad B y 1)
      (∑ i, 2 * g * loadDrive B y g t * (B.row i 1 * y i 1 t)) t := by
    unfold currentLoad
    apply HasDerivAt.fun_sum
    intro i _
    convert ((run.2.2 i 1 t).pow 2).div_const ((modes B).energyWeight i) using 1
    have := Conformal.Collective.energy_pos (modes B) i
    field_simp
    ring
  rw [← Finset.mul_sum] at h
  have d := (((h.sub_const (currentLoad B y 1 0)).div_const g).const_add 1).sqrt (run.1 t).ne'
  apply d.congr_deriv
  change 2*g*loadDrive B y g t * visibleCurrent B y 1 1 t / g /
    (2 * loadDrive B y g t) = _
  have w : 0 < loadDrive B y g t := Real.sqrt_pos.mpr (run.1 t)
  field_simp

theorem load_projection (shape : form B = power B • spatialFrame)
    (run : LoadRun B y g) (j k : Fin 4) (t : ℝ) :
    HasDerivAt (visibleCurrent B y j k)
      (g * (modes B).temperature * power B * loadDrive B y g t * spatialFrame j k) t := by
  have d : HasDerivAt (visibleCurrent B y j k)
      (∑ i, B.row i j * (g * (modes B).energyWeight i * B.row i k * loadDrive B y g t)) t :=
    HasDerivAt.fun_sum fun i _ => (run.2.2 i k t).const_mul _
  rw [frame_sum,shape,Matrix.smul_apply,smul_eq_mul] at d
  exact d.congr_deriv (by ring)

theorem load_profile (pos : 0 < g) (shape : form B = power B • spatialFrame)
    (run : LoadRun B y g) :
    ∃ f : Profile, f.1 0 = 0 ∧ wave f = loadDrive B y g ∧ FrameFlow B f g y := by
  have w := load_deriv B y g pos run
  have v (t : ℝ) : HasDerivAt (visibleCurrent B y 1 1)
      (g * (modes B).temperature * power B * loadDrive B y g t) t := by
    have d := load_projection B y g shape run 1 1 t
    rwa [show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one] at d
  have smooth (m : ℕ) : ContDiff ℝ m (loadDrive B y g) ∧
      ContDiff ℝ m (visibleCurrent B y 1 1) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero,contDiff_zero]
      exact ⟨continuous_iff_continuousAt.mpr fun t => (w t).continuousAt,
        continuous_iff_continuousAt.mpr fun t => (v t).continuousAt⟩
    | succ m ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
      refine ⟨⟨fun t => (w t).differentiableAt,by simp,?_⟩,
        ⟨fun t => (v t).differentiableAt,by simp,?_⟩⟩
      · rw [funext fun t => (w t).deriv]
        exact ih.2
      · rw [funext fun t => (v t).deriv]
        exact contDiff_const.mul ih.1
  have reg : ContDiff ℝ ∞ (loadDrive B y g) := contDiff_infty.mpr fun m => (smooth m).1
  have nz (t : ℝ) : 0 < loadDrive B y g t := Real.sqrt_pos.mpr (run.1 t)
  let f : Profile := ⟨fun t => -Real.log (loadDrive B y g t),
    (reg.log fun t => (nz t).ne').neg⟩
  have eq : wave f = loadDrive B y g := by
    funext t
    simp [f,wave,Real.exp_log (nz t)]
  refine ⟨f,by simp [f,loadDrive,loadRatio],eq,?_⟩
  rw [FrameFlow,eq]
  refine ⟨?_,run.2.2⟩
  intro j k t
  let G := fun s => visibleCurrent B y j k s - visibleCurrent B y 1 1 s * spatialFrame j k
  have zero (s : ℝ) : HasDerivAt G 0 s :=
    ((load_projection B y g shape run j k s).sub ((v s).mul_const (spatialFrame j k))).congr_deriv
      (sub_self _)
  have e := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  unfold G at e
  rw [run.2.1 j k,sub_self] at e
  exact ((w t).mul_const _).congr_deriv (sub_eq_zero.mp e).symm


theorem frame_load (pos : 0 < g) (f : Profile) (init : f.1 0 = 0)
    (ev : FrameFlow B f g y) : LoadRun B y g := by
  have eq (t : ℝ) : loadRatio B y g t = wave f t ^ 2 := by
    rw [loadRatio,current_change B f g y ev (by decide : (1 : Fin 4) ≠ 0),
      mul_div_cancel_left₀ _ pos.ne',show wave f 0 = 1 by simp [wave,init]]
    ring
  have w (t : ℝ) : 0 < wave f t := Real.exp_pos _
  have proj (j k : Fin 4) : visibleCurrent B y j k 0 = velocity f 0 * spatialFrame j k :=
    (ev.1 j k 0).unique ((wave_deriv f 0).mul_const _)
  refine ⟨fun t => (eq t).symm ▸ pow_pos (w t) 2,?_,?_⟩
  · intro j k
    rw [proj,proj,show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one]
  intro i k t
  rw [loadDrive,eq,Real.sqrt_sq (w t).le]
  exact ev.2 i k t

theorem triad_load (r : ℕ) (pos : 0 < g) :
    ∃ z, LoadRun (triad r) z g := by
  exact ⟨_,frame_load (triad r) _ g pos _ (by simp [Conformal.linear]) (triad_flow g r pos).1⟩

def loadDensity (c : ℝ) := (2*c*(g*(modes B).temperature))⁻¹

def loadBanks (depth size shots : ℝ → ℕ) (s t : ℝ) :=
  (countBank (modes B) initial depth size shots ray t).prod
    (countBank (modes B) initial depth size shots (loadDrive B y g s • ray) t)

theorem load_geometry (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (size : ℝ → ℕ) (hc : 0 < c) (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g) :
    let η := loadDensity B g c
    let Λ := 3 * (visibleCurrent B y 1 1 0 ^ 2 - g * (modes B).temperature * power B)
    ∃ f : Profile, f.1 0 = 0 ∧ wave f = loadDrive B y g ∧
      countFocus (modes B) initial depth size shots η c f ∧
      (∀ s : ℝ, 0 < s →
        (rayLevel (power B) f s = rayLevel (power B) (Conformal.Affine.reverse f) s ↔
          visibleCurrent B y 1 1 0 = 0)) ∧
      (∀ s : ℝ, 0 < s → ∀ x i j,
        inProb (loadBanks initial B y g depth size shots s)
          (fun t w => inferredEntry η c s x i j (countInfo t w.1) (countInfo t w.2))
          (atPoint x (ConformalTime.metric f).g i j)) ∧
      ∀ x, einsteinL f Λ x = couplingConstant (modes B).ħ η • gateStress B f c x := by
  intro η Λ
  have temp := Conformal.Collective.temperature_pos (modes B)
  have he : 0 < η := by unfold η loadDensity; positivity
  obtain ⟨f,init,w,ev⟩ := load_profile B y g pos shape run
  have bal : Balanced B := ⟨power B,by rw [shape,spatialFrame,smul_add]⟩
  have scan : countCone (modes B) initial depth size shots (power B) := by
    intro v hv
    rw [← (cone B).mp bal v (inFan_isNull (by decide : 3 ≤ 4)
      ((mem_fan (by decide : 3 ≤ 4) v).mp hv))]
    exact count_info_limit _ _ deep many size v
  have sq : ContactGeometry.rate B η c ^ 2 = g * (modes B).temperature * power B := by
    apply mul_left_cancel₀ (show 2*η*c ≠ 0 by positivity)
    rw [ContactGeometry.square B he hc]
    unfold η loadDensity
    field_simp
  have ode : Solves f (ContactGeometry.rate B η c) := by
    intro t
    rw [sq,(frame_shape B f g y ev pos).2]
  have focus := (count_focus_iff _ _ deep many scan active he hc f).mpr ode
  have deriv : visibleCurrent B y 1 1 0 = -f.d1.1 0 := by
    have d := wave_deriv f 0
    rw [w] at d
    simpa [velocity,wave,init] using (load_deriv B y g pos run 0).unique d
  refine ⟨f,init,w,focus,?_,?_,?_⟩
  · intro s hs
    have ha : 0 < ContactGeometry.rate B η c := Real.sqrt_pos.mpr (div_pos active (by positivity))
    rw [reversal_level ha hs active f ode init,deriv,neg_eq_zero]
  · intro s hs x i j
    have h := two_point_metric _ _ deep many scan active he hc f init focus hs x i j
    have e : sectionRay f s = loadDrive B y g s • ray := by rw [← w]; rfl
    unfold twoBanks at h
    rw [e] at h
    exact h
  intro x
  have h := profile_identity B f g y ev pos init he hc ode x
  unfold Λ
  rw [deriv,neg_sq,← sq]
  exact h


def startProjection (v : Fin n → Fin 4 → ℝ) (j k : Fin 4) :=
  ∑ i, B.row i j * v i k

def loadStart (v : Fin n → Fin 4 → ℝ) :=
  LoadRun B y g ∧ ∀ i k, y i k 0 = v i k

theorem load_exists (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (v : Fin n → Fin 4 → ℝ) :
    (∃ z, loadStart B z g v) ↔
      (∀ j k, startProjection B v j k = startProjection B v 1 1 * spatialFrame j k) ∧
      |startProjection B v 1 1| ≤ clockRate B g := by
  constructor
  · rintro ⟨z,run,start⟩
    obtain ⟨f,init,_,ev⟩ := load_profile B z g pos shape run
    have le := (clock_sign B f g z ev pos active init (by decide : (1 : Fin 4) ≠ 0)).2.2
    exact ⟨fun j k => by simpa only [visibleCurrent,startProjection,start] using run.2.1 j k,
      by simpa only [initialCurrent,startProjection,start] using le⟩
  rintro ⟨align,bound⟩
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < clockRate B g := Real.sqrt_pos.mpr p
  obtain ⟨f,init,ode,slope⟩ := Conformal.InitialData.profile_exists ha bound
  have law (t : ℝ) : f.d1.1 t ^ 2 - f.d1.d1.1 t = g * (modes B).temperature * power B := by
    rw [ode,clockRate,Real.sq_sqrt p.le]
  let z := currents B f g
  have ev : FrameFlow B f g z := flow_realization B f g pos active shape law
  let w := fun i k t => z i k t + (v i k - z i k 0)
  have wf : FrameFlow B f g w := by
    constructor
    · intro j k t
      have e := (ev.1 j k 0).unique ((wave_deriv f 0).mul_const (spatialFrame j k))
      simp only [velocity,wave,init,slope,neg_neg,neg_zero,Real.exp_zero,mul_one] at e
      apply (ev.1 j k t).congr_deriv
      simp only [w,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,e]
      rw [show (∑ i, B.row i j * v i k) = _ from align j k,sub_self,add_zero]
    intro i k t
    exact (ev.2 i k t).add_const _
  exact ⟨w,frame_load B w g pos f init wf,fun i k => by simp [w]⟩

theorem load_unique (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) {v : Fin n → Fin 4 → ℝ}
    (start : loadStart B y g v) {z : Fin n → Fin 4 → ℝ → ℝ}
    (other : loadStart B z g v) : y = z := by
  obtain ⟨f,nf,wf,ef⟩ := load_profile B y g pos shape start.1
  obtain ⟨h,nh,wh,eh⟩ := load_profile B z g pos shape other.1
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < clockRate B g := Real.sqrt_pos.mpr p
  have ode (u : Profile) (j : Fin n → Fin 4 → ℝ → ℝ) (ev : FrameFlow B u g j) :
      Solves u (clockRate B g) := by
    intro t
    rw [(frame_shape B u g j ev pos).2,clockRate,Real.sq_sqrt p.le]
  have slope : f.d1.1 0 = h.d1.1 0 := by
    apply neg_injective
    rw [← initial_projection B f g y ef nf (by decide : (1 : Fin 4) ≠ 0),
      ← initial_projection B h g z eh nh (by decide : (1 : Fin 4) ≠ 0)]
    simp only [initialCurrent,start.2,other.2]
  have eq : loadDrive B y g = loadDrive B z g := by
    rw [← wf,← wh]
    funext t
    apply mul_left_cancel₀ (show 2 * clockRate B g ≠ 0 by positivity)
    rw [wave,wave,Conformal.Affine.shape f (ode f y ef) nf,
      Conformal.Affine.shape h (ode h z eh) nh,slope]
  funext i k t
  have d (s : ℝ) : HasDerivAt (fun r => y i k r - z i k r) 0 s := by
    have e := start.1.2.2 i k s
    rw [eq] at e
    exact (e.sub (other.1.2.2 i k s)).congr_deriv (sub_self _)
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  rw [start.2,other.2,sub_self] at e
  exact sub_eq_zero.mp e


def loadLambda :=
  3 * (visibleCurrent B y 1 1 0 ^ 2 - g * (modes B).temperature * power B)

theorem load_clock (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g) :
    ∃ f : Profile, wave f = loadDrive B y g ∧ f.1 0 = 0 ∧ FrameFlow B f g y ∧
      (loadLambda B y g = 0 ↔ HasClock f ∨ HasClock (Conformal.Affine.reverse f)) ∧
      (loadLambda B y g = -3 * clockRate B g ^ 2 ↔ visibleCurrent B y 1 1 0 = 0) ∧
      loadLambda B y g ∈ Set.Icc (-3 * clockRate B g ^ 2) 0 := by
  obtain ⟨f,init,w,ev⟩ := load_profile B y g pos shape run
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have sq : clockRate B g ^ 2 = _ := Real.sq_sqrt p.le
  have le : |visibleCurrent B y 1 1 0| ≤ clockRate B g :=
    (clock_sign B f g y ev pos active init (by decide : (1 : Fin 4) ≠ 0)).2.2
  have h := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs] at h
  refine ⟨f,w,init,ev,?_,?_,?_⟩
  · rw [one_direction B f g y ev pos active init (by decide : (1 : Fin 4) ≠ 0)]
    simp [loadLambda,visibleCurrent,initialCurrent,sub_eq_zero]
  · rw [loadLambda,← sq]
    constructor
    · intro e
      exact sq_eq_zero_iff.mp (by linarith only [e])
    intro e
    rw [e]
    ring
  rw [loadLambda,← sq]
  exact ⟨by linarith [sq_nonneg (visibleCurrent B y 1 1 0)],by linarith⟩

theorem load_range (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (Λ : ℝ) :
    (∃ z, LoadRun B z g ∧ loadLambda B z g = Λ) ↔
      Λ ∈ Set.Icc (-3 * clockRate B g ^ 2) 0 := by
  constructor
  · rintro ⟨z,run,rfl⟩
    obtain ⟨_,_,_,_,_,_,e⟩ := load_clock B z g pos active shape run
    exact e
  rintro ⟨lo,hi⟩
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < clockRate B g := Real.sqrt_pos.mpr p
  let j := Real.sqrt (Λ / 3 + clockRate B g ^ 2)
  have jsq : j^2 = Λ / 3 + clockRate B g ^ 2 := Real.sq_sqrt (by linarith)
  have bound : |j| ≤ clockRate B g := by
    rw [abs_of_nonneg (show 0 ≤ j from Real.sqrt_nonneg _)]
    nlinarith
  obtain ⟨f,init,ode,slope⟩ := Conformal.InitialData.profile_exists ha bound
  have law (t : ℝ) : f.d1.1 t ^ 2 - f.d1.d1.1 t = g * (modes B).temperature * power B := by
    rw [ode,clockRate,Real.sq_sqrt p.le]
  let z := currents B f g
  have ev : FrameFlow B f g z := flow_realization B f g pos active shape law
  refine ⟨z,frame_load B z g pos f init ev,?_⟩
  have e : visibleCurrent B z 1 1 0 = -f.d1.1 0 :=
    initial_projection B f g z ev init (by decide : (1 : Fin 4) ≠ 0)
  rw [loadLambda,e,slope,neg_neg,jsq,clockRate,Real.sq_sqrt p.le]
  ring

theorem load_interval_field (initial : Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (size : ℝ → ℕ) (hc : 0 < c) (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (Λ : ℝ)
    (allowed : Λ ∈ Set.Icc (-3 * clockRate B g ^ 2) 0) :
    let η := loadDensity B g c
    ∃ z f, LoadRun B z g ∧ loadLambda B z g = Λ ∧
      wave f = loadDrive B z g ∧ countFocus (modes B) initial depth size shots η c f ∧
      (∀ s : ℝ, 0 < s → ∀ x i j,
        inProb (loadBanks initial B z g depth size shots s)
          (fun t w => inferredEntry η c s x i j (countInfo t w.1) (countInfo t w.2))
          (atPoint x (ConformalTime.metric f).g i j)) ∧
      ∀ x, einsteinL f Λ x = couplingConstant (modes B).ħ η • gateStress B f c x := by
  obtain ⟨z,run,rfl⟩ := (load_range B g pos active shape Λ).mpr allowed
  obtain ⟨f,_,w,focus,_,estimate,field⟩ :=
    load_geometry initial B z g deep many size hc pos active shape run
  exact ⟨z,f,run,rfl,w,focus,estimate,field⟩


def loadCounts (depth size shots : ℝ → ℕ) (s t : ℝ) :=
  countBank (modes B) initial depth size shots (loadDrive B y g s • ray) t

theorem drive_projection (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    {z : Fin n → Fin 4 → ℝ → ℝ} (other : LoadRun B z g) :
    loadDrive B y g = loadDrive B z g ↔
      visibleCurrent B y 1 1 0 = visibleCurrent B z 1 1 0 := by
  constructor
  · intro h
    have d := load_deriv B y g pos run 0
    rw [h] at d
    exact d.unique (load_deriv B z g pos other 0)
  intro h
  obtain ⟨f,nf,wf,ef⟩ := load_profile B y g pos shape run
  obtain ⟨u,nu,wu,eu⟩ := load_profile B z g pos shape other
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have ha : 0 < clockRate B g := Real.sqrt_pos.mpr p
  have ode (F : Profile) (j : Fin n → Fin 4 → ℝ → ℝ) (ev : FrameFlow B F g j) :
      Solves F (clockRate B g) := by
    intro t
    rw [(frame_shape B F g j ev pos).2,clockRate,Real.sq_sqrt p.le]
  change initialCurrent B y 1 = initialCurrent B z 1 at h
  rw [initial_projection B f g y ef nf (by decide : (1 : Fin 4) ≠ 0),
    initial_projection B u g z eu nu (by decide : (1 : Fin 4) ≠ 0),neg_inj] at h
  rw [← wf,← wu]
  funext t
  apply mul_left_cancel₀ (show 2 * clockRate B g ≠ 0 by positivity)
  rw [wave,wave,Conformal.Affine.shape f (ode f y ef) nf,
    Conformal.Affine.shape u (ode u z eu) nu,h]

theorem load_count_limit (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) (s : ℝ) :
    inProb (loadCounts initial B y g depth size shots s) (fun t w => countInfo t w)
      (loadDrive B y g s ^ 2 * power B) := by
  have e := count_info_limit (modes B) initial deep many size (loadDrive B y g s • ray)
  rw [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq] at e
  exact e

theorem count_identifies_current (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) {s : ℝ} (hs : 0 < s)
    (pos : 0 < g) (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (run : LoadRun B y g) {z : Fin n → Fin 4 → ℝ → ℝ} (other : LoadRun B z g) :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), loadCounts initial B y g depth size shots s t =
      loadCounts initial B z g depth size shots s t) ↔
      visibleCurrent B y 1 1 0 = visibleCurrent B z 1 1 0 := by
  rw [← drive_projection B y g pos active shape run other]
  constructor
  · intro h
    have lim := load_count_limit initial B y g deep many size s
    have same : inProb (loadCounts initial B y g depth size shots s) (fun t w => countInfo t w)
        (loadDrive B z g s ^ 2 * power B) := by
      intro ε p
      apply (load_count_limit initial B z g deep many size s ε p).congr'
      filter_upwards [h] with t ht
      rw [ht]
    have eq := prob_unique lim same
    obtain ⟨f,nf,wf,ef⟩ := load_profile B y g pos shape run
    obtain ⟨u,nu,wu,eu⟩ := load_profile B z g pos shape other
    have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
    have ha : 0 < clockRate B g := Real.sqrt_pos.mpr p
    have ode (F : Profile) (j : Fin n → Fin 4 → ℝ → ℝ) (ev : FrameFlow B F g j) :
        Solves F (clockRate B g) := by
      intro t
      rw [(frame_shape B F g j ev pos).2,clockRate,Real.sq_sqrt p.le]
    rw [← wf,← wu] at eq ⊢
    rw [(level_unique ha hs active f u (ode f y ef) (ode u z eu) nf nu).mp eq]
  intro e
  filter_upwards with t
  rw [loadCounts,loadCounts,e]

def reversedCurrent (i : Fin n) (k : Fin 4) (t : ℝ) := -y i k (-t)

theorem load_reverse (pos : 0 < g) (shape : form B = power B • spatialFrame)
    (run : LoadRun B y g) : LoadRun B (reversedCurrent y) g := by
  obtain ⟨f,init,_,ev⟩ := load_profile B y g pos shape run
  exact frame_load B _ g pos (Conformal.Affine.reverse f) (by simp [Conformal.Affine.reverse,init])
    (reverse_frame B f g y ev)

theorem current_reversal_iff (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g) :
    y = reversedCurrent y ↔ ∀ i k, y i k 0 = 0 := by
  constructor
  · intro e i k
    have h := congrArg (fun z : Fin n → Fin 4 → ℝ → ℝ => z i k 0) e
    simp only [reversedCurrent,neg_zero] at h
    linarith
  intro zero
  apply load_unique B y g pos active shape (v := fun _ _ => 0) ⟨run,zero⟩
  exact ⟨load_reverse B y g pos shape run,by simp [reversedCurrent,zero]⟩


theorem reversal_counts (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) {s : ℝ} (hs : 0 < s)
    (pos : 0 < g) (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (run : LoadRun B y g) :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), loadCounts initial B y g depth size shots s t =
      loadCounts initial B (reversedCurrent y) g depth size shots s t) ↔
      visibleCurrent B y 1 1 0 = 0 := by
  rw [count_identifies_current initial B y g deep many size hs pos active shape run
    (load_reverse B y g pos shape run)]
  simp only [visibleCurrent,reversedCurrent,neg_zero,mul_neg,Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

theorem hidden_reversal (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n)
    {L : ℝ} (hp : 0 < L) :
    ∃ z, LoadRun B z g ∧ currentLoad B z 1 0 = L ∧ z ≠ reversedCurrent z ∧
      ∀ (start : Fin n → LadderState ℕ) depth size shots s t,
        loadCounts start B z g depth size shots s t =
        loadCounts start B (reversedCurrent z) g depth size shots s t := by
  let a := clockRate B g
  let f := Conformal.Affine.symmetric a
  have init : f.1 0 = 0 := by simp [f,Conformal.Affine.symmetric]
  have zero : f.d1.1 0 = 0 := by simp [f,symmetric_first]
  have law (t : ℝ) : f.d1.1 t ^ 2 - f.d1.d1.1 t = g * (modes B).temperature * power B := by
    have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
    exact (symmetric_solves a t).trans (Real.sq_sqrt p.le)
  have ev := flow_realization B f g pos active shape law
  obtain ⟨z,hz,hid⟩ := arbitrary_hidden B f g _ ev pos active many hp.le
  have run := frame_load B z g pos f init hz
  have level : currentLoad B z 1 0 = L := by
    rw [load_split B f g z hz pos active (by decide : (1 : Fin 4) ≠ 0),hid]
    simp [velocity,zero]
  refine ⟨z,run,level,?_,?_⟩
  · intro eq
    have e := (current_reversal_iff B z g pos active shape run).mp eq
    simp [currentLoad,e] at level
    exact hp.ne level
  have j : visibleCurrent B z 1 1 0 = 0 := by
    change initialCurrent B z 1 = 0
    rw [initial_projection B f g z hz init (by decide : (1 : Fin 4) ≠ 0),zero,neg_zero]
  have same := (drive_projection B z g pos active shape run
    (load_reverse B z g pos shape run)).mpr (by
      simp only [visibleCurrent,reversedCurrent,neg_zero,mul_neg,Finset.sum_neg_distrib]
      unfold visibleCurrent at j
      rw [j,neg_zero])
  intro start depth size shots s t
  rw [loadCounts,loadCounts,same]

theorem hidden_threshold (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (many : enoughCounts shots) (size : ℝ → ℕ) {s : ℝ} (hs : 0 < s)
    (pos : 0 < g) (active : 0 < power B) (shape : form B = power B • spatialFrame) :
    (∃ z, LoadRun B z g ∧ z ≠ reversedCurrent z ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), loadCounts initial B z g depth size shots s t =
        loadCounts initial B (reversedCurrent z) g depth size shots s t) ↔ 3 < n := by
  constructor
  · rintro ⟨z,run,ne,blind⟩
    have j := (reversal_counts initial B z g deep many size hs pos active shape run).mp blind
    obtain ⟨f,_,_,ev⟩ := load_profile B z g pos shape run
    have dim := hidden_dimension B f g z ev pos active
    rw [ne_eq,current_reversal_iff B z g pos active shape run] at ne
    push Not at ne
    obtain ⟨i,k,nz⟩ := ne
    let v : Fin n → ℝ := fun l => z l k 0
    have mem : v ∈ LinearMap.ker (spatialRead B) := by
      rw [LinearMap.mem_ker]
      funext r
      change visibleCurrent B z r.succ k 0 = 0
      rw [run.2.1,j,zero_mul]
    have nn : (⟨v,mem⟩ : LinearMap.ker (spatialRead B)) ≠ 0 :=
      fun h => nz (congrArg (fun w : LinearMap.ker (spatialRead B) => w.val i) h)
    let : Nontrivial (LinearMap.ker (spatialRead B)) := ⟨_,_,nn⟩
    have h := Module.finrank_pos (R := ℝ) (M := LinearMap.ker (spatialRead B))
    omega
  intro hn
  obtain ⟨z,run,_,ne,eq⟩ := hidden_reversal B g pos active shape hn one_pos
  exact ⟨z,run,ne,Eventually.of_forall (eq initial depth size shots s)⟩


def atCurrent (t : ℝ) (i : Fin n) (k : Fin 4) := y i k t

/-- Subtract the collective motion using only the simultaneous current readings. -/
def residualRead (i : Fin n) (k : Fin 4) (v : Fin n → Fin 4 → ℝ) :=
  v i k - (g * (modes B).energyWeight i * B.row i k) *
    (startProjection B v 1 1 / (g * (modes B).temperature * power B))

theorem residual_fixed (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    (i : Fin n) (k : Fin 4) (t : ℝ) :
    residualRead B g i k (atCurrent y t) = residualRead B g i k (atCurrent y 0) := by
  obtain ⟨f,_,_,ev⟩ := load_profile B y g pos shape run
  have eq (s : ℝ) : startProjection B (atCurrent y s) 1 1 = velocity f s := by
    have d := (ev.1 1 1 s).unique ((wave_deriv f s).mul_const (spatialFrame 1 1))
    rwa [show spatialFrame 1 1 = 1 by
      norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one] at d
  rw [residualRead,residualRead,eq,eq]
  change y i k t - currents B f g i k t = offsetCurrent B f g y k i
  exact sub_eq_iff_eq_add'.mpr ((current_split B f g y ev pos active k).2 i t)

def orientedRun (b : Bool) := if b then reversedCurrent y else y

theorem residual_pair (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    (silent : visibleCurrent B y 1 1 0 = 0)
    (i : Fin n) (k : Fin 4) (b : Bool) (t : ℝ) :
    residualRead B g i k (atCurrent (orientedRun y b) t) =
      if b then -y i k 0 else y i k 0 := by
  have law : LoadRun B (orientedRun y b) g := by
    cases b
    · exact run
    exact load_reverse B y g pos shape run
  rw [residual_fixed B _ g pos active shape law]
  unfold visibleCurrent at silent
  cases b <;>
    simp [orientedRun,residualRead,atCurrent,reversedCurrent,startProjection,
      mul_neg,Finset.sum_neg_distrib,silent]

def writePolarity (i : Fin n) (k : Fin 4) (m : ℕ)
    (w : (Fin n → Fin 4 → ℝ) × Bits m) :=
  (w.1,fun j => w.2 j ^^ decide (0 < residualRead B g i k w.1))

theorem write_involutive (i : Fin n) (k : Fin 4) (m : ℕ) :
    Function.Involutive (writePolarity B g i k m) := by
  rintro ⟨v,r⟩
  apply Prod.ext
  · rfl
  funext j
  have cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
  exact cancel (r j) (decide (0 < residualRead B g i k v))

def polarityWord (i : Fin n) (k : Fin 4) {m : ℕ} (times : Fin m → ℝ) (b : Bool) : Bits m :=
  fun j => (writePolarity B g i k 1 (atCurrent (orientedRun y b) (times j),fun _ => false)).2 0

theorem polarity_law (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    (silent : visibleCurrent B y 1 1 0 = 0)
    {i : Fin n} {k : Fin 4} (nz : y i k 0 ≠ 0)
    {m : ℕ} (times : Fin m → ℝ) (b : Bool) (j : Fin m) :
    polarityWord B y g i k times b j = (b ^^ decide (0 < y i k 0)) := by
  unfold polarityWord writePolarity
  dsimp only
  rw [residual_pair B y g pos active shape run silent]
  rcases nz.lt_or_gt with h|h
  · cases b <;> simp [h.not_gt,neg_pos.mpr h]
  cases b <;> simp [h,not_lt.mpr (neg_nonpos.mpr h.le)]


def polarityVote {m : ℕ} (ref : Bool) (w : Bits m) :=
  decide (m < 2 * (Finset.univ.filter (fun j => w j ≠ ref)).card)

theorem polarity_majority (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    (silent : visibleCurrent B y 1 1 0 = 0)
    {i : Fin n} {k : Fin 4} (nz : y i k 0 ≠ 0)
    {m : ℕ} (times : Fin m → ℝ) (b : Bool) (w : Bits m)
    (few : 2 * (Finset.univ.filter (fun j =>
      w j ≠ polarityWord B y g i k times b j)).card < m) :
    polarityVote (decide (0 < y i k 0)) w = b := by
  let ref := decide (0 < y i k 0)
  have e := polarity_law B y g pos active shape run silent nz times b
  simp only [e] at few
  unfold polarityVote
  cases b
  · simp only [Bool.false_xor] at few
    exact decide_eq_false (by omega)
  simp only [Bool.true_xor] at few
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun j => w j ≠ ref)
  have eq : (Finset.univ.filter (fun j => ¬ w j ≠ ref)) =
      (Finset.univ.filter (fun j => w j ≠ !ref)) := by
    ext j
    simp only [Finset.mem_filter]
    cases w j <;> cases ref <;> simp
  rw [eq,Finset.card_univ,Fintype.card_fin] at split
  apply decide_eq_true
  unfold ref at split
  omega

theorem polarity_price (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (run : LoadRun B y g)
    (silent : visibleCurrent B y 1 1 0 = 0)
    {i : Fin n} {k : Fin 4} (nz : y i k 0 ≠ 0)
    {m : ℕ} (times : Fin m → ℝ) (j : Fin m) (t : ℝ)
    (bath : ThermalBath) (law : ProbDist Bool) (Q : ℝ) :
    let word := polarityWord B y g i k times
    let keep := fun b => decide (0 < residualRead B g i k (atCurrent (orientedRun y b) t))
    (RecordRecovery.ClearGiven bath law word keep (fun _ => false) Q ↔ 0 ≤ Q) ∧
    (RecordRecovery.ClearGiven bath law word (fun _ => ()) (fun _ => false) Q ↔
      bath.kT * shannonEntropy law ≤ Q) := by
  intro word keep
  have r (b : Bool) := polarity_law B y g pos active shape run silent nz times b j
  have inj : Function.Injective word := by
    intro b c h
    have e := congrFun h j
    unfold word at e
    rw [r,r] at e
    exact Bool.xor_left_inj.mp e
  have ik : Function.Injective keep := by
    intro b c h
    have e (x : Bool) : keep x = (x ^^ decide (0 < y i k 0)) := by
      simpa [keep,polarityWord,writePolarity] using
        polarity_law B y g pos active shape run silent nz (fun _ : Fin 1 => t) x 0
    rw [e,e] at h
    exact Bool.xor_left_inj.mp h
  have pair {X : Type} (f : Bool → X) : Function.Injective (fun b => (word b,f b)) :=
    fun _ _ h => inj (congrArg Prod.fst h)
  constructor
  · rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective (pair keep),
      shannonEntropy_push_of_injective ik,sub_self,mul_zero]
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective (pair (fun _ => ())),
    pushDist_const,shannonEntropy_pointMass,sub_zero]


theorem hidden_channel (start : Fin n → LadderState ℕ)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (samples : enoughCounts shots) (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n)
    {L : ℝ} (hp : 0 < L) :
    ∃ z i k, LoadRun B z g ∧ currentLoad B z 1 0 = L ∧
      (∀ (start : Fin n → LadderState ℕ) depth size shots s t,
        loadCounts start B z g depth size shots s t =
        loadCounts start B (reversedCurrent z) g depth size shots s t) ∧
      (∀ m, Function.Involutive (writePolarity B g i k m)) ∧
      (∀ {m : ℕ} (times : Fin m → ℝ) b (w : Bits m),
        2 * (Finset.univ.filter (fun j =>
          w j ≠ polarityWord B z g i k times b j)).card < m →
        polarityVote (decide (0 < z i k 0)) w = b) ∧
      ∀ {m : ℕ} (times : Fin m → ℝ) (_ : Fin m) (t : ℝ) (bath : ThermalBath)
        (law : ProbDist Bool) (Q : ℝ),
        let word := polarityWord B z g i k times
        let keep := fun b => decide (0 < residualRead B g i k (atCurrent (orientedRun z b) t))
        (RecordRecovery.ClearGiven bath law word keep (fun _ => false) Q ↔ 0 ≤ Q) ∧
        (RecordRecovery.ClearGiven bath law word (fun _ => ()) (fun _ => false) Q ↔
          bath.kT * shannonEntropy law ≤ Q) := by
  obtain ⟨z,run,level,ne,eq⟩ := hidden_reversal B g pos active shape many hp
  have sil : visibleCurrent B z 1 1 0 = 0 := by
    exact (reversal_counts start B z g deep samples depth one_pos pos active shape run).mp
      (Eventually.of_forall (eq start depth depth shots 1))
  rw [ne_eq,current_reversal_iff B z g pos active shape run] at ne
  push Not at ne
  obtain ⟨i,k,nz⟩ := ne
  exact ⟨z,i,k,run,level,eq,write_involutive B g i k,
    fun times b w => polarity_majority B z g pos active shape run sil nz times b w,
    fun times j t bath law Q => polarity_price B z g pos active shape run sil nz times j t bath law Q⟩


def orientColumns (b : Bool) (u : Fin 4 → Fin n → ℝ) := if b then -u else u

def polarityControl (v : Fin 4 → Fin n → ℝ) (ref : Bool) {m : ℕ}
    (state : Bits m × (Fin 4 → Fin n → ℝ)) :=
  (state.1,orientColumns (polarityVote ref state.1) (switchColumns B v state.2))

theorem control_laws (v : Fin 4 → Fin n → ℝ) (ref : Bool) (m : ℕ) :
    Function.Involutive (polarityControl B v ref (m := m)) ∧
    ∀ (w : Bits m) u k, let out := (polarityControl B v ref (w,u)).2 k
                       pairing B out out = pairing B (u k) (u k) := by
  constructor
  · rintro ⟨w,u⟩
    simp only [polarityControl,orientColumns]
    split <;> simp [switch_neg,(switch_laws B v).1 u]
  intro w u k
  have e := (switch_laws B v).2 u k
  simp only [polarityControl,orientColumns]
  split
  · simpa [pairing] using e
  exact e

theorem control_hit (v : Fin 4 → Fin n → ℝ) (u target : Fin 4 → Fin n → ℝ)
    (hit : switchColumns B v u = target) (ref b : Bool) {m : ℕ}
    (w : Bits m) (vote : polarityVote ref w = b) :
    polarityControl B v ref (w,orientColumns b u) = (w,target) := by
  cases b <;> simp [polarityControl,vote,orientColumns,switch_neg,hit]

theorem control_price (v : Fin 4 → Fin n → ℝ) (u target : Fin 4 → Fin n → ℝ)
    (hit : switchColumns B v u = target) (ref : Bool) {m : ℕ}
    (words : Bool → Bits m) (correct : ∀ b, polarityVote ref (words b) = b)
    {X : Type} [Fintype X] [DecidableEq X] (read : (Fin 4 → Fin n → ℝ) → X)
    (bath : ThermalBath) (law : ProbDist Bool) (Q : ℝ) :
    let out := fun b => (polarityControl B v ref (words b,orientColumns b u)).2
    RecordRecovery.ClearGiven bath law words (fun b => read (out b))
      (fun _ => false) Q ↔ bath.kT * shannonEntropy law ≤ Q := by
  intro out
  have e : (fun b => read (out b)) = fun _ => read target := by
    funext b
    simp [out,control_hit B v u target hit ref b _ (correct b)]
  have inj : Function.Injective words := Function.LeftInverse.injective
    (show Function.LeftInverse (polarityVote ref) words from correct)
  have both : Function.Injective (fun b => (words b,read target)) :=
    fun _ _ h => inj (congrArg Prod.fst h)
  rw [e,RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective both,
    pushDist_const,shannonEntropy_pointMass,sub_zero]


theorem polarity_feedback (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n) :
    let a := clockRate B g
    let F := Conformal.Affine.symmetric a
    let G := Conformal.linear a
    let Y := currents B G g
    ∃ Z v i, LoadRun B Z g ∧ LoadRun B Y g ∧
      (∀ k, k ≠ 0 → currentLoad B Z k 0 = g ∧ currentLoad B Y k 0 = g) ∧
      ¬ (HasClock F ∨ HasClock (Conformal.Affine.reverse F)) ∧ HasClock G ∧
      loadLambda B Z g = -3 * a^2 ∧ loadLambda B Y g = 0 ∧
      (∀ (start : Fin n → LadderState ℕ) depth size shots s t,
        loadCounts start B Z g depth size shots s t =
        loadCounts start B (reversedCurrent Z) g depth size shots s t) ∧
      ∀ {m : ℕ} (times : Fin m → ℝ) b (w : Bits m),
        2 * (Finset.univ.filter (fun j =>
          w j ≠ polarityWord B Z g i 1 times b j)).card < m →
        polarityControl B v (decide (0 < Z i 1 0)) (w,orientColumns b (frameStart Z)) =
          (w,frameStart Y) := by
  intro a F G Y
  have p := mul_pos (mul_pos pos (Conformal.Collective.temperature_pos (modes B))) active
  have sq : a^2 = g * (modes B).temperature * power B := Real.sq_sqrt p.le
  have law : Solves G a := by intro t; simp [G,Conformal.first,Conformal.second]
  have run := flow_realization B G g pos active shape fun t => (law t).trans sq
  obtain ⟨Z,v,old,new,load,hit,_,no,yes⟩ := boundary_exchange B G g Y run pos active many
  have silent : visibleCurrent B Z 1 1 0 = 0 := (load 1 (by decide)).1 1
  have start := frame_load B Z g pos F (by simp [F,Conformal.Affine.symmetric]) old
  have init : G.1 0 = 0 := by simp [G,Conformal.linear]
  have nz : ∃ i, Z i 1 0 ≠ 0 := by
    by_contra! h
    have l := (load 1 (by decide)).2.1
    simp [currentLoad,h] at l
    exact pos.ne l
  obtain ⟨i,hi⟩ := nz
  have e : visibleCurrent B Y 1 1 0 = -a :=
    (initial_projection B G g Y new init (by decide : (1 : Fin 4) ≠ 0)).trans
      (congrArg Neg.neg (Conformal.first a 0))
  refine ⟨Z,v,i,start,frame_load B Y g pos G init new,fun k h => (load k h).2,no,yes,?_,?_,?_,?_⟩
  · rw [loadLambda,silent,sq]; ring
  · rw [loadLambda,e,neg_sq,sq]; ring
  · have same := (drive_projection B Z g pos active shape start
      (load_reverse B Z g pos shape start)).mpr (by
        simp only [visibleCurrent,reversedCurrent,neg_zero,mul_neg,Finset.sum_neg_distrib]
        unfold visibleCurrent at silent
        rw [silent,neg_zero])
    intro initial depth size shots s t
    rw [loadCounts,loadCounts,same]
  intro m times b w few
  exact control_hit B v _ _ hit _ b w
    (polarity_majority B Z g pos active shape start silent hi times b w few)


def reserveOffset (c Λ L : ℝ) :=
  (Λ + 3 * ((modes B).temperature * power B) * L) /
    couplingConstant (modes B).ħ (loadDensity B g c)

theorem reserve_field (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (f : Profile) (ev : FrameFlow B f g y) (init : f.1 0 = 0) (Λ z : ℝ) :
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    (∀ x, einsteinL f Λ x = α • (gateStress B f c x + z • minkowskiMatrix 4)) ↔
      z = reserveOffset B g c Λ (hiddenLoad B f g y 1 + g - currentLoad B y 1 0) := by
  intro α
  have temp := Conformal.Collective.temperature_pos (modes B)
  have he : 0 < loadDensity B g c := by unfold loadDensity; positivity
  have hp := mul_pos temp active
  have ha : 0 < α := div_pos (by positivity) (mul_pos (modes B).hp he)
  have sq : ContactGeometry.rate B (loadDensity B g c) c ^ 2 =
      g * (modes B).temperature * power B := by
    apply mul_left_cancel₀ (show 2*loadDensity B g c*c ≠ 0 by positivity)
    rw [ContactGeometry.square B he hc]
    unfold loadDensity
    field_simp
  have ode : Solves f (ContactGeometry.rate B (loadDensity B g c) c) := by
    intro t
    rw [sq,(frame_shape B f g y ev pos).2]
  have field := (metric_shift f (gateStress B f c) _ α z).mpr
    (profile_identity B f g y ev pos init he hc ode)
  rw [sq] at field
  have eq : (∀ x, einsteinL f Λ x = α • (gateStress B f c x + z • minkowskiMatrix 4)) ↔
      Λ = 3 * (f.d1.1 0 ^ 2 - g * (modes B).temperature * power B) + α*z := by
    constructor
    · intro h
      have e := (h 0).trans (field 0).symm
      rw [einsteinL,einsteinL,add_right_inj] at e
      have q := congrArg (fun A : FrameTensor => A 0 0) e
      simp [minkowskiMatrix] at q
      linarith
    intro h
    rw [h]
    exact field
  rw [eq,reserveOffset,eq_div_iff ha.ne',load_split B f g y ev pos active (by decide : (1 : Fin 4) ≠ 0)]
  simp only [velocity,wave,init,neg_zero,Real.exp_zero,mul_one,neg_sq]
  have cancel := mul_div_cancel₀ (f.d1.1 0 ^ 2) hp.ne'
  unfold α at *
  constructor <;> intro h <;> linarith

theorem reserve_range (pos : 0 < g) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n)
    (L : ℝ) (allowed : L ∈ Set.Icc 0 g) :
    ∃ (f : Profile), ∃ Y, FrameFlow B f g Y ∧ f.1 0 = 0 ∧
      currentLoad B Y 1 0 = g ∧ hiddenLoad B f g Y 1 = L := by
  obtain ⟨lo,hi⟩ := allowed
  have hp := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  have p := mul_pos pos hp
  have ha : 0 < clockRate B g := Real.sqrt_pos.mpr (by rwa [mul_assoc])
  have sq : clockRate B g ^ 2 = g * ((modes B).temperature * power B) := by
    rw [clockRate,mul_assoc,Real.sq_sqrt p.le]
  let j := Real.sqrt ((g-L) * ((modes B).temperature * power B))
  have jsq : j^2 = (g-L) * ((modes B).temperature * power B) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hi) hp.le)
  have bound : |j| ≤ clockRate B g := by
    rw [abs_of_nonneg (show 0 ≤ j from Real.sqrt_nonneg _)]
    nlinarith [mul_nonneg lo hp.le]
  obtain ⟨f,init,ode,slope⟩ := Conformal.InitialData.profile_exists ha bound
  have ev := flow_realization B f g pos active shape fun t => by
    rw [ode,sq,mul_assoc]
  obtain ⟨Y,flow,h⟩ := arbitrary_hidden B f g _ ev pos active many lo
  refine ⟨f,Y,flow,init,?_,h 1⟩
  rw [load_split B f g Y flow pos active (by decide : (1 : Fin 4) ≠ 0),h]
  simp [velocity,wave,init,slope,jsq,mul_div_cancel_right₀ _ hp.ne']


theorem reserve_unique (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (many : 3 < n) (Λ : ℝ) (Z : ℝ → ℝ) :
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    (∀ (f : Profile) Y, FrameFlow B f g Y → f.1 0 = 0 → currentLoad B Y 1 0 = g →
      ∀ x, einsteinL f Λ x = α • (gateStress B f c x +
        Z (hiddenLoad B f g Y 1) • minkowskiMatrix 4)) ↔
    Set.EqOn Z (reserveOffset B g c Λ) (Set.Icc 0 g) := by
  intro α
  constructor
  · intro h L mem
    obtain ⟨f,Y,ev,init,level,hid⟩ := reserve_range B g pos active shape many L mem
    have e := (reserve_field B Y g pos active hc f ev init Λ _).mp (h f Y ev init level)
    rwa [level,add_sub_cancel_right,hid] at e
  intro h f Y ev init level
  apply (reserve_field B Y g pos active hc f ev init Λ _).mpr
  rw [level,add_sub_cancel_right]
  apply h
  constructor
  · exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
      (Conformal.Collective.energy_pos (modes B) i).le
  rw [load_split B f g Y ev pos active (by decide : (1 : Fin 4) ≠ 0)] at level
  apply le_trans _ level.le
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
    (mul_pos (Conformal.Collective.temperature_pos (modes B)) active).le)


theorem reserve_balance (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (f : Profile) (ev : FrameFlow B f g y) (init : f.1 0 = 0) (Λ : ℝ) :
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    (∀ x, einsteinL f Λ x = α • (gateStress B f c x +
      reserveOffset B g c Λ (hiddenLoad B f g y 1) • minkowskiMatrix 4)) ↔
      currentLoad B y 1 0 = g := by
  intro α
  have temp := Conformal.Collective.temperature_pos (modes B)
  have he : 0 < loadDensity B g c := by unfold loadDensity; positivity
  have ha : 0 < α := div_pos (by positivity) (mul_pos (modes B).hp he)
  have slope := mul_pos (by norm_num : (0 : ℝ) < 3) (mul_pos temp active)
  refine Iff.trans (reserve_field B y g pos active hc f ev init Λ _) ?_
  rw [reserveOffset,reserveOffset,
    div_left_inj₀ ha.ne',add_right_inj,mul_right_inj' slope.ne']
  constructor <;> intro h <;> linarith


theorem exchange_components (f : Profile) {a : ℝ} {h : ℝ → ℝ}
    (he : 0 < η) (hc : 0 < c) (shape : form B = power B • spatialFrame)
    (law : ExchangeLaw f a h) (scale : a = ContactGeometry.rate B η c)
    (Λ z p : ℝ) (x : Vec 4) :
    (einsteinL f Λ x = couplingConstant (modes B).ħ η • gateStress B f c x +
      (z • minkowskiMatrix 4 + p • spatialFrame)) ↔
    z = Λ - 3 * exchangeBalance f a h (x 0) + 3 * h (x 0)^2 ∧
      p = exchangeFlux f a h (x 0) := by
  let D := Λ - 3 * exchangeBalance f a h (x 0)
  have changeΛ : einsteinL f Λ x =
      einsteinL f (3 * exchangeBalance f a h 0) x + D • minkowskiMatrix 4 := by
    unfold D
    rw [exchange_conserved f law (x 0),einsteinL,einsteinL,add_assoc,← add_smul]
    ring_nf
  rw [changeΛ,exchange_field B f he hc shape law scale,add_assoc,add_right_inj]
  unfold exchangeStress spatialFrame
  constructor
  · intro eq
    have d := congrArg (fun A : FrameTensor => A 0 0) eq
    have s := congrArg (fun A : FrameTensor => A 1 1) eq
    simp [minkowskiMatrix,e00,ConformalFRW.δ,D] at d s
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,D]
  ring

theorem exchange_needs_pressure (f : Profile) {a : ℝ} {h : ℝ → ℝ}
    (he : 0 < η) (hc : 0 < c) (shape : form B = power B • spatialFrame)
    (law : ExchangeLaw f a h) (scale : a = ContactGeometry.rate B η c)
    (ha : a ≠ 0) :
    ∃ x : Vec 4, ∀ Λ z : ℝ, einsteinL f Λ x ≠
      couplingConstant (modes B).ħ η • gateStress B f c x + z • minkowskiMatrix 4 := by
  obtain ⟨t,e⟩ := exchange_turn f law ha
  have hn : h t ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact (sq_pos_of_ne_zero ha).not_ge e
  refine ⟨fun _ => t,?_⟩
  intro Λ z eq
  have p := ((exchange_components B f he hc shape law scale Λ z 0 (fun _ => t)).mp
    (by simpa using eq)).2
  have w : wave f t ≠ 0 := (Real.exp_pos _).ne'
  exact (show exchangeFlux f a h t ≠ 0 by
    unfold exchangeFlux
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero _ w)) hn) p.symm


def liveReserve (f : Profile) (u : Fin n → ℝ) (t : ℝ) :=
  hiddenRead B y u t ^ 2 / responseScale B + g * wave f t ^ 2 - currentLoad B y 1 t

theorem live_offset (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (f : Profile) {a : ℝ}
    (scale : a = ContactGeometry.rate B (loadDensity B g c) c)
    {u : Fin n → ℝ} (unit : unitHidden B u) {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (Λ t : ℝ) :
    let Y := liftExchange B f u h
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    α * reserveOffset B g c Λ (liveReserve B Y g f u t) =
      Λ - 3 * exchangeBalance f a h t + 3 * h t ^ 2 := by
  intro Y α
  have temp := Conformal.Collective.temperature_pos (modes B)
  have he : 0 < loadDensity B g c := by unfold loadDensity; positivity
  have ha : 0 < α := div_pos (by positivity) (mul_pos (modes B).hp he)
  have hp : 0 < responseScale B := mul_pos temp active
  have sq : a^2 = g * responseScale B := by
    rw [scale,responseScale,← mul_assoc]
    apply mul_left_cancel₀ (show 2*loadDensity B g c*c ≠ 0 by positivity)
    rw [ContactGeometry.square B he hc]
    unfold loadDensity
    field_simp
  have load : responseScale B * currentLoad B Y 1 t = velocity f t ^ 2 + h t ^ 2 :=
    lift_load B f active shape unit h (by decide : (1 : Fin 4) ≠ 0) t
  have read : hiddenRead B Y u = h := (lift_law B f active shape unit law).2
  rw [reserveOffset,mul_div_cancel₀ _ ha.ne',liveReserve,read,exchangeBalance,sq]
  change Λ + 3 * responseScale B * _ = _
  linear_combination 3 * mul_div_cancel₀ (h t ^ 2) hp.ne' - 3 * load

theorem live_field (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (f : Profile) {a : ℝ}
    (scale : a = ContactGeometry.rate B (loadDensity B g c) c)
    {u : Fin n → ℝ} (unit : unitHidden B u) {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (Λ p : ℝ) (x : Vec 4) :
    let Y := liftExchange B f u h
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    (einsteinL f Λ x = α • gateStress B f c x +
      ((α * reserveOffset B g c Λ (liveReserve B Y g f u (x 0))) • minkowskiMatrix 4 +
        p • spatialFrame)) ↔ p = exchangeFlux f a (hiddenRead B Y u) (x 0) := by
  intro Y α
  have temp := Conformal.Collective.temperature_pos (modes B)
  have he : 0 < loadDensity B g c := by unfold loadDensity; positivity
  have read : hiddenRead B Y u = h := (lift_law B f active shape unit law).2
  rw [exchange_components B f he hc shape law scale,read]
  exact and_iff_right (live_offset B g pos active hc shape f scale unit law Λ (x 0))


def currentPressure (f : Profile) (a t : ℝ) :=
  2 * wave f t * (deriv (visibleCurrent B y 1 1) t - a^2 * wave f t)

theorem pressure_read (active : 0 < power B) (shape : form B = power B • spatialFrame)
    (f : Profile) {a : ℝ} {u : Fin n → ℝ} (unit : unitHidden B u)
    (run : ArrayExchange B f y a u) (t : ℝ) :
    currentPressure B y f a t = exchangeFlux f a (hiddenRead B y u) t := by
  have one : spatialFrame 1 1 = 1 := by norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ]
  have proj : visibleCurrent B y 1 1 = velocity f := by
    funext s
    have e := (run.1 1 1 s).unique ((wave_deriv f s).mul_const (spatialFrame 1 1))
    rwa [one,mul_one] at e
  have law := array_reduction B f y active shape unit run
  rw [currentPressure,proj,(law.1 t).deriv,exchangeFlux]
  ring

theorem current_exchange_field (pos : 0 < g) (active : 0 < power B) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (f : Profile) {a : ℝ}
    (scale : a = ContactGeometry.rate B (loadDensity B g c) c)
    {u : Fin n → ℝ} (unit : unitHidden B u) {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (Λ : ℝ) (x : Vec 4) :
    let Y := liftExchange B f u h
    let α := couplingConstant (modes B).ħ (loadDensity B g c)
    einsteinL f Λ x = α • gateStress B f c x +
      ((α * reserveOffset B g c Λ (liveReserve B Y g f u (x 0))) • minkowskiMatrix 4 +
        currentPressure B Y f a (x 0) • spatialFrame) := by
  intro Y α
  apply (live_field B g pos active hc shape f scale unit law Λ _ x).mpr
  exact pressure_read B Y active shape f unit (lift_law B f active shape unit law).1 (x 0)


section HistoryTest
variable {L : ℝ → ℝ} {a s t : ℝ} (seed : Fin n → ℝ) {steps : ℝ → ℕ}

def historyFit (L : ℝ → ℝ) (s t : ℝ) :=
  0 < readSquare B L s t ∧
  ∀ r, readAccel B L r + 2 * readSquare B L s t * readWave B L r ^ 2 =
    readAccel B L s + 2 * readSquare B L s t * readWave B L s ^ 2

theorem fit_required (active : 0 < power B) (f : Profile) {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (ha : 0 < a)
    (eq : ∀ r, L r = wave f r ^ 2 * power B) (change : L s ≠ L t) :
    historyFit B L s t := by
  have recov := history_wave B f active eq
  unfold historyFit
  rw [history_square B f active law eq change]
  refine ⟨sq_pos_of_pos ha,fun r => ?_⟩
  rw [history_accel B f law recov,history_accel B f law recov,recov]
  linear_combination -2*a * (exchange_offset f law r - exchange_offset f law s)

theorem fit_dynamics (f : Profile) (recov : readWave B L = wave f)
    (fit : historyFit B L s t) :
    let r := Real.sqrt (readSquare B L s t)
    ExchangeLaw f r (readMode B L r) := by
  intro r
  have hr : 0 < r := Real.sqrt_pos.mpr fit.1
  have sq : r ^ 2 = readSquare B L s t := Real.sq_sqrt fit.1.le
  have mode (z : ℝ) : 2*r*readMode B L r z = r^2 - readAccel B L z :=
    mul_div_cancel₀ _ (by positivity)
  have fixed : readMode B L r = fun z =>
      (readMode B L r s - r * wave f s ^ 2) + r * wave f z ^ 2 := by
    funext z
    have e := fit.2 z
    rw [recov,← sq] at e
    apply mul_left_cancel₀ (show 2*r ≠ 0 by positivity)
    linear_combination mode z - mode s - e
  constructor
  · intro z
    have d : deriv (wave f) = velocity f := funext fun v => (wave_deriv f v).deriv
    have e := mode z
    rw [readAccel,recov,d,(velocity_deriv f z).deriv] at e
    have w : wave f z ≠ 0 := (Real.exp_pos _).ne'
    have h := (div_eq_iff w).mp (show acceleration f z / wave f z =
        r^2 - 2*r*readMode B L r z by linarith)
    apply (velocity_deriv f z).congr_deriv
    rw [h]
    ring
  intro z
  rw [fixed]
  convert (((wave_deriv f z).pow 2).const_mul r).const_add
    (readMode B L r s - r * wave f s ^ 2) using 1
  ring

theorem fit_profile (active : 0 < power B) (positive : ∀ r, 0 < L r)
    (smooth : ContDiff ℝ ∞ L) :
    ∃ f : Profile, ∀ r, L r = wave f r ^ 2 * power B := by
  have p (r : ℝ) := div_pos (positive r) active
  have reg : ContDiff ℝ ∞ (readWave B L) :=
    (smooth.div_const (power B)).sqrt fun r => (p r).ne'
  have nz (r : ℝ) : 0 < readWave B L r := Real.sqrt_pos.mpr (p r)
  let f : Profile := ⟨fun r => -Real.log (readWave B L r),
    (reg.log fun r => (nz r).ne').neg⟩
  refine ⟨f,fun r => ?_⟩
  have e : wave f r = readWave B L r := by simp [wave,f,Real.exp_log (nz r)]
  rw [e,readWave,Real.sq_sqrt (p r).le,div_mul_cancel₀ _ active.ne']


theorem fit_array (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n)
    (positive : ∀ r, 0 < L r) (smooth : ContDiff ℝ ∞ L) (change : L s ≠ L t) :
    historyFit B L s t ↔
      ∃ (f : Profile) (a : ℝ) (u : Fin n → ℝ) (Y : Fin n → Fin 4 → ℝ → ℝ),
        0 < a ∧ unitHidden B u ∧ ArrayExchange B f Y a u ∧
        GateHistory B initial seed f steps depth L := by
  constructor
  · intro fit
    obtain ⟨f,eq⟩ := fit_profile B active positive smooth
    have law := fit_dynamics B f (history_wave B f active eq) fit
    let b := clockRate B 1
    have p := mul_pos (mul_pos (one_pos : (0:ℝ) < 1)
      (Conformal.Collective.temperature_pos (modes B))) active
    have ode : Solves (Conformal.linear b) b := by
      intro r
      simp [Conformal.first,Conformal.second]
    have ev := flow_realization B (Conformal.linear b) 1 one_pos active shape
      fun r => (ode r).trans (Real.sq_sqrt p.le)
    obtain ⟨u,unit⟩ := unit_exists B _ 1 _ ev one_pos active many
    exact ⟨f,_,u,_,Real.sqrt_pos.mpr fit.1,unit,(lift_law B f active shape unit law).1,
      (history_iff B initial seed f long deep).mpr eq⟩
  rintro ⟨f,a,u,Y,ha,unit,run,obs⟩
  exact fit_required B active f (array_reduction B f Y active shape unit run) ha
    ((history_iff B initial seed f long deep).mp obs) change

theorem fit_field (long : Tendsto steps (𝓝[≠] 0) atTop)
    (deep : Tendsto depth (𝓝[≠] 0) atTop) (active : 0 < power B)
    (shape : form B = power B • spatialFrame) (many : 3 < n) (hc : 0 < c)
    (positive : ∀ r, 0 < L r) (smooth : ContDiff ℝ ∞ L) (change : L s ≠ L t)
    (fit : historyFit B L s t) :
    let a := Real.sqrt (readSquare B L s t)
    ∃ f : Profile, wave f = readWave B L ∧ GateHistory B initial seed f steps depth L ∧
      HasClock f ∧ HasClock (Conformal.Affine.reverse f) ∧
      ∀ x, einsteinL f (readLambda B L s t) x =
        couplingConstant (modes B).ħ (readEta B L s t c) • gateStress B f c x +
          exchangeStress f a (readMode B L a) x := by
  obtain ⟨f,a,u,Y,ha,unit,run,obs⟩ :=
    (fit_array initial B seed long deep active shape many positive smooth change).mp fit
  have clocks := array_clocks B f Y active shape unit run ha.ne'
  exact ⟨f,(history_wave B f active ((history_iff B initial seed f long deep).mp obs)).symm,
    obs,clocks.1,clocks.2,
    history_prediction B initial seed f Y long deep hc ha active shape unit run obs change⟩

theorem fit_excludes_free (active : 0 < power B) (f : Profile) (free : Solves f a)
    (eq : ∀ r, L r = wave f r ^ 2 * power B) :
    ¬ historyFit B L s t := by
  have recov := history_wave B f active eq
  have d : deriv (wave f) = velocity f := funext fun v => (wave_deriv f v).deriv
  have const (r : ℝ) : readAccel B L r = a^2 := by
    rw [readAccel,recov,d,(velocity_deriv f r).deriv,Conformal.Inference.acceleration,free,
      mul_div_cancel_right₀ _ (show wave f r ≠ 0 from (Real.exp_pos _).ne')]
  intro fit
  have p := fit.1
  simp [readSquare,const] at p


theorem fit_pair (active : 0 < power B) (positive : ∀ r, 0 < L r)
    (smooth : ContDiff ℝ ∞ L) (fit : historyFit B L s t)
    {v w : ℝ} (change : L v ≠ L w) :
    historyFit B L v w ∧ readSquare B L v w = readSquare B L s t ∧
      readLambda B L v w = readLambda B L s t := by
  obtain ⟨f,eq⟩ := fit_profile B active positive smooth
  have recov := history_wave B f active eq
  have law := fit_dynamics B f recov fit
  have ha := Real.sqrt_pos.mpr fit.1
  have diff : L s ≠ L t := by
    intro same
    have p := fit.1
    simp [readSquare,same] at p
  refine ⟨fit_required B active f law ha eq change,?_,?_⟩
  · exact (history_square B f active law eq change).trans (Real.sq_sqrt fit.1.le)
  exact (history_lambda B f active law eq change ha).trans
    (history_lambda B f active law eq diff ha).symm

end HistoryTest


def midpointGap (l m r : ℝ) := m - (l+r)/2

theorem gap_acceleration (f : Profile) (s : ℝ) {d δ : ℝ} (hd : 0 < d) (hp : 0 < δ)
    (gap : δ ≤ midpointGap (wave f (s-d)) (wave f s) (wave f (s+d))) :
    ∃ t ∈ Set.Ioo (s-d) (s+d), Conformal.Inference.acceleration f t < -δ / d^2 := by
  obtain ⟨l,hl,e⟩ := exists_hasDerivAt_eq_slope (wave f) (velocity f)
    (show s-d < s by linarith)
    (fun t _ => (wave_deriv f t).continuousAt.continuousWithinAt) (fun t _ => wave_deriv f t)
  obtain ⟨r,hr,q⟩ := exists_hasDerivAt_eq_slope (wave f) (velocity f)
    (show s < s+d by linarith)
    (fun t _ => (wave_deriv f t).continuousAt.continuousWithinAt) (fun t _ => wave_deriv f t)
  have lr := hl.2.trans hr.1
  obtain ⟨t,ht,v⟩ := exists_hasDerivAt_eq_slope (velocity f) (Conformal.Inference.acceleration f)
    lr (fun z _ => (velocity_deriv f z).continuousAt.continuousWithinAt) (fun z _ => velocity_deriv f z)
  refine ⟨t,⟨hl.1.trans ht.1,ht.2.trans hr.2⟩,?_⟩
  rw [show s-(s-d) = d by ring,eq_div_iff hd.ne'] at e
  rw [show s+d-s = d by ring,eq_div_iff hd.ne'] at q
  unfold midpointGap at gap
  have bound : (velocity f r - velocity f l)*d ≤ -2*δ := by linarith
  rw [v,div_lt_div_iff₀ (sub_pos.mpr lr) (sq_pos_of_pos hd)]
  have span : r-l < 2*d := by linarith [hl.1,hr.2]
  linarith only [mul_le_mul_of_nonneg_right bound hd.le,mul_lt_mul_of_pos_left span hp]

theorem noisy_gap (f : Profile) (s : ℝ) {d δ ε l m r : ℝ} (hd : 0 < d) (hp : 0 < δ)
    (left : |l - wave f (s-d)| ≤ ε) (mid : |m - wave f s| ≤ ε)
    (right : |r - wave f (s+d)| ≤ ε) (gap : δ + 2*ε ≤ midpointGap l m r) :
    ∃ t ∈ Set.Ioo (s-d) (s+d), Conformal.Inference.acceleration f t < -δ / d^2 := by
  apply gap_acceleration f s hd hp
  unfold midpointGap at *
  linarith [(abs_le.mp left).1,(abs_le.mp mid).2,(abs_le.mp right).1]

theorem gap_stress (f : Profile) (s : ℝ) {d δ : ℝ} (hd : 0 < d) (hp : 0 < δ)
    (gap : δ ≤ midpointGap (wave f (s-d)) (wave f s) (wave f (s+d))) (hc : 0 < c) :
    (∀ a, ¬ Solves f a) ∧ ∃ t ∈ Set.Ioo (s-d) (s+d),
      Conformal.area c f (fun _ => t) ray < 0 ∧
      ∀ (a : ℝ) (h : ℝ → ℝ), ExchangeLaw f a h →
        exchangeFlux f a h t < -2 * wave f t * (δ / d^2 + a^2 * wave f t) := by
  obtain ⟨t,ht,e⟩ := gap_acceleration f s hd hp gap
  have w : 0 < wave f t := Real.exp_pos _
  have neg := e.trans (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (sq_pos_of_pos hd))
  unfold Conformal.Inference.acceleration at neg
  have focus := neg_of_mul_neg_left neg w.le
  refine ⟨?_,t,ht,?_,?_⟩
  · intro a law
    rw [law] at focus
    exact (sq_nonneg _).not_gt focus
  · rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) focus) (by norm_num))
  intro a h law
  rw [Conformal.Inference.acceleration,exchange_equation f law,neg_div] at e
  unfold exchangeFlux
  linarith only [mul_lt_mul_of_pos_left e w]


def gapBanks (depth size shots : ℝ → ℕ) (f : Profile) (s d t : ℝ) :=
  let bank := fun z => countBank A initial depth size shots (sectionRay f z) t
  ((bank (s-d)).prod (bank (s+d))).prod (bank s)

set_option synthInstance.maxSize 512 in
theorem gap_counts (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p) (active : 0 < p)
    (f : Profile) (s d : ℝ) :
    inProb (gapBanks A initial depth size shots f s d)
      (fun t w => midpointGap (Real.sqrt (countInfo t w.1.1 / p))
        (Real.sqrt (countInfo t w.2 / p)) (Real.sqrt (countInfo t w.1.2 / p)))
      (midpointGap (wave f (s-d)) (wave f s) (wave f (s+d))) := by
  let bank := fun z => countBank A initial depth size shots (sectionRay f z)
  have read (z : ℝ) : inProb (bank z)
      (fun t w => Real.sqrt (countInfo t w / p)) (wave f z) := by
    have l := level_counts A initial deep many scan f z
    have h := prob_pair l l (fun x _ => Real.sqrt (x / p)) (by fun_prop)
    have e : Real.sqrt (rayLevel p f z / p) = wave f z := by
      rw [rayLevel,mul_div_cancel_right₀ _ active.ne',Real.sqrt_sq (Real.exp_pos _).le]
      rfl
    rwa [e] at h
  let ends := fun t => (bank (s-d) t).prod (bank (s+d) t)
  have l := prob_pull (q := ends) (fun _ w => w.1) (fun _ E => left_event _ _ E) (read (s-d))
  have r := prob_pull (q := ends) (fun _ w => w.2) (fun _ E => right_event _ _ E) (read (s+d))
  have avg := prob_pair l r (fun x y => (x+y)/2) (by fun_prop)
  let law := gapBanks A initial depth size shots f s d
  have a := prob_pull (q := law) (fun _ w => w.1) (fun _ E => left_event _ _ E) avg
  have b := prob_pull (q := law) (fun _ w => w.2) (fun _ E => right_event _ _ E) (read s)
  exact prob_pair b a (fun x y => x-y) (by fun_prop)

theorem gap_decision {Ω : ℝ → Type} [∀ t, Fintype (Ω t)] {law : ∀ t, ProbDist (Ω t)}
    {estimate : ∀ t, Ω t → ℝ} {value cutoff : ℝ}
    (obs : inProb law estimate value) (margin : value ≠ cutoff) :
    Tendsto (fun t => eventMass (law t)
      (fun w => ¬ (cutoff < estimate t w ↔ cutoff < value))) (𝓝[≠] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (obs _ (abs_pos.mpr (sub_ne_zero.mpr margin)))
  · filter_upwards with t
    unfold eventMass
    apply Finset.sum_nonneg
    intro w _
    split
    · exact (law t).nonneg w
    exact le_rfl
  filter_upwards with t
  unfold eventMass
  apply Finset.sum_le_sum
  intro w _
  have bad : ¬ (cutoff < estimate t w ↔ cutoff < value) →
      |value-cutoff| ≤ |estimate t w-value| := by
    intro h
    by_cases q : cutoff < value
    · have e : estimate t w ≤ cutoff := le_of_not_gt fun z => h (iff_of_true z q)
      rw [abs_of_pos (sub_pos.mpr q)]
      linarith [neg_le_abs (estimate t w-value)]
    have e : cutoff < estimate t w := by_contra fun z => h (iff_of_false z q)
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt q))]
    linarith [le_abs_self (estimate t w-value)]
  split_ifs <;> first | exact le_rfl | exact (law t).nonneg w | solve_by_elim


set_option synthInstance.maxSize 512 in
theorem count_gap_test (deep : Tendsto depth (𝓝[≠] 0) atTop) (many : enoughCounts shots)
    (scan : countCone A initial depth size shots p) (active : 0 < p)
    (f : Profile) (s : ℝ) {d δ : ℝ} (hd : 0 < d) (hp : 0 < δ) (hc : 0 < c)
    (margin : midpointGap (wave f (s-d)) (wave f s) (wave f (s+d)) ≠ δ) :
    let flag := δ < midpointGap (wave f (s-d)) (wave f s) (wave f (s+d))
    Tendsto (fun t => eventMass (gapBanks A initial depth size shots f s d t)
      (fun w => ¬ (δ < midpointGap (Real.sqrt (countInfo t w.1.1 / p))
        (Real.sqrt (countInfo t w.2 / p)) (Real.sqrt (countInfo t w.1.2 / p)) ↔ flag)))
      (𝓝[≠] 0) (𝓝 0) ∧
    (flag → (∀ a, ¬ Solves f a) ∧ ∃ t ∈ Set.Ioo (s-d) (s+d),
      Conformal.area c f (fun _ => t) ray < 0 ∧
      ∀ (a : ℝ) (h : ℝ → ℝ), ExchangeLaw f a h →
        exchangeFlux f a h t < -2 * wave f t * (δ / d^2 + a^2 * wave f t)) := by
  intro flag
  exact ⟨gap_decision (gap_counts A initial deep many scan active f s d) margin,
    fun h => gap_stress f s hd hp (le_of_lt h) hc⟩


theorem bounce_gap {a d : ℝ} (ha : a ≠ 0) (hd : 0 < d) :
    let gap := midpointGap (wave (bounce a) (0-d)) (wave (bounce a) 0)
      (wave (bounce a) (0+d))
    gap = 1 - (Real.cosh (a*d))⁻¹ ∧ 0 < gap := by
  have e (z : ℝ) : wave (bounce a) z = (Real.cosh (a*z))⁻¹ := by
    have q : (bounce a).1 z = Real.log (Real.cosh (a*z)) := neg_neg _
    rw [wave,q,Real.exp_neg,Real.exp_log (Real.cosh_pos _)]
  intro gap
  have exactGap : gap = 1 - (Real.cosh (a*d))⁻¹ := by
    simp [gap,midpointGap,e]
  exact ⟨exactGap,exactGap.symm ▸ sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (mul_ne_zero ha hd.ne')))⟩


section FinitePeak
variable {m : ℕ}

def peakScore (l b r : ℝ) := b - max l r

def peakLaw (m : ℕ) (l b r : ProbDist Bool) :=
  ((independentCopies m l).prod (independentCopies m r)).prod (independentCopies m b)

def peakRead (w : (Bits m × Bits m) × Bits m) :=
  peakScore (empiricalTie w.1.1) (empiricalTie w.2) (empiricalTie w.1.2)

theorem event_cover {X : Type} [Fintype X] (law : ProbDist X) (U V W : X → Prop)
    (cover : ∀ x, U x → V x ∨ W x) :
    eventMass law U ≤ eventMass law V + eventMass law W := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hx := law.nonneg x
  by_cases h : U x
  · rcases cover x h with v | w
    · simp only [ite_eq_left h,ite_eq_left v]
      split <;> linarith
    simp only [ite_eq_left h,ite_eq_left w]
    split <;> linarith
  simp only [ite_eq_right h]
  split_ifs <;> linarith

theorem peak_tail (l b r : ProbDist Bool) (hm : 0 < m) {δ : ℝ} (pos : 0 < δ) :
    eventMass (peakLaw m l b r) (fun w =>
      δ ≤ |peakRead w - peakScore (l.prob true) (b.prob true) (r.prob true)|) ≤
      3 / (m * δ^2) := by
  let bad := fun (q : ProbDist Bool) (w : Bits m) => δ/2 ≤ |q.prob true - empiricalTie w|
  let ends := fun w : Bits m × Bits m => bad l w.1 ∨ bad r w.2
  have bound (q : ProbDist Bool) :
      eventMass (independentCopies m q) (bad q) ≤ 1 / (m * δ^2) := by
    have e := tie_tail q hm (half_pos pos) (bad q) (fun _ h => h)
    rwa [show 4*(m:ℝ)*(δ/2)^2 = m*δ^2 by ring] at e
  have h := event_cover ((independentCopies m l).prod (independentCopies m r))
    ends (fun w => bad l w.1) (fun w => bad r w.2) (fun _ e => e)
  rw [left_event,right_event] at h
  refine le_trans (event_cover _ _ (fun w => ends w.1) (fun w => bad b w.2) ?_) ?_
  · rintro ⟨⟨x,z⟩,y⟩ e
    by_contra fail
    simp only [ends,bad,not_or,not_le] at fail
    have v := lt_of_le_of_lt (abs_max_sub_max_le_max (l.prob true) (r.prob true)
      (empiricalTie x) (empiricalTie z)) (max_lt fail.1.1 fail.1.2)
    change δ ≤ |(empiricalTie y - max (empiricalTie x) (empiricalTie z)) -
      (b.prob true - max (l.prob true) (r.prob true))| at e
    apply e.not_gt
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp v).1,(abs_lt.mp v).2,
      (abs_lt.mp fail.2).1,(abs_lt.mp fail.2).2]
  unfold peakLaw
  rw [left_event,right_event]
  refine (add_le_add (h.trans (add_le_add (bound l) (bound r))) (bound b)).trans_eq ?_
  ring

def peakShots (δ risk : ℝ) := ⌈3 / (risk * δ^2)⌉₊

theorem peak_budget (l b r : ProbDist Bool) {δ risk : ℝ} (pos : 0 < δ) (pr : 0 < risk)
    (enough : peakShots δ risk ≤ m) (event : (Bits m × Bits m) × Bits m → Prop)
    (bad : ∀ w, event w → δ ≤ |peakRead w - peakScore (l.prob true) (b.prob true) (r.prob true)|) :
    eventMass (peakLaw m l b r) event ≤ risk := by
  have h : 3 / (risk * δ^2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr enough)
  have pm : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) h
  have hm : 0 < m := by exact_mod_cast pm
  refine le_trans ?_ ((peak_tail l b r hm pos).trans ?_)
  · unfold eventMass
    apply Finset.sum_le_sum
    intro w _
    by_cases e : event w
    · simp [e,bad w e]
    rw [ite_eq_right e]
    split
    · exact ProbDist.nonneg _ _
    exact le_rfl
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith


def probeAt (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (f : Profile) (b s : ℝ) := shotLaw P hq k l (b * wave f s)

theorem probe_order (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) (f : Profile) {b : ℝ} (hb : 0 < b)
    {s t : ℝ} (hs : b * wave f s ≤ Real.pi / 2) (ht : b * wave f t ≤ Real.pi / 2) :
    (probeAt P hq k l f b s).prob true < (probeAt P hq k l f b t).prob true ↔
      wave f s < wave f t := by
  have ps : 0 < b * wave f s := mul_pos hb (Real.exp_pos _)
  have pt : 0 < b * wave f t := mul_pos hb (Real.exp_pos _)
  have sinpos (x : ℝ) (hx : 0 < x) (le : x ≤ Real.pi / 2) :
      0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have sq : Real.sin (b * wave f s) ^ 2 < Real.sin (b * wave f t) ^ 2 ↔
      Real.sin (b * wave f s) < Real.sin (b * wave f t) := by
    constructor <;> intro e <;> nlinarith [sinpos _ ps hs,sinpos _ pt ht]
  rw [probeAt,probeAt,shot_population,shot_population,pop,pop,add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ (by linarith : 0 < 1 - 2*last P hq l),sq,
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [Real.pi_pos],hs⟩
      ⟨by linarith [Real.pi_pos],ht⟩,mul_lt_mul_iff_right₀ hb]

def localTurn (f : Profile) (s d c : ℝ) :=
  (∀ a, ¬ Solves f a) ∧ ∃ t ∈ Set.Ioo (s-d) (s+d),
    Conformal.area c f (fun _ => t) ray < 0 ∧
    ∀ (a : ℝ) (h : ℝ → ℝ), ExchangeLaw f a h → exchangeFlux f a h t < 0

theorem finite_peak_test (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) (f : Profile) {b d δ risk : ℝ} (hb : 0 < b)
    (s : ℝ) (hd : 0 < d) (hc : 0 < c)
    (left : b * wave f (s-d) ≤ Real.pi / 2) (mid : b * wave f s ≤ Real.pi / 2)
    (right : b * wave f (s+d) ≤ Real.pi / 2)
    (pos : 0 < δ) (pr : 0 < risk) (enough : peakShots δ risk ≤ m) :
    let Q := probeAt P hq k l f b
    let gap := peakScore ((Q (s-d)).prob true) ((Q s).prob true) ((Q (s+d)).prob true)
    eventMass (peakLaw m (Q (s-d)) (Q s) (Q (s+d))) (fun w =>
      (δ < peakRead w ∧ ¬ localTurn f s d c) ∨ (2*δ ≤ gap ∧ peakRead w ≤ δ)) ≤ risk := by
  intro Q gap
  have sound (h : 0 < gap) : localTurn f s d c := by
    have peak := max_lt_iff.mp (sub_pos.mp h)
    have hl := (probe_order P hq k l cold f hb left mid).mp peak.1
    have hr := (probe_order P hq k l cold f hb right mid).mp peak.2
    have pg : 0 < midpointGap (wave f (s-d)) (wave f s) (wave f (s+d)) := by
      unfold midpointGap
      linarith
    obtain ⟨no,t,ht,area,flux⟩ := gap_stress f s hd pg le_rfl hc
    refine ⟨no,t,ht,area,fun a h law => (flux a h law).trans ?_⟩
    have w : 0 < wave f t := Real.exp_pos _
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  apply peak_budget _ _ _ pos pr enough
  intro w e
  change δ ≤ |peakRead w - gap|
  rcases e with ⟨hit,no⟩ | ⟨large,miss⟩
  · have ng := le_of_not_gt (mt sound no)
    linarith [le_abs_self (peakRead w - gap)]
  linarith [neg_le_abs (peakRead w - gap)]


theorem bounce_population (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a b d : ℝ} (ha : a ≠ 0) (hd : 0 < d)
    (hb : 0 < b) (small : b ≤ Real.pi / 2) :
    let Q := probeAt P hq k l (bounce a) b
    let gap := peakScore ((Q (0-d)).prob true) ((Q 0).prob true) ((Q (0+d)).prob true)
    gap = (1-2*last P hq l) * (Real.sin b ^ 2 - Real.sin (b / Real.cosh (a*d)) ^ 2) ∧
      0 < gap := by
  intro Q gap
  have e (z : ℝ) : wave (bounce a) z = (Real.cosh (a*z))⁻¹ := by
    have q : (bounce a).1 z = Real.log (Real.cosh (a*z)) := neg_neg _
    rw [wave,q,Real.exp_neg,Real.exp_log (Real.cosh_pos _)]
  have z : wave (bounce a) 0 = 1 := by simp [e]
  have lt : wave (bounce a) d < wave (bounce a) 0 := by
    rw [z,e]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (mul_ne_zero ha hd.ne'))
  have mid : b * wave (bounce a) 0 ≤ Real.pi / 2 := by rwa [z,mul_one]
  have far := (mul_lt_mul_of_pos_left lt hb).le.trans mid
  have eq : Q (0-d) = Q d := by simp [Q,probeAt,e]
  unfold gap peakScore
  rw [eq,zero_add,max_self]
  refine ⟨?_,sub_pos.mpr ((probe_order P hq k l cold _ hb far mid).mpr lt)⟩
  unfold Q probeAt
  rw [shot_population,shot_population,z,mul_one,e,← div_eq_mul_inv,pop,pop]
  ring


def windowDrive (A d : ℝ) := Real.pi / (4 * Real.cosh (A*d))

theorem window_positive (A d : ℝ) : 0 < windowDrive A d :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _))

theorem window_small (A d : ℝ) : windowDrive A d ≤ Real.pi / 2 := by
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  linarith [Real.one_le_cosh (A*d)]

theorem free_pair (f : Profile) {a : ℝ} (ha : 0 < a) (free : Solves f a)
    (init : f.1 0 = 0) (d : ℝ) :
    wave f (0-d) + wave f (0+d) = 2 * Real.cosh (a*d) := by
  have l := Conformal.Affine.shape f free init (-d)
  rw [mul_neg,neg_neg] at l
  rw [zero_sub,zero_add,wave,wave,Real.cosh_eq]
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination l + Conformal.Affine.shape f free init d

theorem free_window (f : Profile) {a A d : ℝ} (ha : 0 < a) (cap : a ≤ A)
    (hd : 0 < d) (free : Solves f a) (init : f.1 0 = 0) :
    let b := windowDrive A d
    b * wave f (0-d) ≤ Real.pi/2 ∧ b * wave f 0 ≤ Real.pi/2 ∧
      b * wave f (0+d) ≤ Real.pi/2 := by
  intro b
  have z : wave f 0 = 1 := by simp [wave,init]
  have p := mul_pos ha hd
  have q := p.le.trans (mul_le_mul_of_nonneg_right cap hd.le)
  have e := Real.cosh_strictMonoOn.monotoneOn p.le q (mul_le_mul_of_nonneg_right cap hd.le)
  have bound : b * (wave f (0-d) + wave f (0+d)) ≤ Real.pi/2 := by
    rw [free_pair f ha free init]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
      (by norm_num : (0:ℝ) ≤ 2)) (window_positive A d).le)
    unfold windowDrive
    have nz := Real.cosh_pos (A*d)
    field_simp
    norm_num
  have pos : 0 < b := window_positive A d
  rw [mul_add] at bound
  rw [z,mul_one]
  have pl : 0 < wave f (0-d) := Real.exp_pos _
  have pr : 0 < wave f (0+d) := Real.exp_pos _
  exact ⟨by linarith [mul_pos pos pr],window_small A d,by linarith [mul_pos pos pl]⟩

theorem thermal_ready (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (lt : q < 1) :
    ∀ᶠ l in atTop, last P hq l < 1/2 := by
  apply (ContactField.prepared P hq lt).eventually (gt_mem_nhds _)
  rw [Response.excited,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem geometric_ready {q : ℝ} (hq : 0 < q) (lt : q < 1) :
    last (geom q hq.le lt) hq 0 = Response.excited q := by
  rw [last_eq,fraction,PairBalance.Supply.starts]
  change (1 - (1-q)*q^0) / (1+q) = q / (1+q)
  ring


def windowLaw (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ) (A d : ℝ) (f : Profile) :=
  let Q := probeAt P hq k l f (windowDrive A d)
  peakLaw m (Q (0-d)) (Q 0) (Q (0+d))

theorem window_alarm (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a A d δ risk : ℝ} (ha : 0 < a) (cap : a ≤ A)
    (hd : 0 < d) (pos : 0 < δ) (pr : 0 < risk) (enough : peakShots δ risk ≤ m)
    (f : Profile) (free : Solves f a) (init : f.1 0 = 0) :
    eventMass (windowLaw P hq k l m A d f) (fun w => δ < peakRead w) ≤ risk := by
  obtain ⟨left,mid,right⟩ := free_window f ha cap hd free init
  have bound := finite_peak_test P hq k l cold f (window_positive A d) 0 hd
    (by norm_num : (0:ℝ) < 1) left mid right pos pr enough
  have no : ¬ localTurn f 0 d 1 := fun h => h.1 a free
  refine le_trans ?_ bound
  unfold eventMass
  apply Finset.sum_le_sum
  intro w _
  by_cases hit : δ < peakRead w
  · simp [hit,no,windowLaw]
  rw [ite_eq_right hit]
  split
  · exact ProbDist.nonneg _ _
  exact le_rfl


def designGap (p A a d : ℝ) :=
  let b := windowDrive A d
  (1-2*p) * (Real.sin b ^ 2 - Real.sin (b / Real.cosh (a*d)) ^ 2)

theorem design_mono {p A a r d : ℝ} (cold : p < 1/2) (ha : 0 < a) (le : a ≤ r)
    (hd : 0 < d) : designGap p A a d ≤ designGap p A r d := by
  let b := windowDrive A d
  have hb : 0 < b := window_positive A d
  have e := mul_pos ha hd
  have h := mul_le_mul_of_nonneg_right le hd.le
  have cmp := Real.cosh_strictMonoOn.monotoneOn e.le (e.le.trans h) h
  have lo : 0 < b / Real.cosh (r*d) := div_pos hb (Real.cosh_pos _)
  have ord := div_le_div_of_nonneg_left hb.le (Real.cosh_pos _) cmp
  have hi : b / Real.cosh (a*d) ≤ Real.pi / 2 :=
    (div_le_self hb.le (Real.one_le_cosh _)).trans (window_small A d)
  have ord' := Real.strictMonoOn_sin.monotoneOn
    (show b / Real.cosh (r*d) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],ord.trans hi⟩)
    ⟨by linarith [Real.pi_pos],hi⟩ ord
  have nn := Real.sin_nonneg_of_nonneg_of_le_pi lo.le ((ord.trans hi).trans (by linarith [Real.pi_pos]))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ nn ord' 2) _)
    (by linarith : 0 ≤ 1-2*p)

theorem window_test (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) (A : ℝ) {a d risk : ℝ}
    (ha : 0 < a) (hd : 0 < d) (pr : 0 < risk) :
    let δ := designGap (last P hq l) A a d / 2
    0 < δ ∧ ∀ m, peakShots δ risk ≤ m →
      (∀ (f : Profile) (r : ℝ), 0 < r → r ≤ A → Solves f r → f.1 0 = 0 →
        eventMass (windowLaw P hq k l m A d f) (fun w => δ < peakRead w) ≤ risk) ∧
      ∀ r, a ≤ r →
        eventMass (windowLaw P hq k l m A d (bounce r)) (fun w => peakRead w ≤ δ) ≤ risk := by
  intro δ
  have score (r : ℝ) (hr : 0 < r) := bounce_population P hq k l cold hr.ne' hd
    (window_positive A d) (window_small A d)
  have pos : 0 < δ := half_pos (lt_of_lt_of_eq (score a ha).2 (score a ha).1)
  refine ⟨pos,fun m enough => ⟨?_,?_⟩⟩
  · intro f r hr cap free init
    exact window_alarm P hq k l cold hr cap hd pos pr enough f free init
  intro r le
  have h := score r (ha.trans_le le)
  unfold windowLaw
  dsimp only
  apply peak_budget _ _ _ pos pr enough
  intro w miss
  rw [h.1]
  change peakRead w ≤ δ at miss
  change δ ≤ |peakRead w - designGap (last P hq l) A r d|
  have cmp := design_mono (A := A) cold ha le hd
  unfold δ at *
  linarith only [cmp,miss,neg_le_abs (peakRead w - designGap (last P hq l) A r d)]


theorem thermal_window {q : ℝ} (hq : 0 < q) (lt : q < 1) (k : ℕ)
    (A : ℝ) {a d risk : ℝ} (ha : 0 < a) (hd : 0 < d) (pr : 0 < risk) :
    let P := geom q hq.le lt
    let δ := designGap (Response.excited q) A a d / 2
    0 < δ ∧ ∀ m, peakShots δ risk ≤ m →
      (∀ (f : Profile) (r : ℝ), 0 < r → r ≤ A → Solves f r → f.1 0 = 0 →
        eventMass (windowLaw P hq k 0 m A d f) (fun w => δ < peakRead w) ≤ risk) ∧
      ∀ r, a ≤ r →
        eventMass (windowLaw P hq k 0 m A d (bounce r)) (fun w => peakRead w ≤ δ) ≤ risk := by
  intro P δ
  have cold : last P hq 0 < 1/2 := by
    rw [geometric_ready hq lt,Response.excited,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have test := window_test P hq k 0 cold A ha hd pr
  rw [geometric_ready hq lt] at test
  exact test


def movedBounce (a u : ℝ) : Profile :=
  ⟨fun z => (bounce a).1 (z-u), (bounce a).2.comp (contDiff_id.sub contDiff_const)⟩

theorem moved_wave (a u z : ℝ) :
    wave (movedBounce a u) z = (Real.cosh (a*(z-u)))⁻¹ := by
  have e : (movedBounce a u).1 z = Real.log (Real.cosh (a*(z-u))) := neg_neg _
  rw [wave,e,Real.exp_neg,Real.exp_log (Real.cosh_pos _)]

theorem translate_derivative {F : ℝ → ℝ} {v : ℝ} (z u : ℝ)
    (h : HasDerivAt F v (z-u)) : HasDerivAt (fun x => F (x-u)) v z := by
  have t := h.comp z ((hasDerivAt_id' z).sub_const u)
  rw [mul_one] at t
  exact t

theorem moved_law (a u : ℝ) :
    ExchangeLaw (movedBounce a u) a (fun z => a * wave (movedBounce a u) z ^ 2) := by
  have waveEq : wave (movedBounce a u) = fun z => wave (bounce a) (z-u) := by
    funext z
    simp only [wave,movedBounce]
  have v : velocity (movedBounce a u) = fun z => velocity (bounce a) (z-u) := by
    funext z
    have d := wave_deriv (movedBounce a u) z
    rw [waveEq] at d
    exact d.unique (translate_derivative z u (wave_deriv (bounce a) (z-u)))
  constructor
  · intro z
    rw [v,waveEq]
    have hz := (bounce_law a).1 (z-u)
    exact translate_derivative (F := velocity (bounce a)) z u hz
  intro z
  convert ((wave_deriv (movedBounce a u) z).pow 2).const_mul a using 1
  ring

theorem moved_order (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a : ℝ} (ha : 0 < a) (A d u s t : ℝ) :
    let Q := probeAt P hq k l (movedBounce a u) (windowDrive A d)
    (Q s).prob true < (Q t).prob true ↔ |t-u| < |s-u| := by
  intro Q
  have safe (x : ℝ) : windowDrive A d * wave (movedBounce a u) x ≤ Real.pi/2 := by
    rw [moved_wave,← div_eq_mul_inv]
    exact (div_le_self (window_positive A d).le (Real.one_le_cosh _)).trans (window_small A d)
  unfold Q
  rw [probe_order P hq k l cold _ (window_positive A d) (safe s) (safe t),
    moved_wave,moved_wave,inv_lt_inv₀ (Real.cosh_pos _) (Real.cosh_pos _),
    Real.cosh_lt_cosh,abs_mul,abs_mul,abs_of_pos ha,mul_lt_mul_iff_right₀ ha]

theorem moved_peak (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (A u : ℝ) :
    let Q := probeAt P hq k l (movedBounce a u) (windowDrive A d)
    (0 < peakScore ((Q (0-d)).prob true) ((Q 0).prob true) ((Q (0+d)).prob true) ↔
      |u| < d/2) ∧
    (((Q (0-d)).prob true < (Q (0+d)).prob true) ↔ 0 < u) ∧
    (((Q (0+d)).prob true < (Q (0-d)).prob true) ↔ u < 0) := by
  intro Q
  have ord (x y : ℝ) : (Q x).prob true < (Q y).prob true ↔ (y-u)^2 < (x-u)^2 :=
    (moved_order P hq k l cold ha A d u x y).trans sq_lt_sq.symm
  rw [peakScore,sub_pos,max_lt_iff,ord,ord,ord,ord,abs_lt]
  have e (x y : ℝ) : x < y ↔ d*x < d*y := (mul_lt_mul_iff_right₀ hd).symm
  rw [e (-(d/2)) u,e u (d/2),e 0 u,e u 0]
  constructor
  · constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  constructor <;> constructor <;> intro h <;> linarith


theorem peak_swap (m : ℕ) (l b r : ProbDist Bool) (E : ℝ → Prop) :
    eventMass (peakLaw m l b r) (fun w => E (peakRead w)) =
    eventMass (peakLaw m r b l) (fun w => E (peakRead w)) := by
  unfold peakLaw
  rw [product_event,product_event]
  simp only [Fintype.sum_prod_type,ProbDist.prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [peakRead,peakScore,max_comm (empiricalTie j) (empiricalTie i),mul_comm]

theorem moved_reverse (a u : ℝ) :
    Conformal.Affine.reverse (movedBounce a u) = movedBounce a (-u) := by
  apply Subtype.ext
  funext t
  simp only [Conformal.Affine.reverse,movedBounce,bounce,Conformal.Affine.symmetric,neg_neg]
  rw [show a*(-t-u) = -(a*(t- -u)) by ring,Real.cosh_neg]

theorem peak_blind (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ)
    (A d : ℝ) (f : Profile) (E : ℝ → Prop) :
    eventMass (windowLaw P hq k l m A d f) (fun w => E (peakRead w)) =
    eventMass (windowLaw P hq k l m A d (Conformal.Affine.reverse f))
      (fun w => E (peakRead w)) := by
  unfold windowLaw
  dsimp only
  rw [peak_swap]
  simp [probeAt,wave,Conformal.Affine.reverse]


def orderedRead (w : (Bits m × Bits m) × Bits m) :=
  empiricalTie w.1.2 - empiricalTie w.1.1

theorem ordered_tail (l b r : ProbDist Bool) (hm : 0 < m) {δ : ℝ} (pos : 0 < δ) :
    eventMass (peakLaw m l b r) (fun w =>
      δ ≤ |orderedRead w - (r.prob true - l.prob true)|) ≤ 2 / (m * δ^2) := by
  let bad := fun (q : ProbDist Bool) (w : Bits m) => δ/2 ≤ |q.prob true - empiricalTie w|
  have bound (q : ProbDist Bool) :
      eventMass (independentCopies m q) (bad q) ≤ 1 / (m * δ^2) := by
    have e := tie_tail q hm (half_pos pos) (bad q) (fun _ h => h)
    rwa [show 4*(m:ℝ)*(δ/2)^2 = m*δ^2 by ring] at e
  unfold peakLaw orderedRead
  rw [left_event _ _ (fun z : Bits m × Bits m => δ ≤ |empiricalTie z.2 - empiricalTie z.1 -
    (r.prob true - l.prob true)|)]
  refine le_trans (event_cover _ _ (fun w => bad l w.1) (fun w => bad r w.2) ?_) ?_
  · intro w e
    by_contra fail
    simp only [bad,not_or,not_le,abs_lt] at fail
    apply e.not_gt
    rw [abs_lt]
    constructor <;> linarith [fail.1.1,fail.1.2,fail.2.1,fail.2.2]
  rw [left_event,right_event]
  refine (add_le_add (bound l) (bound r)).trans_eq ?_
  ring


theorem ordered_center (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (A u : ℝ) (ne : u ≠ 0) (hm : 0 < m) :
    let Q := probeAt P hq k l (movedBounce a u) (windowDrive A d)
    let diff := (Q (0+d)).prob true - (Q (0-d)).prob true
    0 < |diff| ∧ eventMass (windowLaw P hq k l m A d (movedBounce a u))
      (fun w => u * orderedRead w ≤ 0) ≤ 2 / (m * |diff|^2) := by
  intro Q diff
  have cmp := (moved_peak P hq k l cold ha hd A u).2
  have signs : (0 < u ∧ 0 < diff) ∨ (u < 0 ∧ diff < 0) := by
    rcases ne.lt_or_gt with h | h
    · exact Or.inr ⟨h,sub_neg.mpr (cmp.2.mpr h)⟩
    exact Or.inl ⟨h,sub_pos.mpr (cmp.1.mpr h)⟩
  have pos : 0 < |diff| := abs_pos.mpr (by rcases signs with h | h <;> linarith [h.2])
  refine ⟨pos,le_trans ?_ (ordered_tail (Q (0-d)) (Q 0) (Q (0+d)) hm pos)⟩
  unfold eventMass
  apply Finset.sum_le_sum
  intro w _
  by_cases e : u * orderedRead w ≤ 0
  · have err : |diff| ≤ |orderedRead w - diff| := by
      rcases signs with h | h
      · rw [abs_of_pos h.2]
        linarith [nonpos_of_mul_nonpos_right e h.1,neg_le_abs (orderedRead w - diff)]
      rw [abs_of_neg h.2]
      have nn : 0 ≤ orderedRead w := by
        by_contra! hneg
        exact e.not_gt (mul_pos_of_neg_of_neg h.1 hneg)
      linarith [le_abs_self (orderedRead w - diff)]
    rw [ite_eq_left e,ite_eq_left err]
    exact le_rfl
  rw [ite_eq_right e]
  split
  · exact ProbDist.nonneg _ _
  exact le_rfl


abbrev ProbeBatch (m : ℕ) := (Bits m × Bits m) × Bits m

def flipBatch (w : ProbeBatch m) : ProbeBatch m := ((w.1.2,w.1.1),w.2)

def relativeScore (z : ProbeBatch m × ProbeBatch m) :=
  orderedRead z.1 * orderedRead z.2

def flipBoth (z : ProbeBatch m × ProbeBatch m) := (flipBatch z.1,flipBatch z.2)

theorem relative_symmetry (x y : ProbeBatch m) :
    relativeScore (flipBatch x,y) = -relativeScore (x,y) ∧
    relativeScore (flipBoth (x,y)) = relativeScore (x,y) := by
  simp only [relativeScore,orderedRead,flipBoth,flipBatch]
  constructor <;> ring

theorem batch_reversal (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ)
    (A d : ℝ) (f : Profile) (w : ProbeBatch m) :
    (windowLaw P hq k l m A d (Conformal.Affine.reverse f)).prob w =
      (windowLaw P hq k l m A d f).prob (flipBatch w) := by
  simp [windowLaw,peakLaw,ProbDist.prod,probeAt,wave,Conformal.Affine.reverse,flipBatch,
    mul_comm]

theorem relative_reversal (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ)
    (A d : ℝ) (f g : Profile) (E : ProbeBatch m × ProbeBatch m → Prop)
    (sym : ∀ z, E (flipBoth z) ↔ E z) :
    let W := windowLaw P hq k l m A d
    eventMass ((W (Conformal.Affine.reverse f)).prod (W (Conformal.Affine.reverse g))) E =
      eventMass ((W f).prod (W g)) E := by
  intro W
  let e : (ProbeBatch m × ProbeBatch m) ≃ (ProbeBatch m × ProbeBatch m) :=
    ⟨flipBoth,flipBoth,fun _ => rfl,fun _ => rfl⟩
  unfold eventMass
  refine Eq.trans ?_ (Equiv.sum_comp e (fun z => if E z then ((W f).prod (W g)).prob z else 0))
  apply Finset.sum_congr rfl
  intro z _
  change _ = if E (flipBoth z) then ((W f).prod (W g)).prob (flipBoth z) else 0
  rw [sym]
  simp only [W,ProbDist.prod,batch_reversal,flipBoth]

def sideGap (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ) (A d a u : ℝ) :=
  let Q := probeAt P hq k l (movedBounce a u) (windowDrive A d)
  (Q (0+d)).prob true - (Q (0-d)).prob true

theorem relative_error (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (A u v : ℝ) (nu : u ≠ 0) (nv : v ≠ 0) (hm : 0 < m)
    (law : ProbDist (ProbeBatch m × ProbeBatch m))
    (left : ∀ E, eventMass law (fun w => E w.1) =
      eventMass (windowLaw P hq k l m A d (movedBounce a u)) E)
    (right : ∀ E, eventMass law (fun w => E w.2) =
      eventMass (windowLaw P hq k l m A d (movedBounce b v)) E) :
    let gap := sideGap P hq k l A d
    eventMass law (fun z => u*v*relativeScore z ≤ 0) ≤
      2 / (m * |gap a u|^2) + 2 / (m * |gap b v|^2) := by
  intro gap
  refine le_trans (event_cover law _ (fun z => u * orderedRead z.1 ≤ 0)
    (fun z => v * orderedRead z.2 ≤ 0) ?_) ?_
  · intro z bad
    by_contra! h
    apply bad.not_gt
    rw [relativeScore,mul_mul_mul_comm]
    exact mul_pos h.1 h.2
  rw [left (fun x => u * orderedRead x ≤ 0),right (fun y => v * orderedRead y ≤ 0)]
  exact add_le_add (ordered_center P hq k l cold ha hd A u nu hm).2
    (ordered_center P hq k l cold hb hd A v nv hm).2


def orientedBatches (z : Bool × ProbeBatch m × ProbeBatch m) :=
  if z.1 then flipBoth z.2 else z.2

theorem oriented_law (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ)
    (A d : ℝ) (f g : Profile) :
    let W := windowLaw P hq k l m A d
    pushDist (fun z => orientedBatches (true,z)) ((W f).prod (W g)) =
      (W (Conformal.Affine.reverse f)).prod (W (Conformal.Affine.reverse g)) := by
  intro W
  ext z
  have eq (x : ProbeBatch m × ProbeBatch m) : orientedBatches (true,x) = z ↔ x = flipBoth z := by
    change flipBoth x = z ↔ _
    exact ⟨fun h => congrArg flipBoth h,fun h => congrArg flipBoth h⟩
  rw [pushDist_prob,Finset.sum_filter]
  simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,W,ProbDist.prod,
    batch_reversal,flipBoth]

theorem orientation_price {X : Type} [Fintype X] [DecidableEq X]
    (read : ProbeBatch m × ProbeBatch m → X) (sym : ∀ z, read (flipBoth z) = read z)
    (law : ProbDist (ProbeBatch m × ProbeBatch m)) (coin : ProbDist Bool)
    (bath : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (coin.prod law) Prod.fst
      (fun z => read (orientedBatches z)) false Q ↔ bath.kT * shannonEntropy coin ≤ Q := by
  have flat : (fun z : Bool × ProbeBatch m × ProbeBatch m => read (orientedBatches z)) =
      fun z => read z.2 := by
    funext x
    rcases x with ⟨b,z⟩
    cases b
    · rfl
    exact sym z
  have keep : pushDist (fun z => read z.2) (coin.prod law) = pushDist read law := by
    have e : pushDist Prod.snd (coin.prod law) = law := sndDist_prod _ _
    have h := congrArg (pushDist read) e
    rw [pushDist_pushDist] at h
    exact h
  have both : pushDist (fun z => (z.1,read z.2)) (coin.prod law) =
      coin.prod (pushDist read law) := by
    ext ⟨b,x⟩
    simp [pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type,ProbDist.prod,
      Prod.mk.injEq,ite_and,Finset.mul_sum,mul_ite]
  rw [flat,RecordRecovery.clear_given_iff,both,keep,shannonEntropy_prod,add_sub_cancel_right]

def relativeWord (z : ProbeBatch m × ProbeBatch m) := decide (0 < relativeScore z)

theorem relative_price (law : ProbDist (ProbeBatch m × ProbeBatch m)) (coin : ProbDist Bool)
    (bath : ThermalBath) (Q : ℝ) :
    RecordRecovery.ClearGiven bath (coin.prod law) Prod.fst
      (fun z => relativeWord (orientedBatches z)) false Q ↔ bath.kT * shannonEntropy coin ≤ Q := by
  apply orientation_price relativeWord _ law coin bath Q
  rintro ⟨x,y⟩
  unfold relativeWord
  rw [(relative_symmetry x y).2]


def relativeWrite (s : (ProbeBatch m × ProbeBatch m) × Bool) :=
  (s.1,s.2 ^^ relativeWord s.1)

theorem relative_write (m : ℕ) :
    Function.Involutive (relativeWrite (m := m)) ∧
    ∀ z : ProbeBatch m × ProbeBatch m,
      (relativeWrite (flipBoth z,false)).2 = (relativeWrite (z,false)).2 ∧
      (relativeWrite (z,false)).2 = relativeWord z := by
  constructor
  · rintro ⟨z,b⟩
    simp [relativeWrite]
  rintro ⟨x,y⟩
  simp [relativeWrite,relativeWord,(relative_symmetry x y).2]

theorem relative_no_choice (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l m : ℕ)
    (A d : ℝ) (f g : Profile) (choose : ProbeBatch m × ProbeBatch m → Bool)
    (sym : ∀ z, choose (flipBoth z) = choose z) :
    let W := windowLaw P hq k l m A d
    eventMass ((W f).prod (W g)) (fun z => choose z = true) +
    eventMass ((W (Conformal.Affine.reverse f)).prod (W (Conformal.Affine.reverse g)))
      (fun z => choose z = false) = 1 := by
  intro W
  rw [relative_reversal P hq k l m A d f g (fun z => choose z = false)
    (fun z => by rw [sym])]
  unfold eventMass
  rw [← Finset.sum_add_distrib,← ((W f).prod (W g)).sum_eq_one]
  apply Finset.sum_congr rfl
  intro z _
  cases h : choose z <;> simp [h,W]


section DirectionNetwork
variable {V : Type} (edge : V → V → Prop) (anchor : V → Prop)

def directionRecord (x : V → Bool) :=
  ((fun i j => if edge i j then decide (x i = x j) else false),
   (fun i => if anchor i then x i else false))

theorem record_components (x y : V → Bool) :
    directionRecord edge anchor x = directionRecord edge anchor y ↔
      (∀ i j, Relation.EqvGen edge i j → (x i ^^ y i) = (x j ^^ y j)) ∧
      ∀ i, anchor i → x i = y i := by
  constructor
  · intro eq
    constructor
    · intro i j path
      induction path with
      | rel i j e =>
        have r := congrFun (congrFun (congrArg Prod.fst eq) i) j
        simp only [directionRecord,ite_eq_left e] at r
        revert r
        cases x i <;> cases x j <;> cases y i <;> cases y j <;> decide
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    intro i a
    simpa [directionRecord,a] using congrFun (congrArg Prod.snd eq) i
  rintro ⟨same,fixed⟩
  apply Prod.ext
  · funext i j
    by_cases h : edge i j
    · have r := same i j (.rel i j h)
      simp only [directionRecord,ite_eq_left h]
      revert r
      cases x i <;> cases x j <;> cases y i <;> cases y j <;> decide
    simp [directionRecord,h]
  funext i
  by_cases a : anchor i
  · simp [directionRecord,a,fixed i a]
  simp [directionRecord,a]

theorem anchors_iff :
    Function.Injective (directionRecord edge anchor) ↔
      ∀ i, ∃ j, Relation.EqvGen edge i j ∧ anchor j := by
  constructor
  · intro inj i
    by_contra! h
    let x := fun _ : V => false
    let y := fun j => decide (Relation.EqvGen edge i j)
    have eq : directionRecord edge anchor x = directionRecord edge anchor y := by
      apply (record_components edge anchor x y).mpr
      constructor
      · intro j k path
        have e : Relation.EqvGen edge i j ↔ Relation.EqvGen edge i k :=
          ⟨fun p => .trans _ _ _ p path, fun p => .trans _ _ _ p (.symm _ _ path)⟩
        simp [x,y,e]
      intro j a
      have ne : ¬ Relation.EqvGen edge i j := fun p => h j p a
      simp [x,y,ne]
    have e := congrFun (inj eq) i
    simp [x,y,Relation.EqvGen.refl] at e
  intro covers x y eq
  obtain ⟨same,fixed⟩ := (record_components edge anchor x y).mp eq
  funext i
  obtain ⟨j,path,a⟩ := covers i
  have e := same i j path
  rw [fixed j a,Bool.xor_self] at e
  revert e
  cases x i <;> cases y i <;> decide


def sampleRecord (w : V → ProbeBatch m) (x : V → Bool) :=
  ((fun i j => if edge i j then relativeWord (w i,w j) else false),
   (fun i => if anchor i then x i else false))

theorem sample_exact (w : V → ProbeBatch m) (u : V → ℝ)
    (ok : ∀ i, 0 < u i * orderedRead (w i)) :
    let x := fun i => decide (0 < u i)
    sampleRecord edge anchor w x = directionRecord edge anchor x := by
  intro x
  refine Prod.ext ?_ rfl
  funext i j
  by_cases e : edge i j
  · simp only [sampleRecord,directionRecord,ite_eq_left e,relativeWord,relativeScore,x]
    rcases (mul_pos_iff.mp (ok i)) with ⟨p,r⟩ | ⟨p,r⟩ <;>
      rcases (mul_pos_iff.mp (ok j)) with ⟨q,s⟩ | ⟨q,s⟩
    · simp [p,q,mul_pos r s]
    · simp [p,q.not_gt,(mul_neg_of_pos_of_neg r s).not_gt]
    · simp [p.not_gt,q,(mul_neg_of_neg_of_pos r s).not_gt]
    · simp [p.not_gt,q.not_gt,mul_pos_of_neg_of_neg r s]
  simp [sampleRecord,directionRecord,e]

variable [Fintype V] [DecidableEq V]

theorem anchor_reset (law : ProbDist (V → Bool)) (full : ∀ x, 0 < law.prob x)
    (bath : ThermalBath) :
    RecordRecovery.ClearGiven bath law id (directionRecord edge anchor) (fun _ => false) 0 ↔
      ∀ i, ∃ j, Relation.EqvGen edge i j ∧ anchor j := by
  have inj : Function.Injective (fun x => (id x,directionRecord edge anchor x)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,← anchors_iff]
  constructor
  · intro h
    have le := nonpos_of_mul_nonpos_right h bath.kT_pos
    have eq := le_antisymm (shannonEntropy_push_le (directionRecord edge anchor) law)
      (sub_nonpos.mp le)
    have sep := (shannonEntropy_push_eq_iff_injOn _ _).mp eq
    exact fun x y e => sep (full x) (full y) e
  intro sep
  rw [shannonEntropy_push_of_injective sep,sub_self,mul_zero]

theorem network_risk (P : LadderState ℕ) {q : ℝ} (hq : 0 < q) (k l : ℕ)
    (cold : last P hq l < 1/2) {d : ℝ} (hd : 0 < d) (A : ℝ)
    (a u : V → ℝ) (ha : ∀ i, 0 < a i) (nu : ∀ i, u i ≠ 0) (hm : 0 < m)
    (covers : ∀ i, ∃ j, Relation.EqvGen edge i j ∧ anchor j)
    (law : ProbDist (V → ProbeBatch m))
    (marg : ∀ i E, eventMass law (fun w => E (w i)) =
      eventMass (windowLaw P hq k l m A d (movedBounce (a i) (u i))) E) :
    let x := fun i => decide (0 < u i)
    let decode := Function.invFun (directionRecord edge anchor)
    eventMass law (fun w => decode (sampleRecord edge anchor w x) ≠ x) ≤
      ∑ i, 2 / (m * |sideGap P hq k l A d (a i) (u i)|^2) := by
  intro x decode
  let bad := fun i (w : V → ProbeBatch m) => u i * orderedRead (w i) ≤ 0
  have cost (i : V) : eventMass law (bad i) ≤
      2 / (m * |sideGap P hq k l A d (a i) (u i)|^2) := by
    unfold bad
    rw [marg i (fun z => u i * orderedRead z ≤ 0)]
    exact (ordered_center P hq k l cold (ha i) hd A (u i) (nu i) hm).2
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => cost i))
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  have nn (i : V) (_ : i ∈ Finset.univ) : 0 ≤ if bad i w then law.prob w else 0 := by
    split
    · exact law.nonneg w
    exact le_rfl
  by_cases h : ∀ i, 0 < u i * orderedRead (w i)
  · have eq : decode (sampleRecord edge anchor w x) = x := by
      rw [sample_exact edge anchor w u h]
      exact Function.leftInverse_invFun ((anchors_iff edge anchor).mpr covers) x
    rw [ite_eq_right (not_not.mpr eq)]
    exact Finset.sum_nonneg nn
  push Not at h
  obtain ⟨i,hi⟩ := h
  have bound := Finset.single_le_sum nn (Finset.mem_univ i)
  rw [ite_eq_left (show bad i w from hi)] at bound
  split
  · exact bound
  exact (law.nonneg w).trans bound


def componentFlip (i : V) (x : V → Bool) (b : Bool) :=
  fun j => if Relation.EqvGen edge i j then x j ^^ b else x j

omit [Fintype V] [DecidableEq V] in
theorem component_hidden (i : V) (miss : ∀ j, Relation.EqvGen edge i j → ¬ anchor j)
    (x : V → Bool) (b : Bool) :
    directionRecord edge anchor (componentFlip edge i x b) = directionRecord edge anchor x := by
  apply (record_components edge anchor _ _).mpr
  constructor
  · intro j k path
    have e : Relation.EqvGen edge i j ↔ Relation.EqvGen edge i k :=
      ⟨fun p => .trans _ _ _ p path,fun p => .trans _ _ _ p (.symm _ _ path)⟩
    by_cases h : Relation.EqvGen edge i k
    · simp only [componentFlip,e,ite_eq_left h]
      cases x j <;> cases x k <;> cases b <;> decide
    simp [componentFlip,e,h]
  intro j a
  have ne : ¬ Relation.EqvGen edge i j := fun p => miss j p a
  simp [componentFlip,ne]

theorem component_price (i : V) (miss : ∀ j, Relation.EqvGen edge i j → ¬ anchor j)
    (x : V → Bool) (coin : ProbDist Bool) (bath : ThermalBath) (Q : ℝ) :
    let signs := componentFlip edge i x
    RecordRecovery.ClearGiven bath coin signs
      (fun b => directionRecord edge anchor (signs b)) (fun _ => false) Q ↔
      bath.kT * shannonEntropy coin ≤ Q := by
  intro signs
  have same : (fun b => directionRecord edge anchor (signs b)) =
      fun _ => directionRecord edge anchor x := funext (component_hidden edge anchor i miss x)
  have inj : Function.Injective (fun b => (signs b,directionRecord edge anchor x)) := by
    intro b c h
    have e := congrFun (congrArg Prod.fst h) i
    simpa [signs,componentFlip,Relation.EqvGen.refl] using e
  rw [same,RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,
    pushDist_const,shannonEntropy_pointMass,sub_zero]

end DirectionNetwork


section Alignment
variable (N : Fin m → Finset (Fin m))

def dissent (N : Fin m → Finset (Fin m)) (x : Bits m) (i : Fin m) :=
  decide ((N i).card < 2 * ((N i).filter (fun j => x j ≠ x i)).card)

def markDissent (z : Bits m × Bits m) : Bits m × Bits m :=
  (z.1,fun i => z.2 i ^^ dissent N z.1 i)

def followMark (z : Bits m × Bits m) : Bits m × Bits m :=
  (fun i => z.1 i ^^ z.2 i,z.2)

def alignStep := followMark ∘ markDissent N
def alignBlank (x : Bits m) := alignStep N (x,fun _ => false)

theorem align_inverse :
    Function.LeftInverse (markDissent N ∘ followMark) (alignStep N) ∧
    Function.RightInverse (markDissent N ∘ followMark) (alignStep N) := by
  have a : Function.Involutive (markDissent N) := by
    rintro ⟨x,y⟩
    simp [markDissent]
  have b : Function.Involutive (followMark (m := m)) := by
    rintro ⟨x,y⟩
    simp [followMark]
  exact ⟨fun z => (congrArg (markDissent N) (b (markDissent N z))).trans (a z),
    fun z => (congrArg followMark (a (followMark z))).trans (b z)⟩

theorem align_relative (x : Bits m) (i : Fin m) :
    let read := (directionRecord (fun i j => j ∈ N i) (fun _ => False) x).1
    dissent N x i = decide ((N i).card < 2 * ((N i).filter (fun j => read i j = false)).card) := by
  intro read
  have e : (N i).filter (fun j => read i j = false) =
      (N i).filter (fun j => x j ≠ x i) := by
    apply Finset.filter_congr
    intro j h
    simp [read,directionRecord,h,ne_comm]
  rw [e]
  rfl

theorem align_reverse (x y : Bits m) :
    alignStep N ((fun i => !x i),y) =
      (fun i => !(alignStep N (x,y)).1 i,(alignStep N (x,y)).2) := by
  have e : dissent N (fun i => !x i) = dissent N x := by
    funext i
    simp [dissent]
  simp only [alignStep,Function.comp_apply,followMark,markDissent,e]
  apply Prod.ext _ (by rfl)
  funext i
  cases x i <;> simp

theorem align_local (x : Bits m) (i : Fin m) (b : Bool)
    (few : 2 * ((N i).filter (fun j => x j ≠ b)).card < (N i).card) :
    (alignBlank N x).1 i = b := by
  change (x i ^^ (false ^^ dissent N x i)) = b
  rw [Bool.false_xor,dissent]
  by_cases same : x i = b
  · rw [same,decide_eq_false (by omega),Bool.xor_false]
  have e : (N i).filter (fun j => ¬ x j ≠ b) =
      (N i).filter (fun j => x j ≠ x i) := by
    apply Finset.filter_congr
    intro j _
    revert same
    cases x i <;> cases x j <;> cases b <;> decide
  have count := Finset.card_filter_add_card_filter_not (s := N i) (fun j => x j ≠ b)
  rw [e] at count
  rw [decide_eq_true (by omega)]
  revert same
  cases x i <;> cases b <;> decide

def crowd (x : Bits m) := polarityVote false x

theorem crowd_majority (x : Bits (2*m+1)) :
    2 * (Finset.univ.filter (fun j => x j ≠ crowd x)).card < 2*m+1 := by
  have e : (Finset.univ.filter (fun j => ¬ x j ≠ false)) =
      (Finset.univ.filter (fun j => x j ≠ true)) := by
    apply Finset.filter_congr
    intro i _
    cases x i <;> decide
  have count := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => x j ≠ false)
  rw [e,Finset.card_univ,Fintype.card_fin] at count
  unfold crowd polarityVote
  by_cases h : 2*m+1 < 2 * (Finset.univ.filter (fun j => x j ≠ false)).card
  · rw [decide_eq_true h]
    omega
  rw [decide_eq_false h]
  omega

theorem crowd_align (x : Bits (2*m+1)) :
    (alignBlank (fun _ => Finset.univ) x).1 = fun _ => crowd x := by
  funext i
  apply align_local
  simpa using crowd_majority x


theorem crowd_reverse (x : Bits (2*m+1)) :
    crowd (fun i => !x i) = !crowd x := by
  have eq := congrFun (congrArg Prod.fst
    (align_reverse (fun _ => Finset.univ) x (fun _ => false))) 0
  change (alignBlank (fun _ => Finset.univ) (fun i => !x i)).1 0 =
    !(alignBlank (fun _ => Finset.univ) x).1 0 at eq
  rwa [crowd_align,crowd_align] at eq

theorem crowd_fair (law : ProbDist (Bits (2*m+1)))
    (sym : ∀ x, law.prob (fun i => !x i) = law.prob x) :
    pushDist crowd law = ProbDist.uniform := by
  let e : Bits (2*m+1) ≃ Bits (2*m+1) :=
    ⟨fun x i => !x i,fun x i => !x i,fun x => by simp,fun x => by simp⟩
  let p := pushDist crowd law
  have same : p.prob true = p.prob false := by
    unfold p
    rw [pushDist_prob,pushDist_prob,Finset.sum_filter,Finset.sum_filter,
      ← Equiv.sum_comp e (fun x => if crowd x = true then law.prob x else 0)]
    simp [e,crowd_reverse,sym]
  have total := p.sum_eq_one
  rw [Fintype.sum_bool] at total
  change p = _
  ext b
  cases b <;> simp [ProbDist.uniform] <;> linarith

theorem crowd_price (law : ProbDist (Bits (2*m+1)))
    (sym : ∀ x, law.prob (fun i => !x i) = law.prob x)
    (bath : ThermalBath) (Q : ℝ) :
    let F := alignBlank (m := 2*m+1) (fun _ => Finset.univ)
    RecordRecovery.ClearGiven bath law (fun x => (F x).2) (fun x => (F x).1)
      (fun _ => false) Q ↔ bath.kT * (shannonEntropy law - Real.log 2) ≤ Q := by
  intro F
  have inj : Function.Injective (fun x => ((F x).2,(F x).1)) := by
    intro x y h
    have e : F x = F y := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    exact congrArg Prod.fst ((align_inverse _).1.injective e)
  let copy := fun b : Bool => fun _ : Fin (2*m+1) => b
  have ci : Function.Injective copy := fun _ _ h => congrFun h 0
  have eq : (fun x => (F x).1) = copy ∘ crowd := funext crowd_align
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,eq,
    ← pushDist_pushDist,shannonEntropy_push_of_injective ci,crowd_fair law sym,
    shannonEntropy_uniform,Fintype.card_bool]
  norm_num

theorem crowd_uniform_price (m : ℕ) (bath : ThermalBath) (Q : ℝ) :
    let F := alignBlank (m := 2*m+1) (fun _ => Finset.univ)
    RecordRecovery.ClearGiven bath ProbDist.uniform (fun x => (F x).2) (fun x => (F x).1)
      (fun _ => false) Q ↔ bath.kT * (2*m * Real.log 2) ≤ Q := by
  intro F
  refine Iff.trans (crowd_price (m := m) ProbDist.uniform (fun _ => rfl) bath Q) ?_
  rw [shannonEntropy_uniform]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring_nf


def sampleMark {r : ℕ} (w : Fin m → ProbeBatch r) (i : Fin m) :=
  decide ((N i).card < 2 * ((N i).filter (fun j => relativeWord (w i,w j) = false)).card)

theorem sample_mark_exact {r : ℕ} (w : Fin m → ProbeBatch r) (u : Fin m → ℝ)
    (ok : ∀ i, 0 < u i * orderedRead (w i)) :
    sampleMark N w = dissent N (fun i => decide (0 < u i)) := by
  let edge := fun i j => j ∈ N i
  have eq := sample_exact edge (fun _ => False) w u ok
  funext i
  rw [align_relative]
  unfold edge at eq
  rw [← eq]
  have e : (N i).filter (fun j => (sampleRecord edge (fun _ => False) w
      (fun z => decide (0 < u z))).1 i j = false) =
      (N i).filter (fun j => relativeWord (w i,w j) = false) := by
    apply Finset.filter_congr
    intro j h
    simp [sampleRecord,edge,h]
  rw [e]
  rfl

theorem sample_align {r : ℕ} (w : Fin (2*m+1) → ProbeBatch r) (u : Fin (2*m+1) → ℝ)
    (ok : ∀ i, 0 < u i * orderedRead (w i)) :
    let x := fun i => decide (0 < u i)
    let marks := sampleMark (fun _ => Finset.univ) w
    (followMark (x,marks)).1 = (fun _ => crowd x) ∧
      (followMark (fun _ => crowd x,marks)).1 = x := by
  intro x marks
  have e : (followMark (x,marks)).1 = fun _ => crowd x := by
    unfold marks
    rw [sample_mark_exact _ w u ok]
    simpa [alignBlank,alignStep,markDissent,x] using crowd_align x
  refine ⟨e,?_⟩
  rw [← e]
  simp [followMark]

theorem alignment_stable (b : Bool) :
    alignBlank N (fun _ => b) = ((fun _ => b),fun _ => false) := by
  simp [alignBlank,alignStep,markDissent,followMark,dissent]

theorem alignment_no_capture (z : Bits m × Bits m) (b : Bool) (t : ℕ) :
    (alignStep N)^[t] z = ((fun _ => b),fun _ => false) ↔
      z = ((fun _ => b),fun _ => false) := by
  have fixed : Function.IsFixedPt (alignStep N) ((fun _ => b),fun _ => false) :=
    alignment_stable N b
  have e : (alignStep N)^[t] z = (alignStep N)^[t] ((fun _ => b),fun _ => false) ↔
      z = ((fun _ => b),fun _ => false) := ((align_inverse N).1.injective.iterate t).eq_iff
  rw [(fixed.iterate t).eq] at e
  exact e

end Alignment


section CurrentVote

abbrev CurrentColumns (n : ℕ) := Fin 4 → Fin n → ℝ

def pulse (u : Fin n → ℝ) (flag : Bool) (C : CurrentColumns n) : CurrentColumns n :=
  if flag then fun k => -reflectColumn B u (C k) else C

def readColumn (C : CurrentColumns n) := ∑ i, B.row i 1 * C 1 i

theorem pulse_inverse (u : Fin n → ℝ) (flag : Bool) :
    Function.Involutive (pulse B u flag) ∧
    ∀ C k, pairing B (pulse B u flag C k) (pulse B u flag C k) = pairing B (C k) (C k) := by
  cases flag
  · exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  have neg (w : Fin n → ℝ) : reflectColumn B u (-w) = -reflectColumn B u w := by
    have e : pairing B (-w) u = -pairing B w u := by simp [pairing,neg_div]
    funext i
    simp [reflectColumn,e]
    ring
  constructor
  · intro C
    funext k
    simp [pulse,neg,reflect_twice B u (C k)]
  intro C k
  simpa [pulse,pairing] using reflect_load B u (C k)

theorem pulse_read {u : Fin n → ℝ} (unit : unitHidden B u) (C : CurrentColumns n) :
    readColumn B (pulse B u true C) = -readColumn B C := by
  have e := unit.1 1
  simp only [readColumn,pulse,ite_true,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,
    reflectColumn,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm (B.row _ _) (2 * pairing B (C 1) u / pairing B u u),← Finset.mul_sum,e,
    mul_zero,sub_zero]

theorem pulse_lift {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (f : Profile) (h : ℝ → ℝ) :
    pulse B u true (frameStart (liftExchange B f u h)) =
      frameStart (liftExchange B (Conformal.Affine.reverse f) u (fun t => h (-t))) := by
  have v : velocity (Conformal.Affine.reverse f) 0 = -velocity f 0 := by
    rw [velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]
  have nz : pairing B u u ≠ 0 := right_ne_zero_of_mul_eq_one unit.2
  funext k i
  have p := hidden_modes B active unit k (velocity f 0) (h 0)
  have e : 2 * pairing B (composeModes B u k (velocity f 0) (h 0)) u /
      pairing B u u = 2 * h 0 := by
    rw [div_eq_iff nz]
    linear_combination -2 * pairing B (composeModes B u k (velocity f 0) (h 0)) u * unit.2 +
      2 * pairing B u u * p
  change 2 * pairing B (frameStart (liftExchange B f u h) k) u / pairing B u u = 2 * h 0 at e
  simp only [pulse,ite_true,frameStart,liftExchange,Pi.neg_apply,reflectColumn,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,neg_zero,v,e]
  unfold composeModes
  ring

def signBoard (C : Fin m → CurrentColumns n) : Bits m := fun i => decide (0 < readColumn B (C i))

def boardMark (N : Fin m → Finset (Fin m)) (s : (Fin m → CurrentColumns n) × Bits m) :=
  (s.1,fun i => s.2 i ^^ dissent N (signBoard B s.1) i)

def boardPulse (u : Fin n → ℝ) (s : (Fin m → CurrentColumns n) × Bits m) :=
  (fun i => pulse B u (s.2 i) (s.1 i),s.2)

theorem board_inverse (N : Fin m → Finset (Fin m)) (u : Fin n → ℝ) :
    Function.LeftInverse (boardMark B N ∘ boardPulse B u) (boardPulse B u ∘ boardMark B N) ∧
    Function.RightInverse (boardMark B N ∘ boardPulse B u) (boardPulse B u ∘ boardMark B N) := by
  have a : Function.Involutive (boardMark B N) := by
    rintro ⟨C,x⟩
    simp [boardMark]
  have b : Function.Involutive (boardPulse B u (m := m)) := by
    rintro ⟨C,x⟩
    refine Prod.ext (funext fun i => (pulse_inverse B u (x i)).1 (C i)) rfl
  exact ⟨fun z => (congrArg (boardMark B N) (b (boardMark B N z))).trans (a z),
    fun z => (congrArg (boardPulse B u) (a (boardPulse B u z))).trans (b z)⟩


theorem pulse_consensus {u : Fin n → ℝ} (unit : unitHidden B u)
    (C : Fin (2*m+1) → CurrentColumns n) (nz : ∀ i, readColumn B (C i) ≠ 0) :
    let out := boardPulse B u (boardMark B (fun _ => Finset.univ) (C,fun _ => false))
    signBoard B out.1 = (fun _ => crowd (signBoard B C)) ∧
    ∀ i k, pairing B (out.1 i k) (out.1 i k) = pairing B (C i k) (C i k) := by
  intro out
  constructor
  · rw [← crowd_align]
    funext i
    change decide (0 < readColumn B (pulse B u (out.2 i) (C i))) =
      (decide (0 < readColumn B (C i)) ^^ out.2 i)
    cases out.2 i
    · simp [pulse]
    rw [pulse_read B unit]
    rcases (nz i).lt_or_gt with h | h
    · simp [h,h.not_gt]
    simp [h,h.not_gt]
  exact fun i k => (pulse_inverse B u (out.2 i)).2 (C i) k

theorem pulse_corner (f : Profile) (moving : velocity f 0 ≠ 0) (w : ℝ → ℝ)
    (past : Set.EqOn w (wave f) (Set.Iic 0))
    (future : Set.EqOn w (wave (Conformal.Affine.reverse f)) (Set.Ici 0)) :
    ¬ DifferentiableAt ℝ w 0 := by
  intro smooth
  have l := (wave_deriv f 0).hasDerivWithinAt.congr past (past Set.self_mem_Iic)
  have r := (wave_deriv (Conformal.Affine.reverse f) 0).hasDerivWithinAt.congr future
    (future Set.self_mem_Ici)
  have e := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ l smooth.hasDerivAt.hasDerivWithinAt
  have z := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ r smooth.hasDerivAt.hasDerivWithinAt
  have rev : velocity (Conformal.Affine.reverse f) 0 = -velocity f 0 := by
    rw [velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]
  exact moving (by linarith)

theorem pulse_branches {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) (he : 0 < η) (hc : 0 < c)
    (f : Profile) {a : ℝ} {h : ℝ → ℝ} (law : ExchangeLaw f a h)
    (scale : a = ContactGeometry.rate B η c) (flag : Bool) :
    let F := if flag then Conformal.Affine.reverse f else f
    let H := if flag then (fun t => h (-t)) else h
    let Y := liftExchange B F u H
    ArrayExchange B F Y a u ∧
    pulse B u flag (frameStart (liftExchange B f u h)) = frameStart Y ∧
    wave F 0 = wave f 0 ∧ H 0 = h 0 ∧
    ∀ x, einsteinL F (3 * exchangeBalance f a h 0) x =
      couplingConstant (modes B).ħ η • gateStress B F c x + exchangeStress F a H x := by
  intro F H Y
  have run : ExchangeLaw F a H := by
    cases flag
    · exact law
    exact exchange_reverse f law
  have w : wave F 0 = wave f 0 := by cases flag <;> simp [F,Conformal.Affine.reverse,wave]
  have z : H 0 = h 0 := by cases flag <;> simp [H]
  have v : velocity F 0 ^ 2 = velocity f 0 ^ 2 := by
    cases flag
    · rfl
    change velocity (Conformal.Affine.reverse f) 0 ^ 2 = _
    rw [velocity,reverse_first,velocity]
    simp [wave,Conformal.Affine.reverse]
  have eq : exchangeBalance F a H 0 = exchangeBalance f a h 0 := by
    rw [exchangeBalance,exchangeBalance,w,z,v]
  refine ⟨(lift_law B F active shape unit run).1,?_,w,z,?_⟩
  · cases flag
    · rfl
    exact pulse_lift B active unit f h
  rw [← eq]
  exact exchange_field B F he hc shape run scale


def bounceMode (a s t : ℝ) := a * wave (movedBounce a s) t ^ 2
def bounceStart (u : Fin n → ℝ) (a s : ℝ) :=
  frameStart (liftExchange B (movedBounce a s) u (bounceMode a s))

theorem moved_speed (a s t : ℝ) :
    velocity (movedBounce a s) t = velocity (bounce a) (t-s) := by
  have e : wave (movedBounce a s) = fun z => wave (bounce a) (z-s) := by
    funext z
    simp only [wave,movedBounce]
  have d := wave_deriv (movedBounce a s) t
  rw [e] at d
  exact d.unique (translate_derivative t s (wave_deriv (bounce a) (t-s)))

theorem moved_balance (a s : ℝ) :
    exchangeBalance (movedBounce a s) a (bounceMode a s) 0 = 0 := by
  unfold bounceMode
  rw [← exchange_conserved _ (moved_law a s) s,exchangeBalance,moved_speed,sub_self]
  simp [moved_wave,velocity,bounce_first,symmetric_first]

theorem bounce_current {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a : ℝ} (ha : 0 < a) (s : ℝ) (ne : s ≠ 0) :
    let j := readColumn B (bounceStart B u a s)
    j = velocity (movedBounce a s) 0 ∧ 0 < s*j := by
  intro j
  have eq : j = velocity (movedBounce a s) 0 := by
    have e := visible_modes B active shape unit 1 1 (velocity (movedBounce a s) 0)
      (bounceMode a s 0)
    rw [show spatialFrame 1 1 = 1 by norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],
      mul_one] at e
    exact e
  refine ⟨eq,?_⟩
  rw [eq,moved_speed,velocity,bounce_first,symmetric_first,zero_sub,mul_neg,
    Real.sinh_neg,Real.cosh_neg]
  simp only [neg_mul,neg_div,neg_neg]
  have w : 0 < wave (bounce a) (-s) := Real.exp_pos _
  rcases ne.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha h)) ha)
      (Real.cosh_pos _)) w)
  exact mul_pos h (mul_pos (div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos ha h)) ha)
    (Real.cosh_pos _)) w)

theorem bounce_board {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) (he : 0 < η) (hc : 0 < c)
    {a : ℝ} (ha : 0 < a) (scale : a = ContactGeometry.rate B η c)
    (s : Fin (2*m+1) → ℝ) (ne : ∀ i, s i ≠ 0) :
    let C := fun i => bounceStart B u a (s i)
    let out := boardPulse B u (boardMark B (fun _ => Finset.univ) (C,fun _ => false))
    signBoard B out.1 = (fun _ => crowd (fun i => decide (0 < s i))) ∧
    ∀ i, ∃ (F : Profile) (H : ℝ → ℝ),
      ArrayExchange B F (liftExchange B F u H) a u ∧
      out.1 i = frameStart (liftExchange B F u H) ∧
      wave F 0 = wave (movedBounce a (s i)) 0 ∧ H 0 = bounceMode a (s i) 0 ∧
      ∀ x, einsteinL F 0 x =
        couplingConstant (modes B).ħ η • gateStress B F c x + exchangeStress F a H x := by
  intro C out
  have p (i) : 0 < s i * readColumn B (C i) :=
    (bounce_current B active unit shape ha (s i) (ne i)).2
  have nz (i) := right_ne_zero_of_mul (p i).ne'
  have sign : signBoard B C = fun i => decide (0 < s i) := by
    funext i
    unfold signBoard
    rcases mul_pos_iff.mp (p i) with h | h
    · simp [h.1,h.2]
    simp [h.1.not_gt,h.2.not_gt]
  refine ⟨(pulse_consensus B unit C nz).1.trans (by rw [sign]),?_⟩
  intro i
  have e := pulse_branches B active unit shape he hc _ (moved_law a (s i)) scale (out.2 i)
  dsimp only at e
  have z : exchangeBalance (movedBounce a (s i)) a
      (fun z => a * wave (movedBounce a (s i)) z ^ 2) 0 = 0 := moved_balance a (s i)
  rw [z,mul_zero] at e
  exact ⟨_,_,e⟩


theorem balance_riccati (f : Profile) {a : ℝ} {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (zero : exchangeBalance f a h 0 = 0)
    (lock : h 0 = a * wave f 0 ^ 2) (t : ℝ) :
    h t = a * wave f t ^ 2 ∧ f.d1.d1.1 t = a^2 - f.d1.1 t ^ 2 := by
  have e := exchange_offset f law t
  rw [lock,sub_self] at e
  have ht := sub_eq_zero.mp e
  have b := (exchange_conserved f law t).trans zero
  rw [exchangeBalance,velocity,mul_pow,neg_sq] at b
  have slope : f.d1.1 t ^ 2 + a*h t = a^2 := by
    apply mul_right_cancel₀ (show wave f t ^ 2 ≠ 0 from pow_ne_zero _ (Real.exp_pos _).ne')
    linear_combination b - h t * ht
  exact ⟨ht,by linarith [exchange_equation f law t]⟩

theorem riccati_unique (f g : Profile) (a : ℝ)
    (left : ∀ t, f.d1.d1.1 t = a^2 - f.d1.1 t ^ 2)
    (right : ∀ t, g.d1.d1.1 t = a^2 - g.d1.1 t ^ 2)
    (start : wave f 0 = wave g 0) (speed : velocity f 0 = velocity g 0) : f = g := by
  have val : f.1 0 = g.1 0 := neg_injective (Real.exp_injective start)
  rw [velocity,velocity,start] at speed
  have slope := neg_injective (mul_right_cancel₀ (show wave g 0 ≠ 0 from (Real.exp_pos _).ne') speed)
  let R := fun t => (f.d1.1 t - g.d1.1 t) * Real.exp (f.1 t + g.1 t)
  have d (t : ℝ) : HasDerivAt R 0 t := by
    have e := (((f.d1.differentiable t).hasDerivAt.sub (g.d1.differentiable t).hasDerivAt).mul
      ((f.differentiable t).hasDerivAt.add (g.differentiable t).hasDerivAt).exp)
    apply e.congr_deriv
    change (f.d1.d1.1 t - g.d1.d1.1 t) * Real.exp (f.1 t + g.1 t) +
      (f.d1.1 t - g.d1.1 t) * (Real.exp (f.1 t + g.1 t) * (f.d1.1 t + g.d1.1 t)) = 0
    rw [left,right]
    ring
  have same (t : ℝ) : HasDerivAt (fun z => f.1 z - g.1 z) 0 t := by
    have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simp only [R,slope,sub_self,zero_mul,mul_eq_zero,(Real.exp_pos _).ne',or_false] at e
    exact ((f.differentiable t).hasDerivAt.sub (g.differentiable t).hasDerivAt).congr_deriv e
  apply Subtype.ext
  funext t
  have e := is_const_of_deriv_eq_zero (fun s => (same s).differentiableAt)
    (fun s => (same s).deriv) t 0
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr val))

theorem bounce_unique (f : Profile) {a s : ℝ} {h : ℝ → ℝ}
    (law : ExchangeLaw f a h) (start : wave f 0 = wave (movedBounce a s) 0)
    (speed : velocity f 0 = velocity (movedBounce a s) 0)
    (hidden : h 0 = bounceMode a s 0) :
    f = movedBounce a s ∧ h = bounceMode a s := by
  have zero : exchangeBalance f a h 0 = 0 := by
    rw [exchangeBalance,start,speed,hidden]
    exact moved_balance a s
  have lock : h 0 = a * wave f 0 ^ 2 := by rw [start,hidden]; rfl
  have data := balance_riccati f law zero lock
  have e := riccati_unique f (movedBounce a s) a (fun t => (data t).2)
    (fun t => (balance_riccati _ (moved_law a s) (moved_balance a s) rfl t).2) start speed
  refine ⟨e,?_⟩
  funext t
  rw [(data t).1,e]
  rfl


def currentSlice (t : ℝ) : CurrentColumns n := fun k i => y i k t

theorem bounce_array_unique {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) (f : Profile) {a s : ℝ}
    (run : ArrayExchange B f y a u) (start : wave f 0 = wave (movedBounce a s) 0)
    (init : frameStart y = bounceStart B u a s) :
    f = movedBounce a s ∧ y = liftExchange B (movedBounce a s) u (bounceMode a s) := by
  let Y := liftExchange B (movedBounce a s) u (bounceMode a s)
  have first : frameStart y = frameStart Y := init
  have other : ArrayExchange B (movedBounce a s) Y a u :=
    (lift_law B _ active shape unit (moved_law a s)).1
  have read (g : Profile) (Z : Fin n → Fin 4 → ℝ → ℝ) (ev : ArrayExchange B g Z a u) (t : ℝ) :
      visibleCurrent B Z 1 1 t = velocity g t := by
    have e := (ev.1 1 1 t).unique ((wave_deriv g t).mul_const (spatialFrame 1 1))
    rwa [show spatialFrame 1 1 = 1 by norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],
      mul_one] at e
  have speed : velocity f 0 = velocity (movedBounce a s) 0 := by
    rw [← read f y run,← read _ _ other]
    exact congrArg (readColumn B) first
  have hid : hiddenRead B Y u = bounceMode a s :=
    (lift_law B _ active shape unit (moved_law a s)).2
  have h0 : hiddenRead B y u 0 = bounceMode a s 0 := by
    rw [← hid]
    exact congrArg (fun C : CurrentColumns n => responseScale B * pairing B (C 1) u) first
  obtain ⟨eq,h⟩ := bounce_unique f (array_reduction B f y active shape unit run) start speed h0
  refine ⟨eq,?_⟩
  funext i k t
  have deriv (r : ℝ) : HasDerivAt (fun z => y i k z - Y i k z) 0 r := by
    have e := run.2 i k r
    rw [read f y run,eq,h,← hid,← read _ _ other] at e
    exact (e.sub (other.2 i k r)).congr_deriv (sub_self _)
  have e := is_const_of_deriv_eq_zero (fun r => (deriv r).differentiableAt)
    (fun r => (deriv r).deriv) t 0
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr (congrFun (congrFun first k) i)))

theorem bounce_slice (u : Fin n → ℝ) (a s t : ℝ) :
    currentSlice (liftExchange B (movedBounce a s) u (bounceMode a s)) t =
      bounceStart B u a (s-t) := by
  funext k i
  simp only [currentSlice,bounceStart,frameStart,liftExchange,bounceMode,moved_speed,moved_wave,
    show 0-(s-t) = t-s by ring]

theorem bounce_pulse {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (a s : ℝ) :
    pulse B u true (bounceStart B u a s) = bounceStart B u a (-s) := by
  rw [bounceStart,pulse_lift B active unit,moved_reverse]
  funext k i
  simp only [bounceStart,frameStart,liftExchange,bounceMode,neg_zero,moved_wave,zero_sub,
    neg_neg,mul_neg,Real.cosh_neg]

theorem bounce_time {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a s : ℝ} (ha : 0 < a) (ne : s ≠ 0)
    (t : ℝ) :
    currentSlice (liftExchange B (movedBounce a s) u (bounceMode a s)) t =
      pulse B u true (bounceStart B u a s) ↔ t = 2*s := by
  rw [bounce_slice,bounce_pulse B active unit]
  constructor
  · intro eq
    have hidden (z : ℝ) :
        responseScale B * pairing B (bounceStart B u a z 1) u =
          a * wave (movedBounce a z) 0 ^ 2 :=
      hidden_modes B active unit 1 _ _
    have h := hidden (s-t)
    rw [eq,hidden] at h
    have w := mul_left_cancel₀ ha.ne' h
    have pos (z : ℝ) : 0 < wave (movedBounce a z) 0 := Real.exp_pos _
    have same : wave (movedBounce a (-s)) 0 = wave (movedBounce a (s-t)) 0 := by
      nlinarith [pos (-s),pos (s-t)]
    simp only [moved_wave,zero_sub,neg_neg,mul_neg,Real.cosh_neg,_root_.inv_inj] at same
    have ab := Real.cosh_le_cosh.mp same.le
    have ba := Real.cosh_le_cosh.mp same.ge
    have mag := le_antisymm ab ba
    rw [abs_mul,abs_mul,mul_right_inj' (abs_pos.mpr ha.ne').ne',abs_eq_abs] at mag
    rcases mag with h | h
    · have z : t = 0 := by linarith
      rw [z,sub_zero] at eq
      have l := (bounce_current B active unit shape ha s ne).2
      have r := (bounce_current B active unit shape ha (-s) (neg_ne_zero.mpr ne)).2
      rw [eq] at l
      linarith
    linarith
  intro h
  rw [show s-t = -s by linarith]


theorem bounce_load_path {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a s : ℝ} (ha : 0 < a) (t : ℝ) :
    let Y := liftExchange B (movedBounce a s) u (bounceMode a s)
    let L := responseScale B * currentLoad B Y 1 t
    L = a^2 * wave (movedBounce a s) t ^ 2 ∧ L ≤ a^2 ∧ (L = a^2 ↔ t = s) := by
  intro Y L
  have bal : exchangeBalance (movedBounce a s) a (bounceMode a s) t = 0 :=
    (exchange_conserved _ (moved_law a s) t).trans (moved_balance a s)
  have eq : L = a^2 * wave (movedBounce a s) t ^ 2 :=
    (lift_load B _ active shape unit (bounceMode a s) (by decide : (1 : Fin 4) ≠ 0) t).trans
      (sub_eq_zero.mp bal)
  rw [eq,moved_wave]
  by_cases same : t = s
  · simp [same]
  have lt := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (mul_ne_zero ha.ne' (sub_ne_zero.mpr same)))
  have strict := mul_lt_of_lt_one_right (sq_pos_of_pos ha)
    (pow_lt_one₀ (inv_pos.mpr (Real.cosh_pos _)).le lt (by decide : 2 ≠ 0))
  exact ⟨rfl,strict.le,iff_of_false strict.ne same⟩

theorem smooth_pulse {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) (he : 0 < η) (hc : 0 < c)
    (f : Profile) {a s : ℝ} (ha : 0 < a) (ne : s ≠ 0)
    (scale : a = ContactGeometry.rate B η c)
    (run : ArrayExchange B f y a u) (start : wave f 0 = wave (movedBounce a s) 0)
    (init : frameStart y = bounceStart B u a s) :
    let goal := pulse B u true (frameStart y)
    (∀ t, currentSlice y t = goal ↔ t = 2*s) ∧
    ((∃ t, 0 < t ∧ currentSlice y t = goal) ↔ 0 < readColumn B (frameStart y)) ∧
    currentLoad B y 1 0 < currentLoad B y 1 s ∧
    (∀ t, currentLoad B y 1 t ≤ currentLoad B y 1 s) ∧
    ∀ x, einsteinL f 0 x =
      couplingConstant (modes B).ħ η • gateStress B f c x +
        exchangeStress f a (hiddenRead B y u) x := by
  obtain ⟨rfl,rfl⟩ := bounce_array_unique B y active unit shape f run start init
  intro goal
  have time (t : ℝ) := bounce_time B active unit shape ha ne t
  have p := (bounce_current B active unit shape ha s ne).2
  have path (t : ℝ) := bounce_load_path B active unit shape (s := s) ha t
  have top := (path s).2.2.mpr rfl
  have hp : 0 < responseScale B := mul_pos (Conformal.Collective.temperature_pos (modes B)) active
  refine ⟨time,?_,?_,?_,?_⟩
  · rw [init]
    change (∃ t, 0 < t ∧ currentSlice _ t = pulse B u true (bounceStart B u a s)) ↔ _
    simp only [time]
    rcases mul_pos_iff.mp p with h | h <;> simp [h.1,h.2,h.1.not_gt,h.2.not_gt]
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [top]
    exact lt_of_le_of_ne (path 0).2.1 (fun e => ne ((path 0).2.2.mp e).symm)
  · intro t
    apply le_of_mul_le_mul_left _ hp
    rw [top]
    exact (path t).2.1
  have read := (lift_law B _ active shape unit (moved_law a s)).2
  have eq := exchange_field B _ he hc shape (moved_law a s) scale
  have z := moved_balance a s
  unfold bounceMode at z ⊢
  rw [z,mul_zero] at eq
  rw [read]
  exact eq


theorem bounce_wait {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a s : ℝ} (ha : 0 < a) (ne : s ≠ 0)
    (t : ℝ) (flag : Bool) :
    currentSlice (liftExchange B (movedBounce a s) u (bounceMode a s)) t =
      pulse B u flag (bounceStart B u a s) ↔ t = if flag then 2*s else 0 := by
  cases flag
  · have e := bounce_time B active unit shape ha (neg_ne_zero.mpr ne) (t-2*s)
    rw [bounce_slice,bounce_pulse B active unit,neg_neg,show -s-(t-2*s) = s-t by ring] at e
    rw [bounce_slice]
    change bounceStart B u a (s-t) = bounceStart B u a s ↔ t = 0
    rw [e]
    constructor <;> intro h <;> linarith
  exact bounce_time B active unit shape ha ne t

theorem no_common_wait {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a : ℝ} (ha : 0 < a)
    (s : Fin (2*m+1) → ℝ) (ne : ∀ i, s i ≠ 0) {t : ℝ} (pos : 0 < t) :
    let C := fun i => bounceStart B u a (s i)
    let out := boardPulse B u (boardMark B (fun _ => Finset.univ) (C,fun _ => false))
    ∃ i, currentSlice (liftExchange B (movedBounce a (s i)) u (bounceMode a (s i))) t ≠
      out.1 i := by
  intro C out
  let x := signBoard B C
  have someVote : ∃ i, x i = crowd x := by
    by_contra! h
    have e := crowd_majority x
    simp [h] at e
    omega
  obtain ⟨i,hi⟩ := someVote
  have flag : out.2 i = false := by
    have e := congrFun (crowd_align x) i
    change (x i ^^ out.2 i) = crowd x at e
    rw [← hi] at e
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false _).symm)
  refine ⟨i,fun hit => pos.ne' ?_⟩
  have e := (bounce_wait B active unit shape ha (ne i) t (out.2 i)).mp hit
  simpa [flag] using e


def blendProfile (f g : Profile) (T : ℝ) : Profile :=
  ⟨fun t => f.1 t + Real.smoothTransition ((3*t-T)/T) * (g.1 t - f.1 t),
    f.2.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const T)).mul (g.2.sub f.2))⟩

theorem blend_ends (f g : Profile) {T : ℝ} (pos : 0 < T) (t : ℝ) :
    (t ≤ 0 → wave (blendProfile f g T) =ᶠ[𝓝 t] wave f) ∧
    (T ≤ t → wave (blendProfile f g T) =ᶠ[𝓝 t] wave g) := by
  constructor
  · intro h
    filter_upwards [gt_mem_nhds (show t < T/3 by linarith)] with z hz
    have e := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show 3*z-T ≤ 0 by linarith) pos.le)
    simp [wave,blendProfile,e]
  intro h
  filter_upwards [lt_mem_nhds (show 2*T/3 < t by linarith)] with z hz
  have e := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ pos).mpr (show 1*T ≤ 3*z-T by linarith))
  simp [wave,blendProfile,e]

def drivenMode (f : Profile) (a : ℝ) := curveMode (wave f) a 0
def drivenBalance (f : Profile) (a : ℝ) := exchangeBalance f a (drivenMode f a)
def driveStress (f : Profile) (a : ℝ) (x : Vec 4) :=
  (-3 * drivenBalance f a (x 0)) • minkowskiMatrix 4 +
    (2 * wave f (x 0) * forceError f a 0 (x 0)) • spatialFrame

theorem drive_work (f : Profile) (a t : ℝ) :
    HasDerivAt (drivenBalance f a) (2 * velocity f t * forceError f a 0 t) t := by
  have d := (((velocity_deriv f t).pow 2).add ((curve_mode_deriv f a 0 t).pow 2)).sub
    (((wave_deriv f t).pow 2).const_mul (a^2))
  apply d.congr_deriv
  unfold forceError
  ring

theorem drive_field (f : Profile) {a : ℝ} (he : 0 < η) (hc : 0 < c)
    (shape : form B = power B • spatialFrame) (scale : a = ContactGeometry.rate B η c)
    (x : Vec 4) :
    einsteinL f 0 x = couplingConstant (modes B).ħ η • gateStress B f c x +
      exchangeStress f a (drivenMode f a) x + driveStress f a x := by
  have split : gateStress B f c x = (-(amplitude B f c x)/2) • minkowskiMatrix 4 +
      amplitude B f c x • e00 4 := by
    have eq : rawResponse B f c x = amplitude B f c x • minkowskiMatrix 4 +
        amplitude B f c x • e00 4 := by
      rw [rawResponse,shape,smul_smul,spatialFrame,smul_add,amplitude]
      ring_nf
    rw [gateStress,reverseTrace,eq,minkowskiTrace_comb]
    ext i j
    simp
    ring
  have sqw : Real.exp (-2*f.1 (x 0)) = wave f (x 0) ^ 2 := by
    rw [wave,sq,← Real.exp_add]; congr 1; ring
  have link := coupling_amplitude B f he hc x
  rw [← scale,sqw] at link
  rw [einsteinL,einstein_eq,split,smul_add,smul_smul,smul_smul,exchangeStress,
    add_add_add_comm,← add_smul,← add_smul,driveStress,spatialFrame,smul_add,← add_assoc (_ • minkowskiMatrix 4) (_ • minkowskiMatrix 4),
    ← add_smul,add_add_add_comm,← add_smul,← add_smul,
    drivenBalance,exchangeBalance,drivenMode,velocity,exchangeFlux,forceError,
    Conformal.Inference.acceleration,sqw]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  norm_num
  linear_combination (minkowskiMatrix 4 i j / 2 - e00 4 i j) * link


def driveLift (f : Profile) (u : Fin n → ℝ) (a : ℝ) :=
  liftExchange B f u (drivenMode f a)

theorem drive_array (f : Profile) (u : Fin n → ℝ) (a : ℝ)
    (active : 0 < power B) (shape : form B = power B • spatialFrame) (unit : unitHidden B u) :
    let Y := driveLift B f u a
    (∀ j k t, HasDerivAt (fun s => wave f s * spatialFrame j k) (visibleCurrent B Y j k t) t) ∧
    ∀ i k t, HasDerivAt (Y i k)
      (composeModes B u k (a^2 * wave f t - 2*a*wave f t*hiddenRead B Y u t +
        forceError f a 0 t) (2*a*wave f t*visibleCurrent B Y 1 1 t) i) t := by
  intro Y
  have hide : hiddenRead B Y u = drivenMode f a :=
    funext fun t => hidden_modes B active unit 1 (velocity f t) (drivenMode f a t)
  have read (j k t) : visibleCurrent B Y j k t =
      velocity f t * spatialFrame j k := visible_modes B active shape unit j k _ _
  constructor
  · intro j k t
    rw [read]
    exact (wave_deriv f t).mul_const _
  intro i k t
  rw [hide,read,show spatialFrame 1 1 = 1 by
    norm_num [spatialFrame,minkowskiMatrix,e00,ConformalFRW.δ],mul_one,drivenMode,
    forceError,add_sub_cancel]
  exact ((velocity_deriv f t).mul_const (columnMode B k i)).add
    ((curve_mode_deriv f a 0 t).mul_const (u i))

theorem drive_match (f : Profile) (a s t : ℝ) (u : Fin n → ℝ)
    (eq : wave f =ᶠ[𝓝 t] wave (movedBounce a s)) :
    currentSlice (driveLift B f u a) t = bounceStart B u a (s-t) ∧
    drivenBalance f a t = 0 ∧ forceError f a 0 t = 0 := by
  let G := movedBounce a s
  have v : velocity f =ᶠ[𝓝 t] velocity G := by
    filter_upwards [eq.eventuallyEq_nhds] with z hz
    exact (wave_deriv f z).deriv.symm.trans (hz.deriv_eq.trans (wave_deriv G z).deriv)
  have acc := (velocity_deriv f t).deriv.symm.trans (v.deriv_eq.trans ((moved_law a s).1 t).deriv)
  have h : drivenMode f a t = bounceMode a s t := by
    simp [drivenMode,curveMode,eq.eq_of_nhds,bounceMode]
  have w : wave f t = wave G t := eq.eq_of_nhds
  have speed : velocity f t = velocity G t := v.eq_of_nhds
  refine ⟨?_,?_,?_⟩
  · rw [← bounce_slice B u a s t]
    funext k i
    simp only [currentSlice,driveLift,liftExchange,speed,h,G]
  · have z : exchangeBalance G a (bounceMode a s) t = 0 :=
      (exchange_conserved _ (moved_law a s) t).trans (moved_balance a s)
    rw [drivenBalance,exchangeBalance,h,speed,w]
    exact z
  simp only [forceError,acc,curveMode,eq.eq_of_nhds,add_zero,sub_self]


def pulsePath (a s T : ℝ) (flag : Bool) :=
  blendProfile (movedBounce a s) (movedBounce a (T + if flag then -s else s)) T

theorem pulse_path {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (a s : ℝ) {T : ℝ} (pos : 0 < T) (flag : Bool) :
    let F := pulsePath a s T flag
    let Y := driveLift B F u a
    currentSlice Y 0 = bounceStart B u a s ∧
    currentSlice Y T = pulse B u flag (bounceStart B u a s) ∧
    ∀ t, t ≤ 0 ∨ T ≤ t → drivenBalance F a t = 0 ∧ forceError F a 0 t = 0 := by
  intro F Y
  let z := T + if flag then -s else s
  have left (t : ℝ) (h : t ≤ 0) := drive_match B F a s t u
    ((blend_ends (movedBounce a s) (movedBounce a z) pos t).1 h)
  have right (t : ℝ) (h : T ≤ t) := drive_match B F a z t u
    ((blend_ends (movedBounce a s) (movedBounce a z) pos t).2 h)
  refine ⟨by simpa using (left 0 le_rfl).1,?_,?_⟩
  · refine (right T le_rfl).1.trans ?_
    cases flag
    · simp [z,pulse]
    rw [bounce_pulse B active unit]
    simp [z]
  rintro t (h|h)
  · exact (left t h).2
  exact (right t h).2

theorem board_path {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) (he : 0 < η) (hc : 0 < c)
    {a T : ℝ} (ha : 0 < a) (pos : 0 < T) (scale : a = ContactGeometry.rate B η c)
    (s : Fin (2*m+1) → ℝ) (ne : ∀ i, s i ≠ 0) :
    let C := fun i => bounceStart B u a (s i)
    let flags := (boardMark B (fun _ => Finset.univ) (C,fun _ => false)).2
    let F := fun i => pulsePath a (s i) T (flags i)
    let atTime := fun t i => currentSlice (driveLift B (F i) u a) t
    atTime 0 = C ∧ signBoard B (atTime T) = (fun _ => crowd (fun i => decide (0 < s i))) ∧
    ∀ i, (∀ t, t ≤ 0 ∨ T ≤ t → forceError (F i) a 0 t = 0 ∧
      ∀ x : Vec 4, x 0 = t → driveStress (F i) a x = 0) ∧
    ∀ x, einsteinL (F i) 0 x = couplingConstant (modes B).ħ η • gateStress B (F i) c x +
      exchangeStress (F i) a (drivenMode (F i) a) x + driveStress (F i) a x := by
  intro C flags F atTime
  have path (i) := pulse_path B active unit a (s i) pos (flags i)
  have final : atTime T = (boardPulse B u (boardMark B (fun _ => Finset.univ)
      (C,fun _ => false))).1 := funext fun i => (path i).2.1
  refine ⟨funext fun i => (path i).1,?_,fun i => ⟨?_,drive_field B _ he hc shape scale⟩⟩
  · rw [final]
    exact (bounce_board B active unit shape he hc ha scale s ne).1
  intro t outside
  obtain ⟨zero,off⟩ := (path i).2.2 t outside
  refine ⟨off,fun x hx => ?_⟩
  simp [driveStress,F,hx,zero,off]


theorem pulse_work {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (a s : ℝ) {T : ℝ} (pos : 0 < T) (flag : Bool) :
    let F := pulsePath a s T flag
    (∫ t in (0:ℝ)..T, 2 * velocity F t * forceError F a 0 t) = 0 := by
  intro F
  have off := (pulse_path B active unit a s pos flag).2.2
  have v : Continuous (velocity F) :=
    continuous_iff_continuousAt.mpr fun t => (velocity_deriv F t).continuousAt
  have cont : Continuous (fun t => 2 * velocity F t * forceError F a 0 t) :=
    (continuous_const.mul v).mul (force_smooth F a 0).continuous
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => drive_work F a t) (cont.intervalIntegrable 0 T)
  exact e.trans (sub_eq_zero.mpr ((off T (.inr le_rfl)).1.trans (off 0 (.inl le_rfl)).1.symm))

theorem board_needs_drive {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a T : ℝ} (ha : 0 < a) (pos : 0 < T)
    (s : Fin (2*m+1) → ℝ) (ne : ∀ i, s i ≠ 0) :
    let C := fun i => bounceStart B u a (s i)
    let flags := (boardMark B (fun _ => Finset.univ) (C,fun _ => false)).2
    ∃ i, ∃ t ∈ Set.Ioo 0 T, forceError (pulsePath a (s i) T (flags i)) a 0 t ≠ 0 := by
  intro C flags
  obtain ⟨i,miss⟩ := no_common_wait B active unit shape ha s ne pos
  refine ⟨i,?_⟩
  let F := pulsePath a (s i) T (flags i)
  have path := pulse_path B active unit a (s i) pos (flags i)
  by_contra! h
  have zero (t : ℝ) : forceError F a 0 t = 0 := by
    by_cases inside : t ∈ Set.Ioo (0:ℝ) T
    · exact h t inside
    exact (path.2.2 t (by simp only [Set.mem_Ioo,not_and_or,not_lt] at inside; exact inside)).2
  have law : ExchangeLaw F a (drivenMode F a) := by
    refine ⟨fun t => (velocity_deriv F t).congr_deriv ?_,curve_mode_deriv F a 0⟩
    exact sub_eq_zero.mp (zero t)
  have start : wave F 0 = wave (movedBounce a (s i)) 0 :=
    ((blend_ends _ _ pos 0).1 le_rfl).eq_of_nhds
  have ev := (lift_law B F active shape unit law).1
  have eq := (bounce_array_unique B (driveLift B F u a) active unit shape F ev start path.1).2
  apply miss
  rw [← eq]
  exact path.2.1


def totalDrive (f : Profile) (a T : ℝ) :=
  ∫ t in (0:ℝ)..T, |forceError f a 0 t|

theorem acceleration_budget (f : Profile) (a t : ℝ) (bound : wave f t ≤ 1) :
    |Conformal.Inference.acceleration f t| ≤ a^2 + |forceError f a 0 t| := by
  have w : 0 < wave f t := Real.exp_pos _
  have small : |1 - 2*wave f t ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have e : Conformal.Inference.acceleration f t =
      a^2 * wave f t * (1 - 2*wave f t ^ 2) + forceError f a 0 t := by
    unfold forceError curveMode
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg a) w.le)]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg a) w.le) small).trans
    (mul_le_of_le_one_right (sq_nonneg a) bound)

theorem return_budget (f : Profile) (a : ℝ) {T : ℝ} (pos : 0 < T)
    (bound : ∀ t ∈ Set.Icc 0 T, wave f t ≤ 1) (same : wave f T = wave f 0) :
    |velocity f 0| + |velocity f T| ≤ T * a^2 + totalDrive f a T := by
  obtain ⟨r,hr,v⟩ := exists_hasDerivAt_eq_slope (wave f) (velocity f) pos
    (fun z _ => (wave_deriv f z).continuousAt.continuousWithinAt) (fun z _ => wave_deriv f z)
  rw [same,sub_self,zero_div] at v
  have cont : Continuous (Conformal.Inference.acceleration f) := by
    unfold Conformal.Inference.acceleration wave
    exact ((f.d1.differentiable.continuous.pow 2).sub f.d1.d1.differentiable.continuous).mul
      (Real.continuous_exp.comp f.differentiable.continuous.neg)
  have sectionBound (x y : ℝ) (h : x ≤ y) :
      |velocity f y - velocity f x| ≤ ∫ t in x..y, |Conformal.Inference.acceleration f t| := by
    have e := intervalIntegral.norm_integral_le_integral_norm
      (f := Conformal.Inference.acceleration f) (μ := MeasureTheory.volume) h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => velocity_deriv f z) (cont.intervalIntegrable x y)] at e
    simpa [Real.norm_eq_abs] using e
  have e := add_le_add (sectionBound 0 r hr.1.le) (sectionBound r T hr.2.le)
  rw [v,zero_sub,abs_neg,sub_zero,intervalIntegral.integral_add_adjacent_intervals
    (cont.abs.intervalIntegrable 0 r) (cont.abs.intervalIntegrable r T)] at e
  have d := (force_smooth f a 0).continuous.abs
  have l := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) pos.le
    (cont.abs.intervalIntegrable 0 T) ((continuous_const.add d).intervalIntegrable 0 T)
    (fun t ht => acceleration_budget f a t (bound t ht))
  simp only [Pi.add_apply] at l
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 T)
    (d.intervalIntegrable 0 T),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at l
  exact e.trans l

theorem pulse_ceiling (a s T t : ℝ) (flag : Bool) : wave (pulsePath a s T flag) t ≤ 1 := by
  have h (z : ℝ) : 0 ≤ (movedBounce a z).1 t := by
    simp only [movedBounce,bounce,Conformal.Affine.symmetric,neg_neg]
    exact Real.log_nonneg (Real.one_le_cosh _)
  let r := Real.smoothTransition ((3*t-T)/T)
  have lo : 0 ≤ r := Real.smoothTransition.nonneg _
  have hi : r ≤ 1 := Real.smoothTransition.le_one _
  rw [wave,Real.exp_le_one_iff,neg_nonpos]
  let z := T + if flag then -s else s
  change 0 ≤ (movedBounce a s).1 t + r * ((movedBounce a z).1 t - (movedBounce a s).1 t)
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (h s),mul_nonneg lo (h z)]


theorem pulse_speed (a s : ℝ) {T : ℝ} (pos : 0 < T) (flag : Bool) :
    let F := pulsePath a s T flag
    wave F T = wave F 0 ∧ velocity F 0 = velocity (movedBounce a s) 0 ∧
      |velocity F T| = |velocity F 0| := by
  intro F
  let z := T + if flag then -s else s
  have e := blend_ends (movedBounce a s) (movedBounce a z) pos
  have l : wave F =ᶠ[𝓝 0] wave (movedBounce a s) := (e 0).1 le_rfl
  have r : wave F =ᶠ[𝓝 T] wave (movedBounce a z) := (e T).2 le_rfl
  have v := (wave_deriv F 0).deriv.symm.trans (l.deriv_eq.trans (wave_deriv _ _).deriv)
  have w := (wave_deriv F T).deriv.symm.trans (r.deriv_eq.trans (wave_deriv _ _).deriv)
  have shift : T-z = -(if flag then -s else s) := by unfold z; ring
  refine ⟨?_,v,?_⟩
  · rw [r.eq_of_nhds,l.eq_of_nhds,moved_wave,moved_wave,shift]
    cases flag <;> simp
  rw [w,v,moved_speed,moved_speed,shift,zero_sub]
  cases flag
  · rfl
  simp only [velocity,bounce_first,symmetric_first]
  simp [wave,bounce,Conformal.Affine.symmetric,abs_mul,abs_div]

theorem pulse_budget (a s : ℝ) {T : ℝ} (pos : 0 < T) (flag : Bool) :
    2 * |velocity (movedBounce a s) 0| ≤ T * a^2 + totalDrive (pulsePath a s T flag) a T := by
  obtain ⟨same,v,finish⟩ := pulse_speed a s pos flag
  have e := return_budget _ a pos (fun t _ => pulse_ceiling a s T t flag) same
  rwa [finish,v,← two_mul] at e

theorem pulse_duration (a s : ℝ) {T M : ℝ} (pos : 0 < T) (flag : Bool)
    (cap : ∀ t ∈ Set.Icc 0 T, |forceError (pulsePath a s T flag) a 0 t| ≤ M) :
    2 * |velocity (movedBounce a s) 0| ≤ T * (a^2 + M) := by
  have e := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) pos.le
    ((force_smooth (pulsePath a s T flag) a 0).continuous.abs.intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T) cap
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  rw [mul_add]
  exact (pulse_budget a s pos flag).trans (add_le_add_right e _)

theorem drive_square (f : Profile) (a : ℝ) {T : ℝ} (pos : 0 < T) :
    totalDrive f a T ^ 2 ≤ T * ∫ t in (0:ℝ)..T, (forceError f a 0 t)^2 := by
  let D := totalDrive f a T
  let F := forceError f a 0
  have cont : Continuous F := (force_smooth f a 0).continuous
  have e := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun t => (2*T*D) * |F t|) (g := fun t => T^2 * F t ^ 2 + D^2) pos.le
    ((continuous_const.mul cont.abs).intervalIntegrable 0 T)
    (((continuous_const.mul (cont.pow 2)).add continuous_const).intervalIntegrable 0 T)
    (fun t _ => by
      have z := sq_nonneg (T * |F t| - D)
      rw [sub_sq,mul_pow,sq_abs] at z
      linarith)
  rw [intervalIntegral.integral_add (f := fun t => T^2 * F t ^ 2) (g := fun _ => D^2)
    ((continuous_const.mul (cont.pow 2)).intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  change 2*T*D*D ≤ T^2 * (∫ t in (0:ℝ)..T, F t ^ 2) + T * D^2 at e
  change D^2 ≤ T * ∫ t in (0:ℝ)..T, F t ^ 2
  apply le_of_mul_le_mul_left _ pos
  linarith


def squaredDrive (a s T : ℝ) (flag : Bool) :=
  ∫ t in (0:ℝ)..T, (forceError (pulsePath a s T flag) a 0 t)^2

theorem fast_drive (a s : ℝ) {T : ℝ} (pos : 0 < T) (flag : Bool)
    (fast : T*a^2 ≤ |velocity (movedBounce a s) 0|) :
    velocity (movedBounce a s) 0 ^ 2 / T ≤ squaredDrive a s T flag := by
  have e := pulse_budget a s pos flag
  have h : |velocity (movedBounce a s) 0| ≤ totalDrive (pulsePath a s T flag) a T := by
    linarith
  have b := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at b
  rw [div_le_iff₀ pos,mul_comm]
  exact b.trans (drive_square _ a pos)

theorem fast_limit (a s : ℝ) (moving : velocity (movedBounce a s) 0 ≠ 0)
    (flags : ℝ → Bool) :
    Tendsto (fun T => squaredDrive a s T (flags T)) (𝓝[>] 0) atTop := by
  have small : Tendsto (fun T : ℝ => T*a^2) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using e.mul_const (a^2)
  refine tendsto_atTop.2 fun M => ?_
  have h : Tendsto (fun T : ℝ => T*M) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using e.mul_const M
  filter_upwards [self_mem_nhdsWithin,small.eventually (gt_mem_nhds (abs_pos.mpr moving)),
    h.eventually (gt_mem_nhds (sq_pos_of_ne_zero moving))] with T pos fast bound
  change 0 < T at pos
  exact le_trans ((le_div_iff₀ pos).mpr (by rw [mul_comm]; exact bound.le))
    (fast_drive a s pos (flags T) fast.le)


theorem current_duration {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (shape : form B = power B • spatialFrame) {a s T M : ℝ} (ha : 0 < a) (ne : s ≠ 0)
    (pos : 0 < T) (flag : Bool)
    (cap : ∀ t ∈ Set.Icc 0 T, |forceError (pulsePath a s T flag) a 0 t| ≤ M) :
    let j := readColumn B (bounceStart B u a s)
    0 < 2 * |j| / (a^2 + M) ∧ 2 * |j| / (a^2 + M) ≤ T := by
  intro j
  have e := bounce_current B active unit shape ha s ne
  have nz : j ≠ 0 := right_ne_zero_of_mul e.2.ne'
  have nonneg := (abs_nonneg _).trans (cap 0 ⟨le_rfl,pos.le⟩)
  have p : 0 < a^2 + M := by positivity
  refine ⟨by positivity,(div_le_iff₀ p).mpr ?_⟩
  unfold j
  rw [e.1]
  exact pulse_duration a s pos flag cap


/-- Prepare a set of opposing signs and read only the target's switch flag. -/
def challenge (G : Fin m → Finset (Fin m)) (i : Fin m) (S : Finset (Fin m)) :=
  (alignBlank G (fun j => decide (j ∈ S))).2 i

theorem challenge_count (G : Fin m → Finset (Fin m)) (i : Fin m) (S : Finset (Fin m))
    (fixed : i ∉ S) :
    challenge G i S = decide ((G i).card < 2 * (G i ∩ S).card) := by
  have e : (G i).filter (fun j => decide (j ∈ S) ≠ decide (i ∈ S)) = G i ∩ S := by
    ext j
    simp [fixed]
  simp only [challenge,alignBlank,alignStep,Function.comp_apply,followMark,markDissent,
    Bool.false_xor,dissent,e]

theorem challenge_single (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (diff : i ≠ j) (many : 2 ≤ (G i).card) :
    challenge G i {j} = false := by
  rw [challenge_count G i _ (by simpa using diff)]
  have h := Finset.card_le_card (show G i ∩ {j} ⊆ ({j} : Finset (Fin m)) from Finset.inter_subset_right)
  simp only [Finset.card_singleton] at h
  exact decide_eq_false (by omega)

theorem challenge_pivot (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (outside : i ∉ G i) :
    j ∈ G i ↔ ∃ S : Finset (Fin m), i ∉ S ∧ j ∉ S ∧ i ≠ j ∧
      challenge G i S = false ∧ challenge G i (insert j S) = true := by
  constructor
  · intro hj
    have d : i ≠ j := by rintro rfl; contradiction
    have hn := Finset.card_pos.mpr ⟨j,hj⟩
    obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq
      (show (G i).card / 2 ≤ ((G i).erase j).card by
        rw [Finset.card_erase_of_mem hj]; omega)
    have incl := sub.trans (Finset.erase_subset j (G i))
    have no : i ∉ S := fun h => outside (incl h)
    have nj : j ∉ S := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
    refine ⟨S,no,nj,d,?_,?_⟩
    · rw [challenge_count G i S no,Finset.inter_eq_right.mpr incl,sz]
      exact decide_eq_false (by omega)
    · rw [challenge_count G i _ (by simp [d,no]),
        Finset.inter_eq_right.mpr (Finset.insert_subset hj incl),
        Finset.card_insert_of_notMem nj,sz]
      exact decide_eq_true (by omega)
  · rintro ⟨S,no,_,d,h,k⟩
    by_contra miss
    have e : G i ∩ insert j S = G i ∩ S := by
      ext t
      by_cases eq : t = j
      · simp [eq,miss]
      · simp [eq]
    rw [challenge_count G i _ (by simp [d,no]),e,← challenge_count G i S no,h] at k
    contradiction

theorem challenge_identifies (G H : Fin m → Finset (Fin m)) (i : Fin m)
    (g : i ∉ G i) (h : i ∉ H i) :
    (∀ S, i ∉ S → challenge G i S = challenge H i S) ↔ G i = H i := by
  constructor
  · intro eq
    ext j
    rw [challenge_pivot G i j g,challenge_pivot H i j h]
    apply exists_congr
    intro S
    by_cases ok : i ∉ S ∧ i ≠ j
    · rw [eq S ok.1,eq (insert j S) (by simp [ok.1,ok.2])]
    · tauto
  · intro e S fixed
    rw [challenge_count G i S fixed,challenge_count H i S fixed,e]


theorem transcript_bound {X : Type} [Fintype X] {q : ℕ} (report : X → Bits q)
    (exactRead : Function.Injective report) : Fintype.card X ≤ 2^q := by
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective report exactRead

/-- A known group is split at the threshold. One extra input is unknown.
    Each probe starts with the specified signs and a blank flag register. -/
theorem challenge_capacity (G : Fin m → Fin m → Finset (Fin m))
    (i : Fin m) (K C : Finset (Fin m)) (q : ℕ)
    (fixed : i ∉ K) (away : i ∉ C) (fresh : ∀ j ∈ C, j ∉ K)
    (row : ∀ j ∈ C, G j i = insert j K) :
    (∃ S : Fin q → Finset (Fin m), (∀ t, i ∉ S t) ∧
      Function.Injective (fun j : ↥C => fun t =>
        challenge (G j) i (S t))) ↔ C.card ≤ 2^q := by
  constructor
  · rintro ⟨S,_,inj⟩
    simpa using transcript_bound (q := q) _ inj
  intro small
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥C) (β := Bits q) (by simpa [Bits,Fintype.card_fun] using small)
  obtain ⟨A,sub,sz⟩ := Finset.exists_subset_card_eq
    (show (K.card + 1) / 2 ≤ K.card by omega)
  let S := fun t : Fin q => A ∪ C.filter (fun j => ∃ h : j ∈ C, code ⟨j,h⟩ t = true)
  have no : ∀ t, i ∉ S t := by
    intro t
    have na : i ∉ A := fun h => fixed (sub h)
    simp [S,na,away]
  refine ⟨S,no,?_⟩
  have bit (j : ↥C) (t : Fin q) :
      challenge (G j) i (S t) = code j t := by
    have out := fresh j j.property
    have na : j.val ∉ A := fun h => out (sub h)
    have mem : j.val ∈ S t ↔ code j t = true := by simp [S,na,j.property]
    have base : K ∩ S t = A := by
      ext k
      by_cases hk : k ∈ K
      · have nc : k ∉ C := fun h => fresh k h hk
        simp [S,hk,nc]
      · have ka : k ∉ A := fun h => hk (sub h)
        simp [hk,ka]
    rw [challenge_count _ i _ (no t)]
    rw [row j j.property,Finset.card_insert_of_notMem out]
    cases e : code j t
    · have off : j.val ∉ S t := by simp [mem,e]
      have eq : insert j.val K ∩ S t = K ∩ S t := by
        ext k
        by_cases h : k = j.val <;> simp [h,off]
      rw [eq,base,sz]
      exact decide_eq_false (by omega)
    · have on := mem.mpr e
      have eq : insert j.val K ∩ S t = insert j.val (K ∩ S t) := by
        ext k
        by_cases h : k = j.val <;> simp [h,on]
      rw [eq,base,Finset.card_insert_of_notMem na,sz]
      exact decide_eq_true (by omega)
  intro x y same
  apply code.injective
  funext t
  exact (bit x t).symm.trans ((congrFun same t).trans (bit y t))


/-- Copy the single reply before running the internal board backwards. -/
def challengeEcho (G : Fin m → Finset (Fin m)) (i : Fin m)
    (z : (Bits m × Bits m) × Bool) :=
  let out := alignStep G z.1
  ((markDissent G ∘ followMark) out,z.2 ^^ out.2 i)

theorem challenge_echo (G : Fin m → Finset (Fin m)) (i : Fin m) (S : Finset (Fin m)) :
    Function.Involutive (challengeEcho G i) ∧
    let start : Bits m × Bits m := (fun j => decide (j ∈ S),fun _ => false)
    challengeEcho G i (start,false) = (start,challenge G i S) := by
  have undo := (align_inverse G).1
  constructor
  · rintro ⟨z,b⟩
    simp only [challengeEcho,undo z]
    cases b <;> cases (alignStep G z).2 i <;> rfl
  · intro start
    simp only [challengeEcho,undo start,Bool.false_xor]
    rfl


/-- Integrate local normalized null readings in conformal chart time. -/
theorem area_boundary (f : Profile) (c T : ℝ) :
    (∫ t in (0:ℝ)..T, Conformal.area c f (fun _ => t) ray) =
      2*c*(wave f T * velocity f T - wave f 0 * velocity f 0 -
        ∫ t in (0:ℝ)..T, velocity f t ^ 2) := by
  let acc := Conformal.Inference.acceleration f
  have v : Continuous (velocity f) :=
    continuous_iff_continuousAt.mpr fun t => (velocity_deriv f t).continuousAt
  have w : Continuous (wave f) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv f t).continuousAt
  have ac : Continuous acc :=
    ((f.d1.differentiable.continuous.pow 2).sub f.d1.d1.differentiable.continuous).mul w
  have d (t : ℝ) : HasDerivAt (fun r => wave f r * velocity f r)
      (velocity f t ^ 2 + wave f t * acc t) t := by
    rw [sq]
    exact (wave_deriv f t).mul (velocity_deriv f t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) (((v.pow 2).add (w.mul ac)).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (f := fun t => velocity f t ^ 2) (g := fun t => wave f t * acc t) ((v.pow 2).intervalIntegrable 0 T)
    ((w.mul ac).intervalIntegrable 0 T)] at e
  have eq : (fun t => Conformal.area c f (fun _ => t) ray) =
      (fun t => 2*c*(wave f t * acc t)) := by
    funext t
    rw [Conformal.focus _ _ _ _ light,ContactGeometry.normalized]
    unfold acc Conformal.Inference.acceleration wave
    rw [show -2*f.1 t = -f.1 t + -f.1 t by ring,Real.exp_add]
    ring
  rw [eq,intervalIntegral.integral_const_mul,← e]
  ring

theorem return_area (f : Profile) {T : ℝ} (pos : 0 < T) (hc : 0 < c)
    (same : wave f T = wave f 0) (back : velocity f T = velocity f 0)
    (moves : ∃ t ∈ Set.Icc 0 T, velocity f t ≠ 0) :
    (∫ t in (0:ℝ)..T, Conformal.area c f (fun _ => t) ray) < 0 := by
  obtain ⟨r,hr,nz⟩ := moves
  have v : Continuous (velocity f) :=
    continuous_iff_continuousAt.mpr fun t => (velocity_deriv f t).continuousAt
  have p := intervalIntegral.integral_pos pos (v.pow 2).continuousOn
    (fun t _ => sq_nonneg _) ⟨r,hr,sq_pos_of_ne_zero nz⟩
  rw [area_boundary,same,back,sub_self,zero_sub]
  exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos p)

theorem challenge_return (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (diff : i ≠ j) (many : 2 ≤ (G i).card) (a s : ℝ) {T : ℝ} (pos : 0 < T) :
    let F := pulsePath a s T (challenge G i {j})
    wave F T = wave F 0 ∧ velocity F T = velocity F 0 ∧
      velocity F 0 = velocity (movedBounce a s) 0 := by
  rw [challenge_single G i j diff many]
  intro F
  have h := pulse_speed a s pos false
  refine ⟨h.1,?_,h.2.1⟩
  have r : wave F =ᶠ[𝓝 T] wave (movedBounce a (T+s)) :=
    (blend_ends (movedBounce a s) (movedBounce a (T+s)) pos T).2 le_rfl
  have e := (wave_deriv F T).deriv.symm.trans (r.deriv_eq.trans (wave_deriv _ _).deriv)
  rw [e,show velocity F 0 = _ from h.2.1,moved_speed,moved_speed]
  simp


theorem challenge_gap (seed : Fin n → ℝ) {steps : ℝ → ℕ} {L : ℝ → ℝ}
    (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (diff : i ≠ j) (many : 2 ≤ (G i).card) (a s : ℝ) {T : ℝ} (pos : 0 < T)
    (moving : velocity (movedBounce a s) 0 ≠ 0)
    {u : Fin n → ℝ} (active : 0 < power B) (unit : unitHidden B u)
    (long : Tendsto steps (𝓝[≠] 0) atTop) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (hc : 0 < c) (he : 0 < η) :
    let F := pulsePath a s T (challenge G i {j})
    GateHistory B initial seed F steps depth L →
      currentSlice (driveLift B F u a) T = currentSlice (driveLift B F u a) 0 ∧
      (∫ t in (0:ℝ)..T, 2 * velocity F t * forceError F a 0 t) = 0 ∧
      η * (∫ t in (0:ℝ)..T, Conformal.area c F (fun _ => t) ray) < 0 ∧
      0 < ∫ t in (0:ℝ)..T, L t := by
  intro F obs
  obtain ⟨same,back,start⟩ := challenge_return G i j diff many a s pos
  have neg := return_area F pos hc same back ⟨0,⟨le_rfl,pos.le⟩,fun h => moving (start.symm.trans h)⟩
  refine ⟨?_,pulse_work B active unit a s pos _,mul_neg_of_pos_of_neg he neg,?_⟩
  · have ends := pulse_path B active unit a s pos (challenge G i {j})
    exact ends.2.1.trans (Eq.trans (by rw [challenge_single G i j diff many]; rfl) ends.1.symm)
  have read := (history_iff B initial seed F long deep).mp obs
  have w : Continuous (wave F) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv F t).continuousAt
  have cont : Continuous L := by
    rw [funext read]
    exact (w.pow 2).mul continuous_const
  have p (t : ℝ) : 0 < L t := by
    rw [read]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) active
  exact intervalIntegral.integral_pos pos cont.continuousOn
    (fun t _ => (p t).le) ⟨0,⟨le_rfl,pos.le⟩,p 0⟩


/-- Change one whole component. Its internal relative signs are untouched. -/
theorem hidden_switch (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (edge : Fin m → Fin m → Prop) (outside : i ∉ G i) (member : j ∈ G i)
    (apart : ¬ Relation.EqvGen edge j i) :
    let turn := fun x => componentFlip edge j x true
    Function.Involutive turn ∧
    (∀ x, directionRecord edge (fun _ => False) (turn x) =
      directionRecord edge (fun _ => False) x) ∧
    ∃ x, turn x i = x i ∧ dissent G x i = false ∧ dissent G (turn x) i = true := by
  intro turn
  refine ⟨?_,fun x => component_hidden edge _ j (by simp) x true,?_⟩
  · intro x
    funext k
    by_cases h : Relation.EqvGen edge j k <;> simp [turn,componentFlip,h]
  obtain ⟨S,off,_,diff,low,high⟩ := (challenge_pivot G i j outside).mp member
  rw [challenge_count G i S off,decide_eq_false_iff_not] at low
  rw [challenge_count G i _ (by simp [off,diff]),decide_eq_true_eq] at high
  let x := fun k => if Relation.EqvGen edge j k then false else decide (k ∈ S)
  have xi : x i = false := by simp [x,apart,off]
  have yi : turn x i = x i := by simp [turn,componentFlip,apart]
  refine ⟨x,yi,?_,?_⟩
  · have sub : (G i).filter (fun k => x k ≠ x i) ⊆ G i ∩ S := by
      intro k h
      obtain ⟨g,b⟩ := Finset.mem_filter.mp h
      refine Finset.mem_inter.mpr ⟨g,?_⟩
      by_contra miss
      rw [xi] at b
      simp [x,miss] at b
    exact decide_eq_false (by have := Finset.card_le_card sub; omega)
  · have sub : G i ∩ insert j S ⊆ (G i).filter (fun k => turn x k ≠ turn x i) := by
      intro k h
      obtain ⟨g,b⟩ := Finset.mem_inter.mp h
      refine Finset.mem_filter.mpr ⟨g,?_⟩
      rw [yi,xi]
      by_cases p : Relation.EqvGen edge j k
      · simp [turn,componentFlip,x,p]
      have ne : k ≠ j := by rintro rfl; exact p (.refl _)
      have mem := (Finset.mem_insert.mp b).resolve_left ne
      simp [turn,componentFlip,x,p,mem]
    exact decide_eq_true (by have := Finset.card_le_card sub; omega)

/-- No ordering of the comparisons is supplied. -/
theorem response_geometry (G : Fin m → Finset (Fin m)) (i : Fin m)
    (edge : Fin m → Fin m → Prop) (outside : i ∉ G i) :
    Function.FactorsThrough (fun x => dissent G x i)
      (directionRecord edge (fun _ => False)) ↔
      ∀ j ∈ G i, Relation.EqvGen edge j i := by
  constructor
  · intro factors j hj
    by_contra apart
    obtain ⟨_,blind,x,_,low,high⟩ := hidden_switch G i j edge outside hj apart
    exact Bool.false_ne_true (low.symm.trans ((factors (blind x).symm).trans high))
  intro connected x y same
  have eq : (G i).filter (fun j => x j ≠ x i) = (G i).filter (fun j => y j ≠ y i) := by
    apply Finset.filter_congr
    intro j hj
    have e := ((record_components edge _ x y).mp same).1 j i (connected j hj)
    revert e
    cases x j <;> cases x i <;> cases y j <;> cases y i <;> decide
  simp only [dissent,eq]


/-- A switch selects a phase reversal. This coupling is a model input. -/
def responsePhase (b : Bool) (ρ : DensityMatrix Qubit) :=
  if b then unitaryConjDensity (flip_unit (-1)) ρ else ρ

theorem response_undo (b : Bool) (ρ : DensityMatrix Qubit) :
    responsePhase b (responsePhase b ρ) = ρ := by
  cases b
  · rfl
  apply DensityMatrix.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [responsePhase,unitaryConjDensity,unitaryConj,signFlip,diagonal_conjTranspose,
      mul_diagonal,diagonal_mul]

theorem response_average (c : Bool) (ρ : DensityMatrix Qubit) :
    mixDensity ProbDist.uniform (fun b => responsePhase c (responsePhase b ρ)) =
      pinchDensity id ρ := by
  apply DensityMatrix.ext
  ext i j
  simp only [mixDensity,Fintype.sum_bool,ProbDist.uniform,Fintype.card_bool,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pinchDensity_mat,pinch_apply]
  cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [responsePhase,unitaryConjDensity,unitaryConj,signFlip,diagonal_conjTranspose,
      mul_diagonal,diagonal_mul] <;> ring

abbrev ComparisonView (m : ℕ) := (Fin m → Fin m → Bool) × Bits m

theorem response_reset (G : Fin m → Finset (Fin m)) (i : Fin m)
    (edge : Fin m → Fin m → Prop) (outside : i ∉ G i)
    (law : ProbDist (Bits m)) (full : ∀ x, 0 < law.prob x) (bath : ThermalBath) :
    RecordRecovery.ClearGiven bath law (fun x => dissent G x i)
      (directionRecord edge (fun _ => False)) false 0 ↔
      ∀ j ∈ G i, Relation.EqvGen edge j i := by
  rw [RecordRecovery.predict_iff,← response_geometry G i edge outside]
  exact ⟨fun h x y => h x y (full x) (full y),fun h _ _ _ _ e => h e⟩

theorem response_correct (G : Fin m → Finset (Fin m)) (i : Fin m)
    (edge : Fin m → Fin m → Prop) (outside : i ∉ G i)
    (connected : ∀ j ∈ G i, Relation.EqvGen edge j i) :
    ∃ correct : ComparisonView m → Bool, ∀ x (ρ : DensityMatrix Qubit),
      responsePhase (correct (directionRecord edge (fun _ => False) x))
        (responsePhase (dissent G x i) ρ) = ρ := by
  let view := directionRecord edge (fun _ => False)
  let bit := fun x => dissent G x i
  have h : Function.FactorsThrough bit view := (response_geometry G i edge outside).mpr connected
  refine ⟨Function.extend view bit (fun _ => false),fun x ρ => ?_⟩
  have e := congrFun (h.extend_comp (fun _ => false)) x
  exact (congrArg (fun b => responsePhase b (responsePhase (bit x) ρ)) e).trans
    (response_undo _ _)

theorem hidden_dephase (G : Fin m → Finset (Fin m)) (i j : Fin m)
    (edge : Fin m → Fin m → Prop) (outside : i ∉ G i) (member : j ∈ G i)
    (apart : ¬ Relation.EqvGen edge j i) (bath : ThermalBath) :
    let view := directionRecord edge (fun _ => False)
    ∃ pair : Bool → Bits m,
      (∀ b, pair b i = pair false i ∧ view (pair b) = view (pair false)) ∧
      (∀ b, dissent G (pair b) i = b) ∧
      (∀ (correct : ComparisonView m → Bool) (ρ : DensityMatrix Qubit),
        mixDensity ProbDist.uniform (fun b => responsePhase (correct (view (pair b)))
          (responsePhase (dissent G (pair b) i) ρ)) = pinchDensity id ρ) ∧
      ∀ (law : ProbDist Bool) (Q : ℝ),
        RecordRecovery.ClearGiven bath law (fun b => dissent G (pair b) i)
          (fun b => view (pair b)) false Q ↔ bath.kT * shannonEntropy law ≤ Q := by
  intro view
  obtain ⟨_,blind,x,same,low,high⟩ := hidden_switch G i j edge outside member apart
  let pair := fun b : Bool => if b then componentFlip edge j x true else x
  have fixed (b : Bool) : view (pair b) = view x := by cases b; rfl; exact blind x
  have reply (b : Bool) : dissent G (pair b) i = b := by cases b; exact low; exact high
  refine ⟨pair,fun b => ⟨?_,fixed b⟩,reply,?_,?_⟩
  · cases b; rfl; exact same
  · intro correct ρ
    simp_rw [fixed,reply]
    exact response_average _ _
  intro law Q
  have inj : Function.Injective (fun b : Bool => (b,view x)) := fun _ _ e => congrArg Prod.fst e
  simp_rw [fixed,reply]
  rw [RecordRecovery.clear_given_iff,shannonEntropy_push_of_injective inj,
    pushDist_const,shannonEntropy_pointMass,sub_zero]


theorem response_coherence (law : ProbDist Bool) (ρ : DensityMatrix Qubit) :
    (mixDensity law (fun b => responsePhase b ρ)).mat 1 0 =
      ((law.prob false - law.prob true : ℝ) : ℂ) * ρ.mat 1 0 := by
  norm_num [mixDensity,Fintype.sum_bool,responsePhase,unitaryConjDensity,unitaryConj,
    signFlip,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  ring

theorem response_symmetry (law : ProbDist Bool) (ρ : DensityMatrix Qubit)
    (coherent : ρ.mat 1 0 ≠ 0) :
    mixDensity law (fun b => responsePhase b ρ) = pinchDensity id ρ ↔
      law.prob false = law.prob true := by
  constructor
  · intro eq
    have e := response_coherence law ρ
    rw [eq,pinchDensity_mat,pinch_apply,ite_eq_right (by decide : id (1 : Qubit) ≠ id 0)] at e
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp e.symm).resolve_right coherent))
  intro same
  have total := law.sum_eq_one
  rw [Fintype.sum_bool] at total
  have uniform : law = ProbDist.uniform := by
    have p : law.prob = (ProbDist.uniform (Ω := Bool)).prob := by
      funext b
      cases b <;> norm_num [ProbDist.uniform] <;> linarith
    exact (show ∀ x y : ProbDist Bool, x.prob = y.prob → x = y by
      rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e; cases e; rfl) _ _ p
  rw [uniform]
  exact response_average false ρ


theorem symmetric_reply {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
    (law : ProbDist X) (turn : X → X) (undo : Function.Involutive turn)
    (sym : ∀ x, law.prob (turn x) = law.prob x) (view : X → V) (bit : X → Bool)
    (blind : ∀ x, view (turn x) = view x) (flip : ∀ x, bit (turn x) = !bit x) :
    pushDist (fun x => (bit x,view x)) law = ProbDist.uniform.prod (pushDist view law) := by
  let e : X ≃ X := ⟨turn,turn,undo,undo⟩
  let p := pushDist (fun x => (bit x,view x)) law
  have same (v : V) : p.prob (true,v) = p.prob (false,v) := by
    unfold p
    rw [pushDist_prob,pushDist_prob,Finset.sum_filter,Finset.sum_filter,
      ← Equiv.sum_comp e (fun x => if (bit x,view x) = (true,v) then law.prob x else 0)]
    have ev (x : X) : e x = turn x := rfl
    simp [ev,sym,blind,flip]
  have total (v : V) : p.prob (true,v) + p.prob (false,v) = (pushDist view law).prob v := by
    unfold p
    simp only [pushDist_prob,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases bit x <;> simp
  change p = _
  ext ⟨b,v⟩
  cases b <;> norm_num [ProbDist.prod,ProbDist.uniform] <;> linarith [same v,total v]

theorem single_reply (i j : Fin m) (edge : Fin m → Fin m → Prop)
    (apart : ¬ Relation.EqvGen edge j i) (law : ProbDist (Bits m))
    (sym : ∀ x, law.prob (componentFlip edge j x true) = law.prob x)
    (bath : ThermalBath) (Q : ℝ) :
    let view := directionRecord edge (fun _ => False)
    let bit := fun x => dissent (fun _ => {j}) x i
    pushDist (fun x => (bit x,view x)) law = ProbDist.uniform.prod (pushDist view law) ∧
    (RecordRecovery.ClearGiven bath law bit view false Q ↔ bath.kT * Real.log 2 ≤ Q) ∧
    ∀ (correct : Bool) (ρ : DensityMatrix Qubit),
      mixDensity (pushDist bit law) (fun b => responsePhase correct (responsePhase b ρ)) =
        pinchDensity id ρ := by
  intro view bit
  have diff : i ≠ j := by rintro rfl; exact apart (.refl _)
  have h := hidden_switch (fun _ => {j}) i j edge (by simpa using diff) (by simp) apart
  have flip (x : Bits m) : bit (componentFlip edge j x true) = !bit x := by
    have eq (z : Bits m) : bit z = decide (z j ≠ z i) := by
      by_cases same : z j = z i <;> simp [bit,dissent,Finset.filter_singleton,same]
    rw [eq,eq]
    simp only [componentFlip,ite_eq_left (Relation.EqvGen.refl j),ite_eq_right apart]
    cases x j <;> cases x i <;> decide
  have joint := symmetric_reply law _ h.1 sym view bit h.2.1 flip
  refine ⟨joint,?_,?_⟩
  · rw [RecordRecovery.clear_given_iff,joint,shannonEntropy_prod,add_sub_cancel_right,
      shannonEntropy_uniform,Fintype.card_bool]
    norm_num
  intro correct ρ
  have fst := congrArg (pushDist Prod.fst) joint
  rw [pushDist_pushDist] at fst
  have uniform : pushDist bit law = ProbDist.uniform := fst.trans (fstDist_prod _ _)
  rw [uniform]
  exact response_average _ _


section EnergySwitch
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The nonidentity branch respects the energy observable. Applying it
twice restores every amplitude up to the same global phase. -/
structure EnergySwitch (E : J → ℝ) (U : Matrix J J ℂ) : Prop where
  unit : Uᴴ * U = 1
  conserve : U * diagonal (fun i => (E i : ℂ)) = diagonal (fun i => (E i : ℂ)) * U
  twice : ∃ z : ℂ, U * U = diagonal (fun _ => z)

variable {E : J → ℝ} {U : Matrix J J ℂ}

theorem switch_diagonal (simple : Function.Injective E) (h : EnergySwitch E U) :
    U = diagonal (fun i => U i i) := by
  ext i j
  by_cases eq : i = j
  · subst j; simp
  have a := congrFun (congrFun h.conserve i) j
  rw [mul_diagonal,diagonal_mul,mul_comm _ (U i j)] at a
  exact ((mul_eq_mul_left_iff.mp a).resolve_left
    (fun p => eq (simple (Complex.ofReal_injective p.symm)))).trans
      (diagonal_apply_ne _ eq).symm

theorem switch_relative (simple : Function.Injective E) (h : EnergySwitch E U) (i j : J) :
    U i i = U j j ∨ U i i = -U j j := by
  obtain ⟨z,hz⟩ := h.twice
  have e (k : J) : U k k * U k k = z := by
    have d := congrFun (congrFun hz k) k
    rw [switch_diagonal simple h] at d
    simpa only [diagonal_mul,diagonal_apply_eq] using d
  exact mul_self_eq_mul_self_iff.mp ((e i).trans (e j).symm)

theorem switch_entry (simple : Function.Injective E) (h : EnergySwitch E U)
    (ρ : Matrix J J ℂ) (i j : J) :
    unitaryConj U ρ i j = if U i i = U j j then ρ i j else -ρ i j := by
  have one := congrFun (congrFun h.unit j) j
  rw [switch_diagonal simple h,diagonal_conjTranspose,diagonal_mul,diagonal_apply_eq,
    Pi.star_apply,one_apply_eq] at one
  unfold unitaryConj
  conv => lhs; rw [switch_diagonal simple h,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply]
  split
  next same => rw [same]; linear_combination ρ i j * one
  next ne => rw [(switch_relative simple h i j).resolve_left ne]; linear_combination -ρ i j * one


theorem switch_sectors (simple : Function.Injective E) (h : EnergySwitch E U) (base : J) :
    ∃ block : J → Bool, (∀ i j, block i = block j ↔ U i i = U j j) ∧
      ∀ ρ : DensityMatrix J,
        mixDensity ProbDist.uniform (fun b : Bool => if b then unitaryConjDensity h.unit ρ else ρ)
          = pinchDensity block ρ := by
  let block := fun i => decide (U i i = U base base)
  have same (i j : J) : block i = block j ↔ U i i = U j j := by
    constructor
    · intro eq
      by_cases a : U i i = U base base
      · have b : U j j = U base base := of_decide_eq_true (eq.symm.trans (decide_eq_true a))
        exact a.trans b.symm
      have b : U j j ≠ U base base := fun p => a (of_decide_eq_true (eq.trans (decide_eq_true p)))
      exact ((switch_relative simple h i base).resolve_left a).trans
        ((switch_relative simple h j base).resolve_left b).symm
    · intro eq; simp [block,eq]
  refine ⟨block,same,fun ρ => ?_⟩
  apply DensityMatrix.ext
  ext i j
  simp only [mixDensity,Fintype.sum_bool,ProbDist.uniform,Fintype.card_bool,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pinchDensity_mat,pinch_apply,
    Bool.false_eq_true,↓reduceIte,unitaryConjDensity,switch_entry simple h,same]
  split <;> norm_num; ring

theorem qubit_switch {E : Qubit → ℝ} {U : Matrix Qubit Qubit ℂ}
    (simple : Function.Injective E) (h : EnergySwitch E U)
    (visible : ∃ ρ : DensityMatrix Qubit, unitaryConjDensity h.unit ρ ≠ ρ)
    (ρ : DensityMatrix Qubit) :
    unitaryConjDensity h.unit ρ = responsePhase true ρ := by
  have ne : U 0 0 ≠ U 1 1 := by
    intro eq
    obtain ⟨σ,diff⟩ := visible
    apply diff
    apply DensityMatrix.ext
    ext i j
    change unitaryConj U σ.mat i j = _
    rw [switch_entry simple h]
    fin_cases i <;> fin_cases j <;> simp [eq]
  apply DensityMatrix.ext
  ext i j
  change unitaryConj U ρ.mat i j = _
  rw [switch_entry simple h]
  fin_cases i <;> fin_cases j <;>
    norm_num [ne,Ne.symm ne,responsePhase,unitaryConjDensity,unitaryConj,signFlip,
      diagonal_conjTranspose,mul_diagonal,diagonal_mul]


variable {q : ℕ}

noncomputable def switchReads (W : Fin q → Matrix J J ℂ) : List (Fin q) → Matrix J J ℂ → Matrix J J ℂ
  | [], R => R
  | k :: ks, R =>
    let S := switchReads W ks R
    (2 : ℂ)⁻¹ • (S + unitaryConj (W k) S)

theorem switch_reads_entry (simple : Function.Injective E) (W : Fin q → Matrix J J ℂ)
    (h : ∀ k, EnergySwitch E (W k)) (ks : List (Fin q)) (R : Matrix J J ℂ) (i j : J) :
    switchReads W ks R i j =
      if ∀ k ∈ ks, W k i i = W k j j then R i j else 0 := by
  induction ks with
  | nil => simp [switchReads]
  | cons k ks ih =>
    simp only [switchReads,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
      switch_entry simple (h k),ih,List.forall_mem_cons]
    by_cases e : W k i i = W k j j
    · simp [e]; ring
    simp [e]

def signBlock (b : J → Bool) : Matrix J J ℂ :=
  diagonal (fun i => if b i then -1 else 1)

theorem sign_switch (E : J → ℝ) (b : J → Bool) : EnergySwitch E (signBlock b) := by
  constructor
  · ext i j
    by_cases e : i = j
    · subst j; cases h : b i <;> simp [signBlock,diagonal_conjTranspose,h]
    simp [signBlock,diagonal_conjTranspose,e]
  · simp [signBlock,diagonal_mul_diagonal,mul_comm]
  · refine ⟨1,?_⟩
    rw [signBlock,diagonal_mul_diagonal]
    congr 1
    funext i
    cases b i <;> simp

theorem switch_capacity [Nonempty J] (simple : Function.Injective E) (q : ℕ) :
    (∃ W : Fin q → Matrix J J ℂ, (∀ k, EnergySwitch E (W k)) ∧
      ∀ ks : List (Fin q), (∀ k, k ∈ ks) → ∀ R : Matrix J J ℂ,
        switchReads W ks R = pinch id R) ↔ Fintype.card J ≤ 2^q := by
  constructor
  · rintro ⟨W,h,read⟩
    let base := Classical.arbitrary J
    choose block eq _ using fun k => switch_sectors simple (h k) base
    apply transcript_bound (q := q) (fun i k => block k i)
    intro i j same
    by_contra ne
    let ks := (Finset.univ : Finset (Fin q)).toList
    let R : Matrix J J ℂ := Matrix.of fun _ _ => 1
    have e := switch_reads_entry simple W h ks R i j
    have agree (k : Fin q) (_ : k ∈ ks) := (eq k i j).mp (congrFun same k)
    rw [read ks (by simp [ks]),pinch_apply,ite_eq_left agree] at e
    simp [ne,R] at e
  intro small
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (α := J) (β := Fin q → Bool) (by simpa [Fintype.card_fun] using small)
  let W := fun k => signBlock (fun i => code i k)
  have h (k : Fin q) : EnergySwitch E (W k) := sign_switch E _
  refine ⟨W,h,fun ks cover R => ?_⟩
  ext i j
  rw [switch_reads_entry simple W h,pinch_apply]
  have eq : (∀ k ∈ ks, W k i i = W k j j) ↔ i = j := by
    refine ⟨fun same => code.injective ?_,by rintro rfl; simp⟩
    funext k
    have a := same k (cover k)
    simp only [W,signBlock,diagonal_apply_eq] at a
    cases hi : code i k <;> cases hj : code j k <;> first | rfl | norm_num [hi,hj] at a
  simp [eq]

theorem energy_reply {E : Qubit → ℝ} {U : Matrix Qubit Qubit ℂ}
    (simple : Function.Injective E) (h : EnergySwitch E U)
    (visible : ∃ ρ : DensityMatrix Qubit, unitaryConjDensity h.unit ρ ≠ ρ)
    (i j : Fin m) (edge : Fin m → Fin m → Prop)
    (apart : ¬ Relation.EqvGen edge j i) (law : ProbDist (Fin m → Bool))
    (sym : ∀ x, law.prob (componentFlip edge j x true) = law.prob x)
    (bath : ThermalBath) (Q : ℝ) :
    let view := directionRecord edge (fun _ => False)
    let bit := fun x => dissent (fun _ => {j}) x i
    (RecordRecovery.ClearGiven bath law bit view false Q ↔ bath.kT * Real.log 2 ≤ Q) ∧
    ∀ ρ : DensityMatrix Qubit,
      mixDensity (pushDist bit law) (fun b => if b then unitaryConjDensity h.unit ρ else ρ)
        = pinchDensity id ρ := by
  intro view bit
  have link := single_reply i j edge apart law sym bath Q
  refine ⟨link.2.1,fun ρ => ?_⟩
  have eq : (fun b : Bool => if b then unitaryConjDensity h.unit ρ else ρ) =
      fun b => responsePhase false (responsePhase b ρ) := by
    funext b
    cases b
    · rfl
    exact qubit_switch simple h visible ρ
  rw [eq]
  exact link.2.2 false ρ

end EnergySwitch


section JointSwitch
variable {m q : ℕ}
open ThermalDigits.PairBalance.Supply

def relativeSigns (i : Fin m) (sites : Fin q → Fin m) (x : Bits m) : Bits q :=
  fun k => x (sites k) ^^ x i

noncomputable def turnGroup (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m)
    (b : Bits q) (x : Bits m) : Bits m :=
  fun j => x j ^^ decide (∃ k, b k = true ∧ Relation.EqvGen edge (sites k) j)

theorem turn_group (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m)
    (b : Bits q) :
    Function.Involutive (turnGroup edge sites b) ∧
    ∀ x, directionRecord edge (fun _ => False) (turnGroup edge sites b x) =
      directionRecord edge (fun _ => False) x := by
  constructor
  · intro x
    funext j
    simp [turnGroup]
  intro x
  apply (record_components edge _ _ _).mpr
  refine ⟨?_,by simp⟩
  intro i j path
  have e : (∃ k, b k = true ∧ Relation.EqvGen edge (sites k) i) ↔
      ∃ k, b k = true ∧ Relation.EqvGen edge (sites k) j := by
    constructor
    · rintro ⟨k,h,p⟩; exact ⟨k,h,.trans _ _ _ p path⟩
    rintro ⟨k,h,p⟩
    exact ⟨k,h,.trans _ _ _ p (.symm _ _ path)⟩
  simp [turnGroup,e,Bool.xor_comm]

theorem turn_word (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m) (i : Fin m)
    (apart : ∀ k, ¬ Relation.EqvGen edge (sites k) i)
    (sep : ∀ k l, Relation.EqvGen edge (sites k) (sites l) → k = l)
    (b : Bits q) (x : Bits m) :
    relativeSigns i sites (turnGroup edge sites b x) =
      fun k => relativeSigns i sites x k ^^ b k := by
  funext k
  have e : (∃ l, b l = true ∧ Relation.EqvGen edge (sites l) (sites k)) ↔ b k = true := by
    constructor
    · rintro ⟨l,h,p⟩; exact sep l k p ▸ h
    intro h; exact ⟨k,h,.refl _⟩
  simp [relativeSigns,turnGroup,e,apart,Bool.xor_comm,Bool.xor_left_comm]

theorem joint_uniform (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m) (i : Fin m)
    (apart : ∀ k, ¬ Relation.EqvGen edge (sites k) i)
    (sep : ∀ k l, Relation.EqvGen edge (sites k) (sites l) → k = l)
    (law : ProbDist (Bits m))
    (sym : ∀ b x, law.prob (turnGroup edge sites b x) = law.prob x) :
    let view := directionRecord edge (fun _ => False)
    pushDist (fun x => (relativeSigns i sites x,view x)) law =
      ProbDist.uniform.prod (pushDist view law) := by
  intro view
  let word := relativeSigns i sites
  let p := pushDist (fun x => (word x,view x)) law
  have same (a b : Bits q) (v : ComparisonView m) : p.prob (a,v) = p.prob (b,v) := by
    let mask := fun k => a k ^^ b k
    let turn := turnGroup edge sites mask
    have h := turn_group edge sites mask
    let e : Bits m ≃ Bits m := ⟨turn,turn,h.1,h.1⟩
    have agree (x : Bits m) : word (e x) = a ↔ word x = b := by
      change relativeSigns i sites (turnGroup edge sites mask x) = a ↔ _
      rw [turn_word edge sites i apart sep]
      constructor
      · intro eq
        funext k
        have hk := congrFun eq k
        change (word x k ^^ (a k ^^ b k)) = a k at hk
        revert hk
        cases word x k <;> cases a k <;> cases b k <;> decide
      intro eq
      funext k
      change (word x k ^^ (a k ^^ b k)) = a k
      rw [eq]
      cases a k <;> cases b k <;> decide
    unfold p
    rw [pushDist_prob,pushDist_prob,Finset.sum_filter,Finset.sum_filter,
      ← Equiv.sum_comp e (fun x => if (word x,view x) = (a,v) then law.prob x else 0)]
    have blind (x) : view (e x) = view x := h.2 x
    have inv (x) : law.prob (e x) = law.prob x := sym mask x
    simp [agree,blind,inv]
  change p = _
  ext ⟨a,v⟩
  have total : (pushDist view law).prob v = (Fintype.card (Bits q) : ℝ) * p.prob (a,v) := by
    have e : pushDist Prod.snd p = pushDist view law := by
      unfold p
      rw [pushDist_pushDist]; rfl
    rw [← e,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
    simp [fun b => same b a v]
  change p.prob (a,v) = (Fintype.card (Bits q) : ℝ)⁻¹ * (pushDist view law).prob v
  rw [total,inv_mul_cancel_left₀ (by positivity)]

variable {J : Type} [Fintype J] [DecidableEq J]

def wordPhase (a b : Bits q) : ℂ := ∏ k, if a k && b k then -1 else 1

theorem word_real (a b : Bits q) : wordPhase a b = 1 ∨ wordPhase a b = -1 := by
  apply mul_self_eq_mul_self_iff.mp
  rw [wordPhase,← Finset.prod_mul_distrib]
  rw [mul_one]
  apply Finset.prod_eq_one
  intro k _
  split <;> simp

def wordUnit (code : J → Bits q) (b : Bits q) :=
  diagonal (fun j => wordPhase (code j) b)

theorem word_switch (E : J → ℝ) (code : J → Bits q) (b : Bits q) :
    EnergySwitch E (wordUnit code b) := by
  have eq : wordUnit code b = signBlock (fun i => decide (wordPhase (code i) b = -1)) := by
    unfold wordUnit signBlock
    congr 1
    funext j
    rcases word_real (code j) b with h|h <;> norm_num [h]
  rw [eq]
  exact sign_switch E _

def toggleBit (k : Fin q) (b : Bits q) : Bits q :=
  fun l => if l = k then !b l else b l

theorem word_toggle (a b : Bits q) (k : Fin q) :
    wordPhase a (toggleBit k b) = if a k then -wordPhase a b else wordPhase a b := by
  let f := fun (x : Bits q) (l : Fin q) => if a l && x l then (-1 : ℂ) else 1
  have split (x : Bits q) : wordPhase a x = (∏ l ∈ Finset.univ.erase k, f x l) * f x k :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
  have eq : (∏ l ∈ Finset.univ.erase k, f (toggleBit k b) l) =
      ∏ l ∈ Finset.univ.erase k, f b l := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [f,toggleBit,(Finset.mem_erase.mp hl).1]
  rw [split,eq,split b]
  cases ha : a k <;> cases hb : b k <;> simp [f,toggleBit,ha,hb]

theorem word_cancel (a c : Bits q) (ne : a ≠ c) :
    ∑ b : Bits q, wordPhase a b * wordPhase c b = 0 := by
  obtain ⟨k,diff⟩ := Function.ne_iff.mp ne
  have undo : Function.Involutive (toggleBit k) := by
    intro b
    funext l
    by_cases h : l = k <;> simp [toggleBit,h]
  let e : Bits q ≃ Bits q := ⟨toggleBit k,toggleBit k,undo,undo⟩
  have neg (b : Bits q) : wordPhase a (e b) * wordPhase c (e b) =
      -(wordPhase a b * wordPhase c b) := by
    change wordPhase a (toggleBit k b) * wordPhase c (toggleBit k b) = _
    rw [word_toggle,word_toggle]
    revert diff
    cases a k <;> cases c k <;> simp
  have eq := e.sum_comp (fun b => wordPhase a b * wordPhase c b)
  simp_rw [neg,Finset.sum_neg_distrib] at eq
  exact neg_eq_self.mp eq

theorem word_average (E : J → ℝ) (code : J → Bits q) (ρ : DensityMatrix J) :
    mixDensity ProbDist.uniform (fun b => unitaryConjDensity (word_switch E code b).unit ρ) =
      pinchDensity code ρ := by
  apply DensityMatrix.ext
  ext i j
  have entry (b : Bits q) : unitaryConj (wordUnit code b) ρ.mat i j =
      (wordPhase (code i) b * wordPhase (code j) b) * ρ.mat i j := by
    rw [unitaryConj,wordUnit,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply]
    rcases word_real (code j) b with h|h <;> simp [h]
  simp only [mixDensity,unitaryConjDensity,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    entry,pinchDensity_mat,pinch_apply]
  by_cases same : code i = code j
  · have one (b : Bits q) : wordPhase (code j) b * wordPhase (code j) b = 1 := by
      rcases word_real (code j) b with h|h <;> simp [h]
    simp only [same,one,one_mul,ite_true,← Finset.sum_mul,← Complex.ofReal_sum,
      ProbDist.sum_eq_one,Complex.ofReal_one]
  simp only [ProbDist.uniform,← Finset.mul_sum,← Finset.sum_mul,word_cancel _ _ same,
    zero_mul,mul_zero,ite_eq_right same]

theorem component_channel (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m) (i : Fin m)
    (apart : ∀ k, ¬ Relation.EqvGen edge (sites k) i)
    (sep : ∀ k l, Relation.EqvGen edge (sites k) (sites l) → k = l)
    (law : ProbDist (Bits m))
    (sym : ∀ b x, law.prob (turnGroup edge sites b x) = law.prob x)
    (bath : ThermalBath) (Q : ℝ) (E : J → ℝ) (code : J → Bits q) :
    let view := directionRecord edge (fun _ => False)
    let word := relativeSigns i sites
    (RecordRecovery.ClearGiven bath law word view (fun _ => false) Q ↔
      bath.kT * (q * Real.log 2) ≤ Q) ∧
    ∀ ρ : DensityMatrix J,
      mixDensity (pushDist word law) (fun b => unitaryConjDensity (word_switch E code b).unit ρ) =
        pinchDensity code ρ := by
  intro view word
  have joint := joint_uniform edge sites i apart sep law sym
  constructor
  · rw [RecordRecovery.clear_given_iff,joint,shannonEntropy_prod,add_sub_cancel_right,
      shannonEntropy_uniform]
    simp [Bits,Real.log_pow]
  intro ρ
  have fst := congrArg (pushDist Prod.fst) joint
  rw [pushDist_pushDist] at fst
  have uniform : pushDist word law = ProbDist.uniform := fst.trans (fstDist_prod _ _)
  rw [uniform]
  exact word_average E code ρ

theorem component_design (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m) (i : Fin m)
    (apart : ∀ k, ¬ Relation.EqvGen edge (sites k) i)
    (sep : ∀ k l, Relation.EqvGen edge (sites k) (sites l) → k = l)
    (law : ProbDist (Bits m))
    (sym : ∀ b x, law.prob (turnGroup edge sites b x) = law.prob x)
    (bath : ThermalBath) (Q : ℝ) (E : J → ℝ) (small : Fintype.card J ≤ 2^q) :
    ∃ code : J → Bits q,
      (RecordRecovery.ClearGiven bath law (relativeSigns i sites)
        (directionRecord edge (fun _ => False)) (fun _ => false) Q ↔
        bath.kT * (q * Real.log 2) ≤ Q) ∧
      ∀ ρ : DensityMatrix J,
        mixDensity (pushDist (relativeSigns i sites) law)
          (fun b => unitaryConjDensity (word_switch E code b).unit ρ) = pinchDensity id ρ := by
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (α := J) (β := Bits q) (by simpa [Bits,Fintype.card_fun] using small)
  have link := component_channel edge sites i apart sep law sym bath Q E code
  refine ⟨code,link.1,fun ρ => (link.2 ρ).trans ?_⟩
  apply DensityMatrix.ext
  ext a b
  simp [pinchDensity_mat,pinch_apply]

/-- The equilibrium energy may couple visible comparisons arbitrarily. -/
noncomputable def comparisonGibbs (edge : Fin m → Fin m → Prop)
    (H : ComparisonView m → ℝ) (bath : ThermalBath) : ProbDist (Bits m) :=
  let w := fun x => Real.exp (-H (directionRecord edge (fun _ => False) x) / bath.kT)
  let Z := ∑ x, w x
  have pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  { prob := fun x => w x / Z
    nonneg := fun x => div_nonneg (Real.exp_pos _).le pos.le
    sum_eq_one := by rw [← Finset.sum_div]; exact div_self pos.ne' }

theorem thermal_components (edge : Fin m → Fin m → Prop) (sites : Fin q → Fin m) (i : Fin m)
    (apart : ∀ k, ¬ Relation.EqvGen edge (sites k) i)
    (sep : ∀ k l, Relation.EqvGen edge (sites k) (sites l) → k = l)
    (H : ComparisonView m → ℝ) (bath : ThermalBath) (Q : ℝ)
    (E : J → ℝ) (small : Fintype.card J ≤ 2^q) :
    let law := comparisonGibbs edge H bath
    ∃ code : J → Bits q,
      (RecordRecovery.ClearGiven bath law (relativeSigns i sites)
        (directionRecord edge (fun _ => False)) (fun _ => false) Q ↔
        bath.kT * (q * Real.log 2) ≤ Q) ∧
      ∀ ρ : DensityMatrix J,
        mixDensity (pushDist (relativeSigns i sites) law)
          (fun b => unitaryConjDensity (word_switch E code b).unit ρ) = pinchDensity id ρ := by
  intro law
  apply component_design edge sites i apart sep law _ bath Q E small
  intro b x
  simp only [law,comparisonGibbs,(turn_group edge sites b).2 x]

end JointSwitch


section PhasePacket
open ThermalDigits.PairBalance.Supply
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState classical_entropy)
open scoped Kronecker
variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

noncomputable def packetScale (q : ℕ) : ℂ := ↑(Real.sqrt (Fintype.card (Bits q) : ℝ))⁻¹

noncomputable def phaseBasis (q : ℕ) : Matrix (Bits q) (Bits q) ℂ :=
  Matrix.of fun i b => packetScale q * wordPhase b i

theorem packet_scale (q : ℕ) :
    star (packetScale q) * packetScale q = (Fintype.card (Bits q) : ℂ)⁻¹ := by
  have eq : (Real.sqrt (Fintype.card (Bits q) : ℝ))⁻¹ *
      (Real.sqrt (Fintype.card (Bits q) : ℝ))⁻¹ = (Fintype.card (Bits q) : ℝ)⁻¹ := by
    rw [← mul_inv,← sq,Real.sq_sqrt (by positivity)]
  simpa [packetScale] using congrArg (fun r : ℝ => (r : ℂ)) eq

theorem packet_unit (q : ℕ) : (phaseBasis q)ᴴ * phaseBasis q = 1 := by
  ext i j
  have e (k : Bits q) : star (phaseBasis q k i) * phaseBasis q k j =
      (Fintype.card (Bits q) : ℂ)⁻¹ * (wordPhase i k * wordPhase j k) := by
    rw [phaseBasis,Matrix.of_apply,Matrix.of_apply,← packet_scale]
    rcases word_real i k with h|h <;> simp [h] <;> ring
  simp only [Matrix.mul_apply,conjTranspose_apply,e,← Finset.mul_sum,Matrix.one_apply]
  by_cases same : i = j
  · subst j
    have one (k : Bits q) : wordPhase i k * wordPhase i k = 1 := by
      rcases word_real i k with h|h <;> simp [h]
    simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ite_true]
    rw [inv_mul_cancel₀ (by positivity)]
  rw [word_cancel i j same,ite_eq_right same,mul_zero]

theorem packet_joint_unit (q : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    (phaseBasis q ⊗ₖ (1 : Matrix V V ℂ))ᴴ * (phaseBasis q ⊗ₖ (1 : Matrix V V ℂ)) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,packet_unit,conjTranspose_one,mul_one,
    one_kronecker_one]

noncomputable def phasePacket (p : ProbDist (Bits q × V)) :=
  unitaryConjDensity (packet_joint_unit q V) (classicalState p)

theorem packet_entropy (p : ProbDist (Bits q × V)) :
    vonNeumannEntropy (phasePacket p) = shannonEntropy p := by
  rw [phasePacket,vonNeumann_unitaryConj,classical_entropy]

theorem phase_swap (i b : Bits q) : wordPhase b i = wordPhase i b := by
  simp [wordPhase,Bool.and_comm]

theorem packet_entry (p : ProbDist (Bits q × V)) (i j : Bits q) (v w : V) :
    (phasePacket p).mat (i,v) (j,w) =
      if v = w then ∑ b : Bits q, (p.prob (b,v) : ℂ) * (wordPhase i b * wordPhase j b) *
        (Fintype.card (Bits q) : ℂ)⁻¹ else 0 := by
  simp only [phasePacket,unitaryConjDensity,unitaryConj,classicalState]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [mul_diagonal,kroneckerMap_apply,conjTranspose_apply,Matrix.one_apply]
  conv => rhs; arg 3; rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Bits q)))]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single v]
  · by_cases e : v = w
    · subst w
      simp only [ite_true,mul_one,phaseBasis,Matrix.of_apply]
      rw [phase_swap i b,phase_swap j b,← packet_scale]
      rcases word_real j b with h|h <;> simp [h] <;> ring
    simp [e,Ne.symm e]
  · intro l _ ne; simp [Ne.symm ne]
  simp

theorem packet_pinched (p : ProbDist (Bits q × V)) :
    pinchDensity Prod.fst (phasePacket p) =
      classicalState (ProbDist.uniform.prod (FeedbackBound.sndMarginal p)) := by
  apply DensityMatrix.ext
  ext ⟨i,v⟩ ⟨j,w⟩
  rw [pinchDensity_mat,pinch_apply,packet_entry]
  by_cases a : i = j
  · subst j
    have one (b : Bits q) : wordPhase i b * wordPhase i b = 1 := by
      rcases word_real i b with h|h <;> simp [h]
    by_cases b : v = w
    · subst w
      simp [one,classicalState,ProbDist.prod,ProbDist.uniform,FeedbackBound.sndMarginal,
        Finset.mul_sum,mul_comm]
    simp [b,classicalState]
  simp [a,classicalState]

noncomputable def packetDeficit (p : ProbDist (Bits q × V)) :=
  vonNeumannEntropy (pinchDensity Prod.fst (phasePacket p)) - vonNeumannEntropy (phasePacket p)

theorem packet_balance (p : ProbDist (Bits q × V)) :
    packetDeficit p = q * Real.log 2 + shannonEntropy (FeedbackBound.sndMarginal p) -
      shannonEntropy p := by
  rw [packetDeficit,packet_pinched,classical_entropy,packet_entropy,shannonEntropy_prod,
    shannonEntropy_uniform]
  simp [Bits,Real.log_pow]

theorem packet_complete (p : ProbDist (Bits q × V)) :
    IsBlockDiagonal Prod.fst (phasePacket p).mat ↔
      p = ProbDist.uniform.prod (FeedbackBound.sndMarginal p) := by
  rw [← vonNeumann_pinch_eq_iff,packet_pinched,classical_entropy,packet_entropy,
    shannonEntropy_prod,shannonEntropy_uniform]
  constructor
  · intro eq
    have le := shannonEntropy_le_log_card (FeedbackBound.fstMarginal p)
    have info := FeedbackBound.mutualInfo_nonneg p
    unfold FeedbackBound.mutualInfo at info
    have u := (NearThreshold.shannonEntropy_eq_log_card_iff_uniform
      (FeedbackBound.fstMarginal p)).mp (by linarith)
    have ind := (FeedbackBound.mutualInfo_eq_zero_iff p).mp
      (by unfold FeedbackBound.mutualInfo; linarith)
    rw [u] at ind
    exact ind
  intro eq
  conv => rhs; rw [eq,shannonEntropy_prod,shannonEntropy_uniform]

theorem packet_reset {X : Type} [Fintype X] (law : ProbDist X)
    (word : X → Bits q) (view : X → V) (bath : ThermalBath) (Q : ℝ) :
    let p := pushDist (fun x => (word x,view x)) law
    RecordRecovery.ClearGiven bath law word view (fun _ => false) Q ↔
      bath.kT * (q * Real.log 2 - packetDeficit p) ≤ Q := by
  intro p
  have same : FeedbackBound.sndMarginal p = pushDist view law := by
    have e : pushDist Prod.snd p = pushDist view law := by
      unfold p
      rw [pushDist_pushDist]; rfl
    rw [← e]
    ext v
    simp [FeedbackBound.sndMarginal,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  rw [RecordRecovery.clear_given_iff,packet_balance,same]
  rw [show (q : ℝ) * Real.log 2 - (q * Real.log 2 + shannonEntropy (pushDist view law) -
    shannonEntropy p) = shannonEntropy p - shannonEntropy (pushDist view law) by ring]

noncomputable def packetProbe (q : ℕ) :=
  unitaryConjDensity (packet_unit q) (classicalState (ProbDist.pointMass (fun _ => false)))

theorem packet_probe (q : ℕ) :
    vonNeumannEntropy (packetProbe q) = 0 ∧
    ∀ i j, (packetProbe q).mat i j = (Fintype.card (Bits q) : ℂ)⁻¹ := by
  constructor
  · rw [packetProbe,vonNeumann_unitaryConj,classical_entropy,shannonEntropy_pointMass]
  intro i j
  simp only [packetProbe,unitaryConjDensity,unitaryConj,classicalState]
  rw [Matrix.mul_apply,← packet_scale]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [mul_diagonal,ProbDist.pointMass,phaseBasis,wordPhase,mul_comm]
  · intro b _ h; simp [mul_diagonal,ProbDist.pointMass,h]
  simp

/-- Joint matrix with the observer's label left in place. -/
theorem packet_control (p : ProbDist (Bits q × V)) (i j : Bits q) (v w : V) :
    (phasePacket p).mat (i,v) (j,w) =
      if v = w then ∑ b : Bits q, (p.prob (b,v) : ℂ) *
        unitaryConj (wordUnit id b) (packetProbe q).mat i j else 0 := by
  rw [packet_entry]
  split
  · apply Finset.sum_congr rfl
    intro b _
    rw [unitaryConj,wordUnit,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply,
      (packet_probe q).2]
    simp only [id_eq]
    rcases word_real j b with h|h <;> simp [h] <;> ring
  rfl

theorem packet_witness (p : ProbDist (Bits q × V)) :
    0 < packetDeficit p ↔ ∃ i j : Bits q, ∃ v : V,
      i ≠ j ∧ (phasePacket p).mat (i,v) (j,v) ≠ 0 := by
  rw [packetDeficit,sub_pos,vonNeumann_pinch_gt_iff]
  constructor
  · rintro ⟨⟨i,v⟩,⟨j,w⟩,ne,h⟩
    by_cases eq : v = w
    · subst w; exact ⟨i,j,v,ne,h⟩
    exact (h (by rw [packet_entry,ite_eq_right eq])).elim
  rintro ⟨i,j,v,ne,h⟩
  exact ⟨(i,v),(j,v),ne,h⟩

end PhasePacket


section ObservedContact
open ThermalDigits ThermalDigits.PairBalance.Supply InfiniteLadder ThermalDigits.Response
open Filter Topology Jacobson
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

def digitWord (b : Fin 2) : Bits 1 := fun _ => decide (b = 1)

theorem digit_injective : Function.Injective digitWord := by
  intro i j e
  have a := congrFun e 0
  revert a
  fin_cases i <;> fin_cases j <;> decide

def observerView (f : A → Fin 2 → V) (x : A × Fin 2) := (x.1,f x.1 x.2)

noncomputable def observerLaw (p : ProbDist (Fin 2)) (seed : ProbDist A) (f : A → Fin 2 → V) :=
  pushDist (fun x => (digitWord x.2,observerView f x)) (seed.prod p)

noncomputable def observerMemory (p : ProbDist (Fin 2)) (seed : ProbDist A) (f : A → Fin 2 → V) :=
  shannonEntropy (pushDist (observerView f) (seed.prod p)) - shannonEntropy seed

theorem observer_balance (p : ProbDist (Fin 2)) (seed : ProbDist A) (f : A → Fin 2 → V) :
    Real.log 2 - packetDeficit (observerLaw p seed f) + observerMemory p seed f =
      shannonEntropy p := by
  have inj : Function.Injective (fun x : A × Fin 2 => (digitWord x.2,observerView f x)) :=
    fun _ _ e => Prod.ext (congrArg (fun z => z.2.1) e) (digit_injective (congrArg Prod.fst e))
  have snd : FeedbackBound.sndMarginal (observerLaw p seed f) =
      pushDist (observerView f) (seed.prod p) := by
    have e : pushDist Prod.snd (observerLaw p seed f) = pushDist (observerView f) (seed.prod p) := by
      unfold observerLaw
      rw [pushDist_pushDist]; rfl
    rw [← e]
    ext v
    simp [FeedbackBound.sndMarginal,pushDist_prob,Finset.sum_filter,Fintype.sum_prod_type]
  rw [packet_balance,snd,observerMemory,observerLaw,shannonEntropy_push_of_injective inj,
    shannonEntropy_prod]
  norm_num
  ring

theorem observer_prices (p : ProbDist (Fin 2)) (seed : ProbDist A) (f : A → Fin 2 → V)
    (bath : ThermalBath) (Q : ℝ) (blank : V) :
    (RecordRecovery.ClearGiven bath (seed.prod p) (fun x => digitWord x.2) (observerView f)
      (fun _ => false) Q ↔ bath.kT * (Real.log 2 - packetDeficit (observerLaw p seed f)) ≤ Q) ∧
    (RecordRecovery.ClearGiven bath (seed.prod p) (fun x => f x.1 x.2) Prod.fst blank Q ↔
      bath.kT * observerMemory p seed f ≤ Q) := by
  constructor
  · simpa only [observerLaw,Nat.cast_one,one_mul] using
      packet_reset (seed.prod p) (fun x => digitWord x.2) (observerView f) bath Q
  have swap : Function.Injective (Prod.swap : A × V → V × A) := Prod.swap_injective
  have fst : pushDist Prod.fst (seed.prod p) = seed := fstDist_prod _ _
  rw [RecordRecovery.clear_given_iff,fst,observerMemory,
    ← shannonEntropy_push_of_injective swap (pushDist (observerView f) (seed.prod p)),
    pushDist_pushDist]
  rfl

variable {d n : ℕ} (arr : ArrayData d n) (start : Fin n → LadderState ℕ)

noncomputable def observerSignal (cost : Fin n → ProbDist (Fin 2) → ℝ)
    (bath : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :=
  ∑ i, let read := observed (start i) (arr.valid i).1 (depth t)
       bath.kT * (cost i (read (t * (arr.row i ⬝ᵥ u))) - cost i (read 0)) / t^2

theorem observer_signal (cost : Fin n → ProbDist (Fin 2) → ℝ) (a : ℝ)
    (eq : ∀ i p, cost i p = a * shannonEntropy p)
    (bath : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :
    observerSignal arr start cost bath depth u t = a * excessSignal arr start bath depth u t := by
  unfold observerSignal excessSignal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eq,contact_excess,ContactField.gain_eq,Response.binary,ContactField.born]
  simp only [pop,Real.sin_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  ring

noncomputable def observerTotal (seed : Fin n → ProbDist A) (f : Fin n → A → Fin 2 → V)
    (bath : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) :=
  observerSignal arr start (fun i p => Real.log 2 - packetDeficit (observerLaw p (seed i) (f i)) +
    observerMemory p (seed i) (f i)) bath depth u

theorem observer_total (seed : Fin n → ProbDist A) (f : Fin n → A → Fin 2 → V)
    (bath : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) :
    observerTotal arr start seed f bath depth u = excessSignal arr start bath depth u := by
  funext t
  exact (observer_signal arr start _ 1 (fun i p => (observer_balance p (seed i) (f i)).trans
    (one_mul _).symm) bath depth u t).trans (one_mul _)

noncomputable def revealWeight (seed : ProbDist A) (f : A → Fin 2 → V) :=
  ∑ a, if f a 0 = f a 1 then 0 else seed.prob a

theorem observer_binary (seed : ProbDist A) (f : A → Fin 2 → V) (p : ProbDist (Fin 2)) :
    observerMemory p seed f = revealWeight seed f * shannonEntropy p := by
  unfold observerMemory observerView revealWeight
  rw [tagged_entropy seed p f,add_sub_cancel_left,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases eq : f a 0 = f a 1
  · have c : f a = fun _ => f a 1 := by funext j; fin_cases j <;> simp [eq]
    rw [ite_eq_left eq,c,pushDist_const,shannonEntropy_pointMass,zero_mul,mul_zero]
  have inj : Function.Injective (f a) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eq,Ne.symm eq]
  rw [ite_eq_right eq,shannonEntropy_push_of_injective inj]

theorem observer_only (seed : ProbDist A) (f : A → Fin 2 → V)
    (bath : ThermalBath) (depth : ℝ → ℕ) (u : Fin d → ℝ) (t : ℝ) :
    observerSignal arr start (fun _ p => Real.log 2 - packetDeficit (observerLaw p seed f))
      bath depth u t = (1 - revealWeight seed f) * excessSignal arr start bath depth u t := by
  apply observer_signal
  intro i p
  have bal := observer_balance p seed f
  rw [observer_binary] at bal
  linarith

theorem observer_obstruction (seed : ProbDist A) (f : A → Fin 2 → V)
    (bath : ThermalBath) {depth : ℝ → ℕ} (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (u : Fin d → ℝ) (i : Fin n) (hit : arr.row i ⬝ᵥ u ≠ 0)
    {area : ℝ} (full : Tendsto (excessSignal arr start bath depth u) (𝓝[≠] 0) (𝓝 area)) :
    Tendsto (observerSignal arr start
      (fun _ p => Real.log 2 - packetDeficit (observerLaw p seed f)) bath depth u)
      (𝓝[≠] 0) (𝓝 area) ↔ revealWeight seed f = 0 := by
  have pos : 0 < area := by
    rw [tendsto_nhds_unique full (excess_limit arr start bath deep u)]
    exact mul_pos bath.kT_pos (arr.visible u i hit)
  have lim := full.const_mul (1 - revealWeight seed f)
  have eq := funext (observer_only arr start seed f bath depth u)
  rw [eq]
  constructor
  · intro test
    have same := tendsto_nhds_unique lim test
    exact (mul_eq_zero.mp (show revealWeight seed f * area = 0 by linarith)).resolve_right pos.ne'
  intro h
  simpa [h] using lim

theorem observer_field {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (modes : M → ArrayData d n) (initials : M → Fin n → LadderState ℕ)
    (seeds : M → Fin n → ProbDist A) (views : M → Fin n → A → Fin 2 → V)
    {depth : ℝ → ℕ} (deep : Tendsto depth (𝓝[≠] 0) atTop) (bath : M → ThermalBath)
    (temp : ∀ x, (bath x).kT = (F.horizon x).TU)
    (test : ∀ x, ∃ u i, (modes x).row i ⬝ᵥ u ≠ 0 ∧
      Tendsto (fun t => observerTotal (modes x) (initials x) (seeds x) (views x) (bath x) depth u t -
        ContactField.heat (modes x) (initials x) depth u t) (𝓝[≠] 0) (𝓝 0))
    (flux : ∀ x k, IsNull k → Tendsto (ContactField.heat (modes x) (initials x) depth k)
      (𝓝[≠] 0) (𝓝 ((F.horizon x).deltaQ k))) :
    (∀ x k, IsNull k → Tendsto
      (observerTotal (modes x) (initials x) (seeds x) (views x) (bath x) depth k)
      (𝓝[≠] 0) (𝓝 ((bath x).kT * (F.η * (F.horizon x).deltaA k)))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  simp only [observer_total] at test ⊢
  exact excess_field hd F modes initials deep bath temp test flux

end ObservedContact


section ThermalWindow
variable {J : Type} [Fintype J] [Nonempty J] (E S : J → ℝ) (β : ℝ) (j : J)

noncomputable def targetWeight (x : ℝ) :=
  FoldThermo.prob (fun k => E k + x * S k) β j

noncomputable def relativeCost (x : ℝ) (k : J) :=
  β * (E j - E k + x * (S j - S k))

noncomputable def targetLoad (x : ℝ) := ∑ k, Real.exp (relativeCost E S β j x k)

omit [Nonempty J] in
theorem target_inverse (x : ℝ) :
    targetLoad E S β j x = (targetWeight E S β j x)⁻¹ := by
  unfold targetLoad targetWeight FoldThermo.prob FoldThermo.partition FoldThermo.weight
  rw [inv_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Real.exp_sub]
  unfold relativeCost
  congr 1
  ring

theorem target_order (x y : ℝ) :
    targetWeight E S β j x < targetWeight E S β j y ↔
      targetLoad E S β j y < targetLoad E S β j x := by
  rw [target_inverse,target_inverse]
  exact (inv_lt_inv₀ (FoldThermo.prob_pos _ _ _) (FoldThermo.prob_pos _ _ _)).symm

theorem slope_witness (temp : 0 < β) (x y : ℝ)
    (improve : targetWeight E S β j x < targetWeight E S β j y) :
    ∃ k, (x-y) * (S j - S k) > 0 := by
  obtain ⟨k,_,h⟩ := Finset.exists_lt_of_sum_lt ((target_order E S β j x y).mp improve)
  have e := lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp h) temp.le
  exact ⟨k,by linarith⟩

theorem competition_iff (temp : 0 < β) (x : ℝ) :
    (∃ l r, l < x ∧ x < r ∧ targetWeight E S β j l < targetWeight E S β j x ∧
        targetWeight E S β j r < targetWeight E S β j x) ↔
      (∃ a, S a < S j) ∧ (∃ b, S j < S b) := by
  constructor
  · rintro ⟨l,r,hl,hr,left,right⟩
    obtain ⟨a,ha⟩ := slope_witness E S β j temp r x right
    obtain ⟨b,hb⟩ := slope_witness E S β j temp l x left
    exact ⟨⟨a,sub_pos.mp (pos_of_mul_pos_right ha (sub_pos.mpr hr).le)⟩,
      ⟨b,sub_neg.mp (neg_of_mul_pos_right hb (sub_neg.mpr hl).le)⟩⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  let L := targetLoad E S β j x
  have far (k : J) (z : ℝ) (big : L < relativeCost E S β j z k) :
      targetWeight E S β j z < targetWeight E S β j x := by
    apply (target_order E S β j z x).mpr
    exact lt_of_lt_of_le (big.trans (by linarith [Real.add_one_le_exp (relativeCost E S β j z k)] :
      relativeCost E S β j z k < Real.exp (relativeCost E S β j z k)))
      (Finset.single_le_sum (f := fun i => Real.exp (relativeCost E S β j z i))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ k))
  obtain ⟨r,hr,h⟩ := exists_gt (max x ((L - β*(E j - E a))/(β*(S j - S a)))) |>.imp
    (fun _ h => max_lt_iff.mp h)
  obtain ⟨l,hl,g⟩ := exists_lt (min x ((L - β*(E j - E b))/(β*(S j - S b)))) |>.imp
    (fun _ h => lt_min_iff.mp h)
  refine ⟨l,r,hl,hr,far b l ?_,far a r ?_⟩
  · unfold relativeCost
    linarith [(lt_div_iff_of_neg (mul_neg_of_pos_of_neg temp (sub_neg.mpr hb))).mp g]
  unfold relativeCost
  linarith [(div_lt_iff₀ (mul_pos temp (sub_pos.mpr ha))).mp h]

theorem target_between (temp : 0 < β) (diff : ∃ k, S k < S j)
    {l x r c : ℝ} (hl : l < x) (hr : x < r) (hc : 0 < c)
    (left : c ≤ targetWeight E S β j l) (right : c ≤ targetWeight E S β j r) :
    c < targetWeight E S β j x := by
  obtain ⟨k,hk⟩ := diff
  have seg : x ∈ openSegment ℝ l r := by rw [openSegment_eq_Ioo (hl.trans hr)]; exact ⟨hl,hr⟩
  obtain ⟨a,b,ha,hb,ab,he⟩ := seg
  have lin (i : J) : relativeCost E S β j x i =
      a • relativeCost E S β j l i + b • relativeCost E S β j r i := by
    rw [← he]
    simp only [smul_eq_mul,relativeCost]
    linear_combination -β*(E j - E i)*ab
  have gap : relativeCost E S β j l k ≠ relativeCost E S β j r k :=
    (mul_lt_mul_of_pos_left (add_lt_add_right
      (mul_lt_mul_of_pos_right (hl.trans hr) (sub_pos.mpr hk)) (E j - E k)) temp).ne
  have strict : targetLoad E S β j x < a * targetLoad E S β j l + b * targetLoad E S β j r := by
    unfold targetLoad
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro i _
      rw [lin]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le ab
    refine ⟨k,Finset.mem_univ _,?_⟩
    rw [lin]
    exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) gap ha hb ab
  rw [← inv_lt_inv₀ (show 0 < targetWeight E S β j x from FoldThermo.prob_pos _ _ _) hc,← target_inverse]
  rw [target_inverse E S β j l,target_inverse E S β j r] at strict
  refine strict.trans_le ?_
  calc
    _ ≤ a * c⁻¹ + b * c⁻¹ := add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hc left) ha.le) (mul_le_mul_of_nonneg_left
        (inv_anti₀ hc right) hb.le)
    _ = _ := by rw [← add_mul,ab,one_mul]

theorem target_window (temp : 0 < β) {l x r c : ℝ} (hl : l < x) (hr : x < r)
    (left : targetWeight E S β j l < c) (hit : c < targetWeight E S β j x)
    (right : targetWeight E S β j r < c) :
    ∃ a ∈ Set.Ioo l x, ∃ b ∈ Set.Ioo x r,
      (∀ z, c < targetWeight E S β j z ↔ z ∈ Set.Ioo a b) ∧
      (∀ z, targetWeight E S β j z = c ↔ z = a ∨ z = b) := by
  let p := targetWeight E S β j
  have hc : 0 < c := (FoldThermo.prob_pos _ _ _).trans left
  have diff := ((competition_iff E S β j temp x).mp
    ⟨l,r,hl,hr,left.trans hit,right.trans hit⟩).1
  have cont : Continuous p := by
    unfold p targetWeight FoldThermo.prob
    refine Continuous.div (f := fun x => FoldThermo.weight (fun k => E k + x * S k) β j)
      (g := fun x => FoldThermo.partition (fun k => E k + x * S k) β) ?_ ?_ ?_
    · unfold FoldThermo.weight; fun_prop
    · unfold FoldThermo.partition FoldThermo.weight; fun_prop
    exact fun _ => (FoldThermo.partition_pos _ _).ne'
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo hl.le cont.continuousOn
    (show c ∈ Set.Ioo (p l) (p x) from ⟨left,hit⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' hr.le cont.continuousOn
    (show c ∈ Set.Ioo (p r) (p x) from ⟨right,hit⟩)
  have ab := ha.2.trans hb.1
  have inside (z : ℝ) (hz : z ∈ Set.Ioo a b) : c < p z :=
    target_between E S β j temp diff hz.1 hz.2 hc ea.ge eb.ge
  have bound (z : ℝ) (ok : c ≤ p z) : a ≤ z ∧ z ≤ b := by
    constructor
    · by_contra! h
      exact ea.le.not_gt (target_between E S β j temp diff h ab hc ok eb.ge)
    by_contra! h
    exact eb.le.not_gt (target_between E S β j temp diff ab h hc ea.ge ok)
  refine ⟨a,ha,b,hb,fun z => ⟨fun h => ?_,inside z⟩,fun z => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨u,v⟩ := bound z h.le
    exact ⟨u.lt_of_ne (by rintro rfl; exact ea.le.not_gt h),
      v.lt_of_ne (by rintro rfl; exact eb.le.not_gt h)⟩
  · obtain ⟨u,v⟩ := bound z h.ge
    by_contra! ne
    exact h.le.not_gt (inside z ⟨u.lt_of_ne (Ne.symm ne.1),v.lt_of_ne ne.2⟩)
  rintro (rfl|rfl)
  · exact ea
  exact eb

end ThermalWindow
section ThermalWindow
open ThermalDigits.PairBalance.Supply
variable {m : ℕ}

/-- The two orientations of a full relative pattern are counted together. -/
theorem relative_pair (edge : Fin m → Fin m → Prop)
    (H : ComparisonView m → ℝ) (bath : ThermalBath) (x : Bits m) (i : Fin m) :
    let p := comparisonGibbs edge H bath
    (pushDist (relativeSigns i id) p).prob (relativeSigns i id x) = 2 * p.prob x := by
  intro p
  let y := fun j => !x j
  have ne : x ≠ y := by
    intro eq
    have e := congrFun eq i
    simp [y] at e
  have view : directionRecord edge (fun _ => False) x = directionRecord edge (fun _ => False) y := by
    apply (record_components edge _ _ _).mpr
    simp [y]
  have same : p.prob x = p.prob y := by simp only [p,comparisonGibbs,view]
  have pair : Finset.univ.filter (fun z => relativeSigns i id z = relativeSigns i id x) =
      ({x,y} : Finset (Bits m)) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro e
      by_cases h : z i = x i
      · left; funext j
        have a := congrFun e j
        simpa [relativeSigns,h] using a
      right; funext j
      have a : (z j ^^ z i) = (x j ^^ x i) := congrFun e j
      change z j = !x j
      revert a h
      cases z j <;> cases z i <;> cases x j <;> cases x i <;> decide
    rintro (rfl|rfl)
    · rfl
    funext j
    simp [relativeSigns,y]
  rw [pushDist_prob,pair,Finset.sum_pair ne,← same,two_mul]

theorem comparison_ceiling (edge : Fin m → Fin m → Prop)
    (H : ComparisonView m → ℝ) (bath : ThermalBath) (x : Bits m) (i : Fin m) :
    (comparisonGibbs edge H bath).prob x ≤ 1/2 := by
  let p := pushDist (relativeSigns i id) (comparisonGibbs edge H bath)
  have le : p.prob (relativeSigns i id x) ≤ ∑ j, p.prob j :=
    Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ _)
  rw [p.sum_eq_one] at le
  have eq : p.prob (relativeSigns i id x) = 2 * (comparisonGibbs edge H bath).prob x :=
    relative_pair edge H bath x i
  linarith

noncomputable def patternMass (edge : Fin m → Fin m → Prop) (H S : ComparisonView m → ℝ)
    (bath : ThermalBath) (x : Bits m) (i : Fin m) (t : ℝ) :=
  (pushDist (relativeSigns i id) (comparisonGibbs edge (fun v => H v + t * S v) bath)).prob
    (relativeSigns i id x)

theorem pattern_gibbs (edge : Fin m → Fin m → Prop) (H S : ComparisonView m → ℝ)
    (bath : ThermalBath) (x : Bits m) (i : Fin m) (t : ℝ) :
    let view := directionRecord edge (fun _ => False)
    patternMass edge H S bath x i t =
      2 * targetWeight (H ∘ view) (S ∘ view) bath.kT⁻¹ x t := by
  intro view
  unfold patternMass
  rw [relative_pair]
  have e (z : ℝ) : -z / bath.kT = -bath.kT⁻¹ * z := by ring
  simp only [comparisonGibbs,targetWeight,FoldThermo.prob,FoldThermo.partition,
    FoldThermo.weight,e,Function.comp_apply,view]

theorem pattern_window (edge : Fin m → Fin m → Prop) (H S : ComparisonView m → ℝ)
    (bath : ThermalBath) (x : Bits m) (i : Fin m) {l t r : ℝ} (hl : l < t) (hr : t < r)
    (left : patternMass edge H S bath x i l < 1/2)
    (hit : 1/2 < patternMass edge H S bath x i t)
    (right : patternMass edge H S bath x i r < 1/2) :
    ∃ a ∈ Set.Ioo l t, ∃ b ∈ Set.Ioo t r,
      (∀ z, 1/2 < patternMass edge H S bath x i z ↔ z ∈ Set.Ioo a b) ∧
      (∀ z, patternMass edge H S bath x i z = 1/2 ↔ z = a ∨ z = b) := by
  let view := directionRecord edge (fun _ => False)
  have e (z : ℝ) : patternMass edge H S bath x i z =
      2 * targetWeight (H ∘ view) (S ∘ view) bath.kT⁻¹ x z := pattern_gibbs edge H S bath x i z
  rw [e] at left hit right
  obtain ⟨a,ha,b,hb,inside,ends⟩ := target_window (H ∘ view) (S ∘ view) bath.kT⁻¹ x
    (inv_pos.mpr bath.kT_pos) (c := 1/4) hl hr (by linarith) (by linarith) (by linarith)
  refine ⟨a,ha,b,hb,fun z => ?_,fun z => ?_⟩
  · rw [e,← inside z]; constructor <;> intro h <;> linarith
  rw [e,← ends z]; constructor <;> intro h <;> linarith

end ThermalWindow


section ThermalOverlap
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  (E S : J → ℝ) (β : ℝ) (ρ : DensityMatrix J)

/-- For a pure target this trace overlap is its Born probability. -/
noncomputable def thermalOverlap (x : ℝ) :=
  (ρ.mat * (FoldThermo.gibbs (fun k => E k + x * S k) β).mat).trace.re

theorem overlap_sum (x : ℝ) :
    thermalOverlap E S β ρ x =
      ∑ k, (diagDist ρ).prob k * targetWeight E S β k x := by
  simp [thermalOverlap,FoldThermo.gibbs,Matrix.trace,Complex.re_sum,diagDist,targetWeight]

theorem overlap_site {x c : ℝ} (hit : c < thermalOverlap E S β ρ x) :
    ∃ j, c < (diagDist ρ).prob j := by
  by_contra! h
  apply hit.not_ge
  rw [overlap_sum]
  calc
    _ ≤ ∑ k, c * targetWeight E S β k x := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (h k) (FoldThermo.prob_pos _ _ _).le
    _ = c := by simp only [← Finset.mul_sum,targetWeight,FoldThermo.sum_prob,mul_one]

omit [Nonempty J] in
theorem overlap_rival {c : ℝ} (half : 1/2 ≤ c) {j : J} (top : c < (diagDist ρ).prob j)
    (k : J) (ne : k ≠ j) : (diagDist ρ).prob k < c := by
  let p := diagDist ρ
  have le : ∑ i ∈ ({k,j} : Finset J), p.prob i ≤ ∑ i, p.prob i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => p.nonneg i)
  rw [Finset.sum_pair ne,p.sum_eq_one] at le
  change p.prob k < c
  change c < p.prob j at top
  linarith

noncomputable def shiftedEnergy (c : ℝ) (k : J) :=
  E k - Real.log |(diagDist ρ).prob k - c| / β

theorem overlap_shift (temp : 0 < β) {c : ℝ} (half : 1/2 ≤ c)
    {j : J} (top : c < (diagDist ρ).prob j) (x : ℝ) :
    let F := shiftedEnergy E β ρ c
    let Z := fun H : J → ℝ => FoldThermo.partition (fun k => H k + x * S k) β
    (thermalOverlap E S β ρ x - c) * Z E =
      (2 * targetWeight F S β j x - 1) * Z F := by
  intro F Z
  let w := fun (H : J → ℝ) k => FoldThermo.weight (fun i => H i + x * S i) β k
  have pos (H : J → ℝ) : Z H ≠ 0 := (FoldThermo.partition_pos _ _).ne'
  have scaled (k : J) : w F k = w E k * |(diagDist ρ).prob k - c| := by
    have nz : 0 < |(diagDist ρ).prob k - c| := by
      apply abs_pos.mpr
      by_cases h : k = j
      · subst k; exact (sub_pos.mpr top).ne'
      exact (sub_neg.mpr (overlap_rival ρ half top k h)).ne
    unfold w FoldThermo.weight F shiftedEnergy
    rw [show -β * (E k - Real.log |(diagDist ρ).prob k - c| / β + x * S k) =
        -β * (E k + x * S k) + Real.log |(diagDist ρ).prob k - c| by field_simp; ring,
      Real.exp_add,Real.exp_log nz]
  rw [overlap_sum,sub_mul,Finset.sum_mul,sub_mul,mul_assoc,one_mul]
  change (∑ k, (diagDist ρ).prob k * (w E k / Z E) * Z E) - c * Z E =
    2 * (w F j / Z F * Z F) - Z F
  simp only [mul_assoc,div_mul_cancel₀ _ (pos _)]
  have split : 2 * w F j = ∑ k, if k = j then 2 * w F k else 0 := by simp
  rw [split]
  change (∑ k, (diagDist ρ).prob k * w E k) - c * (∑ k, w E k) =
    _ - ∑ k, w F k
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [scaled]
  by_cases eq : k = j
  · subst k
    rw [ite_eq_left rfl,abs_of_pos (sub_pos.mpr top)]
    ring
  rw [ite_eq_right eq,abs_of_neg (sub_neg.mpr (overlap_rival ρ half top k eq))]
  ring

theorem overlap_test (temp : 0 < β) {c : ℝ} (half : 1/2 ≤ c)
    {j : J} (top : c < (diagDist ρ).prob j) (x : ℝ) :
    let t := targetWeight (shiftedEnergy E β ρ c) S β j x
    (c < thermalOverlap E S β ρ x ↔ 1/2 < t) ∧
    (thermalOverlap E S β ρ x < c ↔ t < 1/2) ∧
    (thermalOverlap E S β ρ x = c ↔ t = 1/2) := by
  intro t
  let Z := fun H : J → ℝ => FoldThermo.partition (fun k => H k + x * S k) β
  have pos (H : J → ℝ) : 0 < Z H := FoldThermo.partition_pos _ _
  have e : (thermalOverlap E S β ρ x - c) * Z E =
      (2*t - 1) * Z (shiftedEnergy E β ρ c) := overlap_shift E S β ρ temp half top x
  have a := congrArg (fun z => 0 < z) e
  have b := congrArg (fun z => z < 0) e
  have neg (y : ℝ) (H : J → ℝ) : y * Z H < 0 ↔ y < 0 := by
    rw [← neg_pos,← neg_mul,mul_pos_iff_of_pos_right (pos _),neg_pos]
  simp only [mul_pos_iff_of_pos_right (pos _),neg] at a b
  rw [propext (show 1/2 < t ↔ 0 < 2*t-1 by constructor <;> intro h <;> linarith),
    propext (show t < 1/2 ↔ 2*t-1 < 0 by constructor <;> intro h <;> linarith),
    ← a,← b,sub_pos,sub_neg]
  refine ⟨Iff.rfl,Iff.rfl,?_⟩
  have zero := congrArg (fun z => z = 0) e
  simp only [mul_eq_zero,(pos _).ne',or_false,sub_eq_zero] at zero
  rw [zero]
  constructor <;> intro h <;> linarith

theorem overlap_window (temp : 0 < β) {l x r c : ℝ} (half : 1/2 ≤ c) (hl : l < x) (hr : x < r)
    (left : thermalOverlap E S β ρ l < c) (hit : c < thermalOverlap E S β ρ x)
    (right : thermalOverlap E S β ρ r < c) :
    (∃ j, c < (diagDist ρ).prob j ∧ (∃ k, S k < S j) ∧ (∃ k, S j < S k)) ∧
    ∃ a ∈ Set.Ioo l x, ∃ b ∈ Set.Ioo x r,
      (∀ z, c < thermalOverlap E S β ρ z ↔ z ∈ Set.Ioo a b) ∧
      (∀ z, thermalOverlap E S β ρ z = c ↔ z = a ∨ z = b) := by
  obtain ⟨j,top⟩ := overlap_site E S β ρ hit
  have test := overlap_test E S β ρ temp half top
  have lo := (test l).2.1.mp left
  have up := (test r).2.1.mp right
  have mid := (test x).1.mp hit
  obtain ⟨a,ha,b,hb,inside,ends⟩ := target_window _ _ _ _ temp hl hr lo mid up
  exact ⟨⟨j,top,(competition_iff _ _ _ _ temp x).mp
    ⟨l,r,hl,hr,lo.trans mid,up.trans mid⟩⟩,
    a,ha,b,hb,fun z => (test z).1.trans (inside z),fun z => (test z).2.2.trans (ends z)⟩

theorem overlap_bound (x : ℝ) (j : J) :
    let a := (diagDist ρ).prob j
    let b := targetWeight E S β j x
    thermalOverlap E S β ρ x ≤ a*b + (1-a)*(1-b) := by
  intro a b
  let p := diagDist ρ
  let u := fun k => targetWeight E S β k x
  let rest := Finset.univ.erase j
  have sum : ∑ k ∈ rest, u k = 1 - b := by
    apply eq_sub_of_add_eq
    exact (Finset.sum_erase_add _ u (Finset.mem_univ j)).trans (FoldThermo.sum_prob _ _)
  have le : ∑ k ∈ rest, p.prob k * u k ≤ (1-a) * (1-b) := by
    rw [← sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have ne := (Finset.mem_erase.mp hk).1
    have h : ∑ z ∈ ({k,j} : Finset J), p.prob z ≤ ∑ z, p.prob z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => p.nonneg z)
    rw [Finset.sum_pair ne,p.sum_eq_one] at h
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr h) (FoldThermo.prob_pos _ _ _).le
  rw [overlap_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ j),add_comm]
  exact add_le_add le_rfl le

theorem overlap_dominant {x c : ℝ} (half : 1/2 ≤ c) (hit : c < thermalOverlap E S β ρ x) :
    ∃ j, c < (diagDist ρ).prob j ∧ c < targetWeight E S β j x ∧
      2 * thermalOverlap E S β ρ x - 1 ≤
        (2 * (diagDist ρ).prob j - 1) * (2 * targetWeight E S β j x - 1) := by
  obtain ⟨j,h⟩ := overlap_site E S β ρ hit
  have bound := overlap_bound E S β ρ x j
  dsimp only at bound
  have upper : (diagDist ρ).prob j ≤ 1 := by
    rw [← (diagDist ρ).sum_eq_one]
    exact Finset.single_le_sum (fun k _ => (diagDist ρ).nonneg k) (Finset.mem_univ j)
  refine ⟨j,h,?_,by linarith⟩
  by_contra! low
  nlinarith [mul_le_mul_of_nonneg_left low
    (show 0 ≤ 2 * (diagDist ρ).prob j - 1 by linarith),
    mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 2 * c - 1 by linarith)]

theorem overlap_energy_gap {x : ℝ} (hit : 1/2 < thermalOverlap E S β ρ x) :
    let F := thermalOverlap E S β ρ x
    ∃ j, F ≤ (diagDist ρ).prob j ∧ F ≤ targetWeight E S β j x ∧
      ∀ k, k ≠ j → Real.log (F / (1 - F)) ≤
        β * ((E k + x * S k) - (E j + x * S j)) := by
  intro F
  obtain ⟨j,a,b,bound⟩ := overlap_dominant E S β ρ le_rfl hit
  let p := fun k => targetWeight E S β k x
  have total : ∑ k, p k = 1 := FoldThermo.sum_prob _ _
  have pos (k : J) : 0 < p k := FoldThermo.prob_pos _ _ _
  have ub : targetWeight E S β j x ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun k _ => (pos k).le) (Finset.mem_univ j)).trans_eq total
  have ua : (diagDist ρ).prob j ≤ 1 :=
    (Finset.single_le_sum (f := (diagDist ρ).prob) (fun k _ => (diagDist ρ).nonneg k)
      (Finset.mem_univ j)).trans_eq (diagDist ρ).sum_eq_one
  have fa : F ≤ (diagDist ρ).prob j := by
    unfold F
    nlinarith [mul_nonneg (sub_nonneg.mpr ub) (show 0 ≤ 2 * (diagDist ρ).prob j - 1 by linarith)]
  have fb : F ≤ targetWeight E S β j x := by
    unfold F
    nlinarith [mul_nonneg (sub_nonneg.mpr ua) (show 0 ≤ 2 * targetWeight E S β j x - 1 by linarith)]
  refine ⟨j,fa,fb,fun k ne => ?_⟩
  have le : ∑ z ∈ ({k,j} : Finset J), p z ≤ ∑ z, p z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => (pos z).le)
  rw [Finset.sum_pair ne,total] at le
  change F ≤ p j at fb
  have small : p k ≤ 1 - F := by linarith
  have fp : 0 < F := lt_trans (by norm_num) hit
  have r := Real.log_le_log (div_pos fp ((pos k).trans_le small))
    (div_le_div₀ (pos j).le fb (pos k) small)
  rw [Real.log_div (pos j).ne' (pos k).ne'] at r
  simp only [p,targetWeight,FoldThermo.log_prob] at r
  linarith

end ThermalOverlap


section CollectiveBath
variable {J K A : Type} [Fintype J] [DecidableEq J] [Fintype K] [Fintype A]

/-- Twice the dissipative part of a single Lindblad jump. -/
def jumpTerm (L R : Matrix J J ℂ) :=
  L * R * Lᴴ + L * R * Lᴴ - Lᴴ * L * R - R * Lᴴ * L

def bathPair (L : Matrix J J ℂ) (r : ℝ) (R : Matrix J J ℂ) :=
  jumpTerm L R + (r : ℂ) • jumpTerm Lᴴ R

def collectiveJump (L : A → Matrix J J ℂ) (z : A → ℂ) := ∑ a, z a • L a

theorem jump_cancel (L : Matrix J J ℂ) (r : ℝ) (ρ : DensityMatrix J)
    (balance : L * ρ.mat = (r : ℂ) • (ρ.mat * L)) :
    bathPair L r ρ.mat = 0 := by
  have adj := congrArg Matrix.conjTranspose balance
  rw [conjTranspose_mul,conjTranspose_smul,conjTranspose_mul,ρ.isHermitian.eq,
    Complex.star_def,Complex.conj_ofReal] at adj
  have a : L * ρ.mat * Lᴴ = (r : ℂ) • (ρ.mat * L * Lᴴ) := by
    rw [balance,Matrix.smul_mul]
  have b : L * ρ.mat * Lᴴ = (r : ℂ) • (L * Lᴴ * ρ.mat) := by
    rw [Matrix.mul_assoc,adj,Matrix.mul_smul,← Matrix.mul_assoc]
  have c : Lᴴ * L * ρ.mat = (r : ℂ) • (Lᴴ * ρ.mat * L) := by
    rw [Matrix.mul_assoc,balance,Matrix.mul_smul,← Matrix.mul_assoc]
  have d : ρ.mat * Lᴴ * L = (r : ℂ) • (Lᴴ * ρ.mat * L) := by
    rw [adj,Matrix.smul_mul]
  unfold bathPair jumpTerm
  rw [conjTranspose_conjTranspose,c,d,smul_sub,smul_sub,smul_add,← a,← b]
  abel

variable [Nonempty J]

theorem thermal_jump (E : J → ℝ) (β energyGap : ℝ) (L : Matrix J J ℂ)
    (gap : ∀ i j, L i j ≠ 0 → E j - E i = energyGap) :
    L * (FoldThermo.gibbs E β).mat =
      (Real.exp (-β * energyGap) : ℂ) • ((FoldThermo.gibbs E β).mat * L) := by
  ext i j
  simp only [FoldThermo.gibbs,mul_diagonal,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
  by_cases zero : L i j = 0
  · simp [zero]
  have e : FoldThermo.prob E β j = Real.exp (-β*energyGap) * FoldThermo.prob E β i := by
    rw [FoldThermo.prob,FoldThermo.prob,FoldThermo.weight,FoldThermo.weight,
      ← mul_div_assoc,← Real.exp_add,← gap i j zero]
    congr 2
    ring
  rw [e,Complex.ofReal_mul]
  ring

theorem collective_balance (E : J → ℝ) (β energyGap : ℝ) (L : A → Matrix J J ℂ)
    (gap : ∀ a i j, L a i j ≠ 0 → E j - E i = energyGap) (z : A → ℂ) :
    bathPair (collectiveJump L z) (Real.exp (-β * energyGap)) (FoldThermo.gibbs E β).mat = 0 := by
  apply jump_cancel
  unfold collectiveJump
  rw [Matrix.sum_mul,Matrix.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_mul,Matrix.mul_smul,thermal_jump E β energyGap _ (gap a),smul_comm]

noncomputable def collectiveGenerator (H : Matrix J J ℂ) (L : K → A → Matrix J J ℂ)
    (z : K → A → ℂ) (γ r : K → ℝ) (R : Matrix J J ℂ) :=
  (-2*Complex.I) • (H * R - R * H) +
    ∑ k, (γ k : ℂ) • bathPair (collectiveJump (L k) (z k)) (r k) R

theorem bath_residual (E : J → ℝ) (β : ℝ) (energyGap : K → ℝ)
    (H : Matrix J J ℂ) (L : K → A → Matrix J J ℂ)
    (z : K → A → ℂ) (γ r : K → ℝ)
    (gap : ∀ k a i j, L k a i j ≠ 0 → E j - E i = energyGap k) :
    let R := (FoldThermo.gibbs E β).mat
    collectiveGenerator H L z γ r R =
      (-2*Complex.I) • (H * R - R * H) +
      ∑ k, (γ k : ℂ) • ((↑(r k - Real.exp (-β * energyGap k)) : ℂ) •
        jumpTerm (collectiveJump (L k) (z k))ᴴ R) := by
  intro R
  unfold collectiveGenerator
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have eq := collective_balance E β (energyGap k) (L k) (gap k) (z k)
  unfold bathPair at eq ⊢
  unfold R
  rw [Complex.ofReal_sub,sub_smul,add_comm,sub_eq_add_neg,eq_neg_of_add_eq_zero_left eq]

theorem bath_fixed (E : J → ℝ) (β : ℝ) (energyGap : K → ℝ)
    (H : Matrix J J ℂ) (L : K → A → Matrix J J ℂ)
    (z : K → A → ℂ) (γ : K → ℝ)
    (gap : ∀ k a i j, L k a i j ≠ 0 → E j - E i = energyGap k)
    (comm : H * (FoldThermo.gibbs E β).mat = (FoldThermo.gibbs E β).mat * H) :
    collectiveGenerator H L z γ (fun k => Real.exp (-β * energyGap k)) (FoldThermo.gibbs E β).mat = 0 := by
  unfold collectiveGenerator
  rw [comm,sub_self,smul_zero,zero_add]
  exact Finset.sum_eq_zero fun k _ => by
    rw [collective_balance E β _ _ (gap k),smul_zero]

theorem bath_selection (E : J → ℝ) (β : ℝ) (energyGap : K → ℝ)
    (H : Matrix J J ℂ) (L : K → A → Matrix J J ℂ)
    (z : K → A → ℂ) (γ : K → ℝ)
    (gap : ∀ k a i j, L k a i j ≠ 0 → E j - E i = energyGap k)
    (comm : H * (FoldThermo.gibbs E β).mat = (FoldThermo.gibbs E β).mat * H)
    (unique : ∀ ρ σ : DensityMatrix J,
      collectiveGenerator H L z γ (fun k => Real.exp (-β * energyGap k)) ρ.mat = 0 →
      collectiveGenerator H L z γ (fun k => Real.exp (-β * energyGap k)) σ.mat = 0 → ρ = σ)
    (ρ : DensityMatrix J)
    (steady : collectiveGenerator H L z γ (fun k => Real.exp (-β * energyGap k)) ρ.mat = 0) :
    ρ = FoldThermo.gibbs E β :=
  unique _ _ steady (bath_fixed E β energyGap H L z γ gap comm)

end CollectiveBath
section ThreeLevels

def downPort (k : Fin 3) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = k then z else 0

def twinPort (z : ℂ) (r : ℝ) (R : Matrix (Fin 3) (Fin 3) ℂ) :=
  bathPair (downPort 1 z) r R + bathPair (downPort 2 z) r R

/-- Two degenerate excitations. A common port has unit amplitude.
The two paths into the other port interfere with relative phase z. -/
noncomputable def competingPorts (z : ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) :=
  twinPort 1 (3/4) R + twinPort (1-z) (1/4) R

theorem port_scale (z : ℂ) (r : ℝ) (R : Matrix (Fin 3) (Fin 3) ℂ) :
    twinPort z r R = (Complex.normSq z : ℂ) • twinPort 1 r R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twinPort,bathPair,jumpTerm,downPort,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.normSq_eq_conj_mul_self,Complex.star_def] <;> ring

def portMatrix (d u : ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2*d*(R 1 1 + R 2 2) - 4*u*R 0 0, -(d+2*u)*R 0 1, -(d+2*u)*R 0 2;
     -(d+2*u)*R 1 0, 2*u*R 0 0 - 2*d*R 1 1, -2*d*R 1 2;
     -(d+2*u)*R 2 0, -2*d*R 2 1, 2*u*R 0 0 - 2*d*R 2 2]

theorem port_unit (r : ℝ) (R : Matrix (Fin 3) (Fin 3) ℂ) :
    twinPort 1 r R = portMatrix 1 r R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [portMatrix,twinPort,bathPair,jumpTerm,downPort,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

noncomputable def downward (z : ℂ) : ℝ := 1 + Complex.normSq (1-z)
noncomputable def upward (z : ℂ) : ℝ := (3 + Complex.normSq (1-z)) / 4

theorem port_rates (z : ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) :
    competingPorts z R = portMatrix (downward z) (upward z) R := by
  rw [competingPorts,port_scale (1-z),port_unit,port_unit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [portMatrix,downward,upward] <;> ring

noncomputable def portLaw (z : ℂ) : ProbDist (Fin 3) :=
  let d := downward z
  let u := upward z
  have nonneg := Complex.normSq_nonneg (1-z)
  have hd : 0 < d := by unfold d downward; positivity
  have hu : 0 < u := by unfold u upward; positivity
  { prob := fun i => (if i = 0 then d else u) / (d+2*u)
    nonneg := fun i => by split <;> positivity
    sum_eq_one := by
      norm_num [Fin.sum_univ_succ]
      field_simp }

open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState)

theorem port_steady (z : ℂ) :
    competingPorts z (classicalState (portLaw z)).mat = 0 := by
  rw [port_rates]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [classicalState,portLaw,portMatrix,Matrix.diagonal_apply] <;> ring

theorem port_unique (z : ℂ) (ρ : DensityMatrix (Fin 3)) (steady : competingPorts z ρ.mat = 0) :
    ρ = classicalState (portLaw z) := by
  let d : ℂ := downward z
  let u : ℂ := upward z
  have nonneg := Complex.normSq_nonneg (1-z)
  have dn : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold downward; positivity)
  have sn : d + 2*u ≠ 0 := by
    unfold d u
    norm_cast
    unfold downward upward
    positivity
  rw [port_rates] at steady
  have atEntry (i j : Fin 3) : portMatrix d u ρ.mat i j = 0 := congrFun (congrFun steady i) j
  have h1 : 2*u*ρ.mat 0 0 - 2*d*ρ.mat 1 1 = 0 := atEntry 1 1
  have h2 : 2*u*ρ.mat 0 0 - 2*d*ρ.mat 2 2 = 0 := atEntry 2 2
  have tr : ρ.mat 0 0 + (ρ.mat 1 1 + ρ.mat 2 2) = 1 := by
    simpa [Matrix.trace,Fin.sum_univ_succ] using ρ.trace_eq_one
  have x : ρ.mat 0 0 = d / (d+2*u) := by
    rw [eq_div_iff sn]
    linear_combination d*tr + h1/2 + h2/2
  have y : ρ.mat 1 1 = u / (d+2*u) := by
    rw [eq_div_iff sn]
    apply mul_left_cancel₀ dn
    linear_combination u * ((eq_div_iff sn).mp x) - (d+2*u)/2 * h1
  have w : ρ.mat 2 2 = u / (d+2*u) := by
    rw [eq_div_iff sn]
    apply mul_left_cancel₀ dn
    linear_combination u * ((eq_div_iff sn).mp x) - (d+2*u)/2 * h2
  apply DensityMatrix.ext
  ext i j
  by_cases eq : i = j
  · subst j
    fin_cases i <;> norm_num [classicalState,portLaw,x,y,w,d,u]
  have e := atEntry i j
  rw [classicalState]
  change ρ.mat i j = diagonal (fun k => ((portLaw z).prob k : ℂ)) i j
  rw [diagonal_apply_ne _ eq]
  have neg : -(2*u) + -d ≠ 0 := by
    rw [← neg_add,add_comm]
    exact neg_ne_zero.mpr sn
  fin_cases i <;> fin_cases j <;> first
    | exact (eq rfl).elim
    | norm_num [portMatrix,mul_eq_zero,dn,neg] at e ⊢; exact e

theorem interference_port (k : Fin 3) (z : ℂ) :
    downPort k (1-z) = collectiveJump (fun _ : Bool => downPort k 1)
      (fun b => if b then 1 else -z) := by
  ext i j
  simp [collectiveJump,downPort]
  split <;> ring

theorem port_window (z : ℂ) (unit : Complex.normSq z = 1)
    (ρ : DensityMatrix (Fin 3)) (steady : competingPorts (z^2) ρ.mat = 0) :
    1/2 < (diagDist ρ).prob 0 ↔ 1/4 < z.im^2 := by
  have eq : Complex.normSq (1-z^2) = 4*z.im^2 := by
    rw [Complex.normSq_sub,map_pow,unit]
    norm_num [sq,Complex.mul_re]
    rw [Complex.normSq_apply] at unit
    linarith
  rw [port_unique _ ρ steady]
  simp only [diagDist,classicalState,diagonal_apply_eq,Complex.ofReal_re,portLaw,
    downward,upward,eq,ite_true]
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Excitation flow into level one from the warmer port in the doubled generator. -/
noncomputable def warmCurrent (ρ : DensityMatrix (Fin 3)) :=
  (twinPort 1 (3/4) ρ.mat 1 1).re

theorem port_current (z : ℂ) (ρ : DensityMatrix (Fin 3))
    (steady : competingPorts z ρ.mat = 0) :
    warmCurrent ρ = -(twinPort (1-z) (1/4) ρ.mat 1 1).re ∧
    warmCurrent ρ = (5/2) * (diagDist ρ).prob 0 - 1 := by
  constructor
  · have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 1).re) steady
    simp only [competingPorts,Matrix.add_apply,Complex.add_re,Matrix.zero_apply,Complex.zero_re] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [port_unique _ ρ steady]
  have total := (portLaw z).sum_eq_one
  norm_num [Fin.sum_univ_succ,portLaw] at total
  unfold warmCurrent
  rw [port_unit]
  norm_num [portMatrix,diagDist,classicalState,Complex.mul_re]
  norm_num [portLaw]
  linarith

theorem current_selection (z : ℂ) (ρ : DensityMatrix (Fin 3))
    (steady : competingPorts z ρ.mat = 0) :
    1/2 < (diagDist ρ).prob 0 ↔ 1/4 < warmCurrent ρ := by
  rw [(port_current z ρ steady).2]
  constructor <;> intro h <;> linarith

end ThreeLevels


section PortRelaxation
open Filter Topology
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState)

theorem port_decay (f : ℝ → ℂ) (a : ℝ) (pos : 0 < a)
    (ode : ∀ t ∈ Set.Ici (0:ℝ), HasDerivWithinAt f (-(a:ℂ) * f t) (Set.Ici 0) t) :
    (∀ t : ℝ, 0 ≤ t → f t = f 0 * (Real.exp (-a*t) : ℂ)) ∧ Tendsto f atTop (𝓝 0) := by
  let g := fun t => f t * (Real.exp (a*t) : ℂ)
  have dg (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) : HasDerivWithinAt g 0 (Set.Ici 0) t := by
    have e := ((((hasDerivAt_id' t).const_mul a).exp).ofReal_comp).hasDerivWithinAt
      (s := Set.Ici 0)
    exact ((ode t ht).mul e).congr_deriv (by simp; ring)
  have run (t : ℝ) (ht : 0 ≤ t) : f t = f 0 * (Real.exp (-a*t) : ℂ) := by
    have eq : g t = g 0 := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z hz => (dg z hz).differentiableWithinAt) (fun z hz => by
        rw [(dg z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ z hz)]
        ext; simp) ht (by simp)
    simp only [g,mul_zero,Real.exp_zero,Complex.ofReal_one,mul_one] at eq
    rw [neg_mul,Real.exp_neg,Complex.ofReal_inv,← eq,mul_inv_cancel_right₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  refine ⟨run,?_⟩
  have lim := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos pos))
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).const_mul (f 0)
  rw [Complex.ofReal_zero,mul_zero] at h
  exact h.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (run t ht).symm)

def PortRun (z : ℂ) (ρ : ℝ → DensityMatrix (Fin 3)) :=
  ∀ t ∈ Set.Ici (0:ℝ), ∀ i j, HasDerivWithinAt (fun s => (ρ s).mat i j)
    (competingPorts z (ρ t).mat i j) (Set.Ici 0) t

variable (z : ℂ) (ρ : ℝ → DensityMatrix (Fin 3))

theorem ground_relaxes (run : PortRun z ρ) :
    let p := ((portLaw z).prob 0 : ℂ)
    let a := 2*(downward z + 2*upward z)
    (∀ t : ℝ, 0 ≤ t → (ρ t).mat 0 0 - p = ((ρ 0).mat 0 0 - p) * (Real.exp (-a*t) : ℂ)) ∧
      Tendsto (fun t => (ρ t).mat 0 0 - p) atTop (𝓝 0) := by
  intro p a
  have nn := Complex.normSq_nonneg (1-z)
  have ha : 0 < downward z + 2*upward z := by unfold downward upward; positivity
  apply port_decay _ a (by unfold a; positivity)
  intro t ht
  have tr : (ρ t).mat 0 0 + ((ρ t).mat 1 1 + (ρ t).mat 2 2) = 1 := by
    simpa [Matrix.trace,Fin.sum_univ_succ] using (ρ t).trace_eq_one
  have scale : ((downward z + 2*upward z : ℝ) : ℂ) * p = downward z := by
    norm_cast
    simp only [p,portLaw,ite_true,← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ ha.ne']
  refine ((run t ht 0 0).sub_const p).congr_deriv ?_
  rw [port_rates]
  change 2*(downward z : ℂ)*((ρ t).mat 1 1 + (ρ t).mat 2 2) -
    4*(upward z : ℂ)*(ρ t).mat 0 0 = _
  unfold a
  push_cast at scale ⊢
  linear_combination 2*(downward z : ℂ)*tr - 2*scale

theorem port_relaxes (run : PortRun z ρ) (i j : Fin 3) :
    Tendsto (fun t => (ρ t).mat i j) atTop (𝓝 ((classicalState (portLaw z)).mat i j)) := by
  have nn := Complex.normSq_nonneg (1-z)
  have hd : 0 < 2 * downward z := by unfold downward; positivity
  have ha : 0 < downward z + 2 * upward z := by unfold downward upward; positivity
  have diag := (ground_relaxes z ρ run).2.add_const ((portLaw z).prob 0 : ℂ)
  simp only [sub_add_cancel,zero_add] at diag
  have diff : Tendsto (fun t => (ρ t).mat 1 1 - (ρ t).mat 2 2) atTop (𝓝 0) := by
    refine (port_decay _ _ hd ?_).2
    intro t ht
    refine ((run t ht 1 1).sub (run t ht 2 2)).congr_deriv ?_
    rw [port_rates]
    norm_num [portMatrix]
    ring
  have tr (t : ℝ) : (ρ t).mat 0 0 + ((ρ t).mat 1 1 + (ρ t).mat 2 2) = 1 := by
    simpa [Matrix.trace,Fin.sum_univ_succ] using (ρ t).trace_eq_one
  have total : ((portLaw z).prob 0 : ℂ) + ((portLaw z).prob 1 + ((portLaw z).prob 2 : ℂ)) = 1 := by
    exact_mod_cast (show (portLaw z).prob 0 + ((portLaw z).prob 1 + (portLaw z).prob 2) = 1 by
      simpa [Fin.sum_univ_succ] using (portLaw z).sum_eq_one)
  have same : (portLaw z).prob 2 = (portLaw z).prob 1 := by norm_num [portLaw]
  rw [same] at total
  have half : (1 - ((portLaw z).prob 0 : ℂ)) / 2 = (portLaw z).prob 1 := by
    linear_combination -total/2
  by_cases eq : i = j
  · subst j
    simp only [classicalState,diagonal_apply_eq]
    fin_cases i
    · exact diag
    · have h := (((diag.const_sub 1).add diff).div_const 2)
      rw [add_zero,half] at h
      apply h.congr'
      filter_upwards with t
      change _ = (ρ t).mat 1 1
      linear_combination -(tr t)/2
    have h := (((diag.const_sub 1).sub diff).div_const 2)
    rw [sub_zero,half,← same] at h
    apply h.congr'
    filter_upwards with t
    change _ = (ρ t).mat 2 2
    linear_combination -(tr t)/2
  simp only [classicalState,diagonal_apply_ne _ eq]
  let a := if i = 0 ∨ j = 0 then downward z + 2*upward z else 2 * downward z
  refine (port_decay _ a (by unfold a; split <;> assumption) ?_).2
  intro t ht
  refine (run t ht i j).congr_deriv ?_
  rw [port_rates]
  fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | norm_num [a,portMatrix,neg_mul]

theorem ground_path (run : PortRun z ρ) (t : ℝ) (ht : 0 ≤ t) :
    let a := 2*(downward z + 2*upward z)
    (diagDist (ρ t)).prob 0 - (portLaw z).prob 0 =
      ((diagDist (ρ 0)).prob 0 - (portLaw z).prob 0) * Real.exp (-a*t) := by
  simpa only [diagDist,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re ((ground_relaxes z ρ run).1 t ht)

theorem port_capture (run : PortRun (z^2) ρ) (unit : Complex.normSq z = 1)
    (low : (diagDist (ρ 0)).prob 0 ≤ 1/2) :
    (∃ t : ℝ, 0 ≤ t ∧ 1/2 < (diagDist (ρ t)).prob 0) ↔
      1/4 < z.im^2 := by
  have eq : 1/2 < (portLaw (z^2)).prob 0 ↔ 1/4 < z.im^2 := by
    simpa [diagDist,classicalState] using port_window z unit _ (port_steady (z^2))
  rw [← eq]
  constructor
  · rintro ⟨t,ht,hit⟩
    by_contra! h
    let a := 2*(downward (z^2) + 2*upward (z^2))
    have nn := Complex.normSq_nonneg (1-z^2)
    have pos : 0 < a := by unfold a downward upward; positivity
    have le : Real.exp (-a*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) ht)
    have p := ground_path _ ρ run t ht
    dsimp only at p
    have l := mul_nonneg (sub_nonneg.mpr low) (Real.exp_pos (-a*t)).le
    have r := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)
    unfold a at l r
    linarith
  intro hi
  have lim := Complex.continuous_re.continuousAt.tendsto.comp
    (port_relaxes _ ρ run 0 0)
  have h : Tendsto (fun t => (diagDist (ρ t)).prob 0) atTop (𝓝 ((portLaw (z^2)).prob 0)) := by
    simpa [diagDist,classicalState,Function.comp_def] using lim
  exact ((eventually_ge_atTop (0:ℝ)).and (h.eventually (lt_mem_nhds hi))).exists

/-- Reservoir entropy export in nats per generator parameter, for equal
excitation gaps and the specified ratios of upward to downward rates. -/
noncomputable def portExport (R : DensityMatrix (Fin 3)) :=
  2 * warmCurrent R * (Real.log (3/4) - Real.log (1/4))

theorem export_law (R : DensityMatrix (Fin 3)) (steady : competingPorts z R.mat = 0) :
    portExport R = (5 * (diagDist R).prob 0 - 2) * Real.log 3 ∧
    (1/2 < (diagDist R).prob 0 ↔ Real.log 3 / 2 < portExport R) := by
  have eq : portExport R = (5 * (diagDist R).prob 0 - 2) * Real.log 3 := by
    rw [portExport,(port_current z R steady).2,← Real.log_div (by norm_num) (by norm_num),
      show (3:ℝ)/4 / (1/4) = 3 by norm_num]
    ring
  refine ⟨eq,?_⟩
  rw [eq,show Real.log 3 / 2 = 1/2 * Real.log 3 by ring,
    mul_lt_mul_iff_left₀ (Real.log_pos (by norm_num))]
  constructor <;> intro h <;> linarith

noncomputable def fillLevel (z : ℂ) (t : ℝ) :=
  (portLaw z).prob 0 * (1 - Real.exp (-(2*(downward z + 2*upward z))*t))

noncomputable def fillLaw (z : ℂ) (t : ℝ) : ProbDist (Fin 3) :=
  let p := fillLevel z (max t 0)
  have nn := Complex.normSq_nonneg (1-z)
  have pos : 0 < 2*(downward z + 2 * upward z) := by unfold downward upward; positivity
  have hp : 0 ≤ p := mul_nonneg ((portLaw z).nonneg 0)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr pos.le) (le_max_right t 0))))
  have le : p ≤ 1 := by
    refine (mul_le_of_le_one_right ((portLaw z).nonneg 0)
      (sub_le_self 1 (Real.exp_pos _).le)).trans ?_
    exact (Finset.single_le_sum (f := (portLaw z).prob) (fun k _ => (portLaw z).nonneg k)
      (Finset.mem_univ 0)).trans_eq (portLaw z).sum_eq_one
  { prob := fun i => if i = 0 then p else (1-p)/2
    nonneg := fun i => by split; exact hp; exact div_nonneg (sub_nonneg.mpr le) (by norm_num)
    sum_eq_one := by norm_num [Fin.sum_univ_succ]; ring }

theorem fill_derivative (t : ℝ) :
    HasDerivAt (fillLevel z)
      (2*downward z - 2*(downward z + 2*upward z)*fillLevel z t) t := by
  let a := 2*(downward z + 2*upward z)
  have nn := Complex.normSq_nonneg (1-z)
  have pos : 0 < downward z + 2 * upward z := by unfold downward upward; positivity
  have eq : (portLaw z).prob 0 * a = 2*downward z := by
    norm_num [a,portLaw]
    field_simp
  have h := ((((hasDerivAt_id' t).const_mul (-a)).exp).const_sub 1).const_mul ((portLaw z).prob 0)
  refine h.congr_deriv ?_
  unfold fillLevel
  unfold a at *
  linear_combination eq

theorem fill_run : PortRun z (fun t => classicalState (fillLaw z t)) := by
  intro t ht i j
  have h : HasDerivWithinAt (fun s => fillLevel z (max s 0))
      (2*downward z - 2*(downward z + 2*upward z)*fillLevel z t) (Set.Ici 0) t := by
    apply (fill_derivative z t).hasDerivWithinAt.congr
    · exact fun s hs => by rw [max_eq_left (show 0 ≤ s from hs)]
    rw [max_eq_left (show 0 ≤ t from ht)]
  rw [port_rates]
  by_cases eq : i = j
  · subst j
    simp only [classicalState,diagonal_apply_eq]
    fin_cases i
    · refine h.ofReal_comp.congr_deriv ?_
      norm_num [portMatrix,fillLaw,Matrix.diagonal_apply,max_eq_left (show 0 ≤ t from ht)]
      ring
    all_goals
      refine ((h.const_sub 1).div_const 2).ofReal_comp.congr_deriv ?_
      norm_num [portMatrix,fillLaw,Matrix.diagonal_apply,max_eq_left (show 0 ≤ t from ht)]
      ring
  simp only [classicalState,diagonal_apply_ne _ eq]
  fin_cases i <;> fin_cases j <;> first
    | exact (eq rfl).elim
    | norm_num [portMatrix,Matrix.diagonal_apply]; exact hasDerivWithinAt_const _ _ _

theorem selection_export (unit : Complex.normSq z = 1) :
    let R := classicalState (portLaw (z^2))
    let path := fun t => classicalState (fillLaw (z^2) t)
    PortRun (z^2) path ∧ (diagDist (path 0)).prob 0 = 0 ∧
    ((∃ t : ℝ, 0 ≤ t ∧ 1/2 < (diagDist (path t)).prob 0) ↔ 1/4 < z.im^2) ∧
    (1/4 < z.im^2 ↔ Real.log 3 / 2 < portExport R) := by
  intro R path
  have zero : (diagDist (path 0)).prob 0 = 0 := by
    simp [path,diagDist,classicalState,fillLaw,fillLevel]
  exact ⟨fill_run _,zero,port_capture z path (fill_run _) unit (by rw [zero]; norm_num),
    (port_window z unit R (port_steady _)).symm.trans (export_law _ R (port_steady _)).2⟩

end PortRelaxation


/- The contact angle parametrizes a family of reversible exchanges. The response
   is local at zero angle. No repeated-contact limit is assumed here. -/
section BathCollision
open NormedSpace
open scoped Matrix.Norms.Operator
variable {J : Type} [Fintype J] [DecidableEq J]

def exchangeBlock (L : Matrix J J ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks 0 (-Lᴴ) L 0

noncomputable def exchangeTurn (L : Matrix J J ℂ) (t : ℝ) :=
  NormedSpace.exp (t • exchangeBlock L)

theorem exchange_adjoint (L : Matrix J J ℂ) (t : ℝ) :
    (exchangeTurn L t)ᴴ = NormedSpace.exp (t • (-exchangeBlock L)) := by
  have skew : (exchangeBlock L)ᴴ = -exchangeBlock L := by
    simp [exchangeBlock,fromBlocks_conjTranspose,fromBlocks_neg]
  rw [exchangeTurn,← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,skew]

theorem exchange_unit (L : Matrix J J ℂ) (t : ℝ) :
    (exchangeTurn L t)ᴴ * exchangeTurn L t = 1 := by
  rw [exchange_adjoint,exchangeTurn,smul_neg,← Matrix.exp_add_of_commute _ _
    (Commute.refl (t • exchangeBlock L)).neg_left,neg_add_cancel,NormedSpace.exp_zero]

noncomputable def traceBath :
    Matrix (J ⊕ J) (J ⊕ J) ℂ →L[ℝ] Matrix J J ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M.toBlocks₁₁ + M.toBlocks₂₂
    map_add' := by intro A B; ext i j; simp [toBlocks₁₁,toBlocks₂₂]; ring
    map_smul' := by intro r A; ext i j; simp [toBlocks₁₁,toBlocks₂₂,smul_add] }

omit [DecidableEq J] in
theorem trace_blocks (A B C D : Matrix J J ℂ) :
    traceBath (fromBlocks A B C D) = A + D := rfl

noncomputable def exchangePath (L : Matrix J J ℂ) (X : Matrix (J ⊕ J) (J ⊕ J) ℂ) (t : ℝ) :=
  unitaryConj (exchangeTurn L t) X

def driftBlock (L : Matrix J J ℂ) (X : Matrix (J ⊕ J) (J ⊕ J) ℂ) :=
  exchangeBlock L * X - X * exchangeBlock L

theorem exchange_diff (L : Matrix J J ℂ) (X : Matrix (J ⊕ J) (J ⊕ J) ℂ) (t : ℝ) :
    HasDerivAt (exchangePath L X) (driftBlock L (exchangePath L X t)) t := by
  unfold exchangePath unitaryConj driftBlock
  simp only [exchange_adjoint]
  unfold exchangeTurn
  refine (((hasDerivAt_exp_smul_const' (exchangeBlock L) t).mul_const X).mul
    (hasDerivAt_exp_smul_const (-exchangeBlock L) t)).congr_deriv ?_
  simp [Matrix.mul_assoc,sub_eq_add_neg]
  rfl

noncomputable def bathStart (r : ℝ) (R : Matrix J J ℂ) :=
  ((1+r)⁻¹ : ℝ) • fromBlocks R (0 : Matrix J J ℂ) (0 : Matrix J J ℂ) ((r : ℂ) • R)

noncomputable def bathRead (L : Matrix J J ℂ) (r : ℝ) (R : Matrix J J ℂ) (t : ℝ) :=
  traceBath (exchangePath L (bathStart r R) t)

omit [DecidableEq J] in
theorem drift_smul (L : Matrix J J ℂ) (X : Matrix (J ⊕ J) (J ⊕ J) ℂ) (a : ℝ) :
    driftBlock L (a • X) = a • driftBlock L X := by
  rw [driftBlock,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]; rfl

theorem read_response (L : Matrix J J ℂ) (r : ℝ) (R : Matrix J J ℂ) :
    deriv (bathRead L r R) 0 = 0 ∧
    deriv (deriv (bathRead L r R)) 0 = (1+r)⁻¹ • bathPair L r R := by
  let X := bathStart r R
  have zero : exchangePath L X 0 = X := by
    simp [exchangePath,unitaryConj,exchangeTurn]
  have first : deriv (bathRead L r R) = fun t =>
      traceBath (driftBlock L (exchangePath L X t)) := by
    funext t
    exact (traceBath.hasFDerivAt.comp_hasDerivAt t (exchange_diff L X t)).deriv
  have second := traceBath.hasFDerivAt.comp_hasDerivAt 0
    (((exchange_diff L X 0).const_mul (exchangeBlock L)).sub
      ((exchange_diff L X 0).mul_const (exchangeBlock L)))
  rw [first]
  constructor
  · change traceBath (driftBlock L (exchangePath L X 0)) = 0
    rw [zero]
    unfold X bathStart
    rw [drift_smul,map_smul]
    simp [driftBlock,exchangeBlock,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,
      fromBlocks_add,trace_blocks]
  refine second.deriv.trans ?_
  change traceBath (driftBlock L (driftBlock L (exchangePath L X 0))) = _
  rw [zero]
  unfold X bathStart
  rw [drift_smul,drift_smul,map_smul]
  congr 1
  simp only [driftBlock,exchangeBlock,sub_eq_add_neg,fromBlocks_multiply,fromBlocks_neg,fromBlocks_add,
    trace_blocks,zero_mul,mul_zero,zero_add,add_zero,neg_zero,neg_mul,mul_neg,neg_neg,
    bathPair,jumpTerm,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,conjTranspose_conjTranspose,
    smul_add,smul_neg,mul_add,add_mul]
  abel

theorem bath_return (L : Matrix J J ℂ) (r : ℝ) (hr : 0 ≤ r) (R : Matrix J J ℂ) :
    bathRead L r R 0 = R := by
  simp only [bathRead,exchangePath,unitaryConj,exchangeTurn,zero_smul,NormedSpace.exp_zero,
    conjTranspose_one,one_mul,mul_one,bathStart,map_smul,trace_blocks,Complex.coe_smul]
  rw [show R + r • R = (1+r) • R by rw [add_smul,one_smul],smul_smul,inv_mul_cancel₀ (show 1+r ≠ 0 by linarith),one_smul]

noncomputable def jointLevels (E : J → ℝ) (gap : ℝ) :=
  fromBlocks (diagonal fun i => (E i : ℂ)) (0 : Matrix J J ℂ) (0 : Matrix J J ℂ)
    (diagonal fun i => ((E i + gap : ℝ) : ℂ))

theorem exchange_energy (L : Matrix J J ℂ) (E : J → ℝ) (gap t : ℝ)
    (lower : ∀ i j, L i j ≠ 0 → E j - E i = gap) :
    Commute (jointLevels E gap) (exchangeTurn L t) := by
  let A := diagonal fun i => (E i : ℂ)
  let B := diagonal fun i => ((E i + gap : ℝ) : ℂ)
  have f : B * L = L * A := by
    ext i j
    unfold A B
    rw [diagonal_mul,mul_diagonal]
    by_cases h : L i j = 0
    · simp [h]
    rw [show E i + gap = E j by linarith [lower i j h],mul_comm]
  have g : Lᴴ * B = A * Lᴴ := by
    have a : Aᴴ = A := by ext i j; by_cases h : i = j <;> simp [A,h,Ne.symm]
    have b : Bᴴ = B := by ext i j; by_cases h : i = j <;> simp [B,h,Ne.symm]
    simpa only [conjTranspose_mul,a,b] using congrArg Matrix.conjTranspose f
  have c : Commute (jointLevels E gap) (exchangeBlock L) := by
    change fromBlocks A 0 0 B * exchangeBlock L = exchangeBlock L * fromBlocks A 0 0 B
    simp [exchangeBlock,fromBlocks_multiply,f,g]
  exact (c.smul_right t).exp_right

theorem port_energy (k : Fin 3) (hk : k ≠ 0) (z : ℂ) (gap t : ℝ) :
    Commute (jointLevels (fun i : Fin 3 => if i = 0 then 0 else gap) gap)
      (exchangeTurn (downPort k z) t) := by
  apply exchange_energy
  intro i j h
  by_cases p : i = 0 ∧ j = k
  · simp [p.1,p.2,hk]
  exact (h (by simp [downPort,p])).elim

noncomputable def contactResponse (L : Matrix J J ℂ) (r : ℝ) (R : Matrix J J ℂ) :=
  (1+r) • deriv (deriv (bathRead L r R)) 0

theorem contact_pair (L : Matrix J J ℂ) (r : ℝ) (hr : 0 ≤ r) (R : Matrix J J ℂ) :
    contactResponse L r R = bathPair L r R := by
  rw [contactResponse,(read_response L r R).2,smul_smul,
    mul_inv_cancel₀ (show 1+r ≠ 0 by linarith),one_smul]

theorem contact_selection (z : ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) :
    contactResponse (downPort 1 1) (3/4) R + contactResponse (downPort 2 1) (3/4) R +
    (contactResponse (downPort 1 (1-z)) (1/4) R + contactResponse (downPort 2 (1-z)) (1/4) R)
      = competingPorts z R := by
  simp only [contact_pair _ _ (by norm_num : (0 : ℝ) ≤ 3/4),
    contact_pair _ _ (by norm_num : (0 : ℝ) ≤ 1/4),competingPorts,twinPort]

end BathCollision


section PhaseContact
open PhaseOrbit Filter Topology
open scoped Matrix.Norms.Operator
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def phaseControl (w : J → ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks 1 0 0 (diagonal w)

theorem control_unit (w : J → ℂ) (unit : ∀ i, ‖w i‖ = 1) :
    (phaseControl w)ᴴ * phaseControl w = 1 := by
  have inv : (diagonal w)ᴴ * diagonal w = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    simp [Complex.conj_mul',unit]
  simp only [phaseControl,fromBlocks_conjTranspose,fromBlocks_multiply,inv,conjTranspose_zero,
    conjTranspose_one,zero_mul,mul_zero,one_mul,add_zero,zero_add,fromBlocks_one]

theorem control_energy (w : J → ℂ) (E : J → ℝ) (gap : ℝ) :
    Commute (jointLevels E gap) (phaseControl w) := by
  unfold Commute SemiconjBy
  simp only [phaseControl,jointLevels,fromBlocks_multiply,diagonal_mul_diagonal,zero_mul,
    mul_zero,one_mul,mul_one,add_zero,zero_add,mul_comm]

noncomputable def phaseContact (w : J → ℂ) (r : ℝ) (R : Matrix J J ℂ) :=
  traceBath (unitaryConj (phaseControl w) (bathStart r R))

noncomputable def contactFactor (r : ℝ) (a b : ℂ) :=
  (1 + r * (a * conj b)) / ((1+r : ℝ) : ℂ)

theorem phase_entry (w : J → ℂ) (r : ℝ) (R : Matrix J J ℂ) (i j : J) :
    phaseContact w r R i j = contactFactor r (w i) (w j) * R i j := by
  unfold phaseContact unitaryConj bathStart
  rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]
  simp [phaseControl,fromBlocks_conjTranspose,fromBlocks_multiply,trace_blocks,
    diagonal_conjTranspose,mul_diagonal,diagonal_mul,Complex.real_smul,contactFactor,div_eq_mul_inv]
  ring

theorem factor_small (r : ℝ) (hr : 0 < r) (a b : ℂ) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hne : a ≠ b) : ‖contactFactor r a b‖ < 1 := by
  have p := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq a,Complex.normSq_eq_norm_sq b,ha,hb] at p
  rw [contactFactor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
    div_lt_one (by linarith)]
  suffices h : Complex.normSq (1 + r * (a * conj b)) < (1+r)^2 by
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith
  rw [Complex.normSq_add,map_mul,map_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq a,
    Complex.normSq_eq_norm_sq (conj b),Complex.norm_conj,ha,hb]
  simp only [map_one,one_mul,Complex.conj_re,Complex.mul_re (r : ℂ),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith

theorem phase_contacts (w : J → ℂ) (r : ℝ) (R : Matrix J J ℂ) (n : ℕ) (i j : J) :
    (phaseContact w r)^[n] R i j = contactFactor r (w i) (w j) ^ n * R i j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',phase_entry,ih,pow_succ',mul_assoc]

theorem empty_contact (w : J → ℂ) (R : Matrix J J ℂ) (n : ℕ) :
    (phaseContact w 0)^[n] R = R := by
  ext i j
  simp [phase_contacts,contactFactor]

theorem contact_dephase {B : Type} [Fintype B] [DecidableEq B]
    (w : J → ℂ) (unit : ∀ i, ‖w i‖ = 1) (r : ℝ) (hr : 0 < r)
    (blk : J → B) (classes : ∀ i j, w i = w j ↔ blk i = blk j)
    (R : Matrix J J ℂ) (A : ℕ → Matrix J J ℂ) (i j : J)
    (lim : Tendsto (fun n => A n i j) atTop (𝓝 (R i j))) :
    Tendsto (fun n : ℕ => (phaseContact w r)^[n] (A n) i j) atTop (𝓝 (pinch blk R i j)) := by
  simp only [phase_contacts,pinch_apply,← classes]
  split
  · next eq =>
      have nz : ((1+r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1+r ≠ 0 by linarith)
      have one : contactFactor r (w i) (w j) = 1 := by
        rw [contactFactor,eq,show w j * conj (w j) = 1 by simp [Complex.mul_conj',unit],
          mul_one,← Complex.ofReal_one,← Complex.ofReal_add,div_self nz]
        exact Complex.ofReal_one.symm
      simpa only [one,one_pow,one_mul] using lim
  · next ne =>
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (factor_small r hr _ _ (unit i) (unit j) ne)).mul lim

theorem finite_survival (w : J → ℂ) (unit : ∀ i, ‖w i‖ = 1) (r : ℝ)
    (lo : 0 ≤ r) (hi : r < 1) (R : Matrix J J ℂ) (n : ℕ) (i j : J) (h : R i j ≠ 0) :
    (phaseContact w r)^[n] R i j ≠ 0 := by
  rw [phase_contacts]
  refine mul_ne_zero (pow_ne_zero _ (div_ne_zero ?_ ?_)) h
  · intro eq
    have e := congrArg norm (eq_neg_of_add_eq_zero_left eq)
    simp [unit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lo] at e
    linarith
  · exact_mod_cast (show 1+r ≠ 0 by linarith)

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Each cut uses n fresh contacts. The history index counts cuts independently. -/
noncomputable def contactHistory (G : QuantumHistory J B) (r : ℝ) (n : ℕ) :
    ℕ → Matrix J J ℂ
  | 0 => G.ρ₀.mat
  | m+1 => (phaseContact (fun i => PhaseOrbit.frequency (G.blk m i)) r)^[n]
      (unitaryConj (G.U m) (contactHistory G r n m))

theorem contact_history_limit (G : QuantumHistory J B) (r : ℝ) (hr : 0 < r)
    (m : ℕ) (i j : J) :
    Tendsto (fun n => contactHistory G r n m i j) atTop (𝓝 (PhaseOrbit.orbit G m i j)) := by
  induction m generalizing i j with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    let w := fun i => PhaseOrbit.frequency (G.blk m i)
    have unit : ∀ i, ‖w i‖ = 1 := fun i => PhaseOrbit.frequency_unit _
    have cl : ∀ i j, w i = w j ↔ G.blk m i = G.blk m j :=
      fun i j => PhaseOrbit.frequency_injective.eq_iff
    change Tendsto (fun n => (phaseContact w r)^[n]
        (unitaryConj (G.U m) (contactHistory G r n m)) i j) atTop
      (𝓝 (PhaseOrbit.average w (Fintype.card B + 1)
        (unitaryConj (G.U m) (PhaseOrbit.orbit G m)) i j))
    rw [PhaseOrbit.average_eq w (Nat.succ_ne_zero _) unit
      (fun i => PhaseOrbit.frequency_period _) (G.blk m) cl]
    apply contact_dephase w unit r hr (G.blk m) cl _
      (fun n => unitaryConj (G.U m) (contactHistory G r n m))
    simp only [unitaryConj,Matrix.mul_apply]
    apply tendsto_finsetSum
    intro k _
    apply Filter.Tendsto.mul_const
    apply tendsto_finsetSum
    intro l _
    exact (ih l k).const_mul _

theorem contact_state_limit (G : QuantumHistory J B) (r : ℝ) (hr : 0 < r)
    (m : ℕ) (i j : J) :
    Tendsto (fun n => contactHistory G r n m i j) atTop (𝓝 ((G.state m).mat i j)) := by
  rw [← PhaseOrbit.orbit_eq]
  exact contact_history_limit G r hr m i j

end PhaseContact


section ContactEntropy
open Filter Topology
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]

theorem density_spectrum (ρ : DensityMatrix J) :
    _root_.spectrum ℝ ρ.mat ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [ρ.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  refine ⟨ρ.posSemidef.eigenvalues_nonneg i,?_⟩
  exact (Finset.single_le_sum (f := ρ.isHermitian.eigenvalues)
    (fun j _ => ρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq
      ρ.sum_eigenvalues_eq_one

theorem entropy_trace (ρ : DensityMatrix J) :
    (Matrix.trace (cfc Real.negMulLog ρ.mat)).re = vonNeumannEntropy ρ := by
  rw [ρ.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle,ρ.isHermitian.eigenvectorUnitary.property.1,one_mul]
  simp [vonNeumannEntropy,Complex.re_sum]

theorem entropy_limit (σ : ℕ → DensityMatrix J) (ρ : DensityMatrix J)
    (h : ∀ i j, Tendsto (fun n => (σ n).mat i j) atTop (𝓝 (ρ.mat i j))) :
    Tendsto (fun n => vonNeumannEntropy (σ n)) atTop (𝓝 (vonNeumannEntropy ρ)) := by
  have t : Tendsto (fun n => (σ n).mat) atTop (𝓝 ρ.mat) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  have f := t.cfc isCompact_Icc Real.negMulLog
    (Eventually.of_forall fun n => density_spectrum (σ n))
    (Eventually.of_forall fun n => (σ n).isHermitian.isSelfAdjoint)
    (density_spectrum ρ) ρ.isHermitian.isSelfAdjoint Real.continuous_negMulLog.continuousOn
  simp only [← entropy_trace]
  apply Complex.continuous_re.continuousAt.tendsto.comp
  unfold Matrix.trace
  apply tendsto_finsetSum
  intro i _
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp f i) i

theorem phase_density (w : J → ℂ) (unit : ∀ i, ‖w i‖ = 1) (r : ℝ) (hr : 0 ≤ r)
    (ρ : DensityMatrix J) : ∃ σ : DensityMatrix J, σ.mat = phaseContact w r ρ.mat := by
  have inv : (diagonal w)ᴴ * diagonal w = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    simp [Complex.conj_mul',unit]
  let τ := unitaryConjDensity inv ρ
  have eq : phaseContact w r ρ.mat = ((1+r)⁻¹ : ℝ) • (ρ.mat + r • τ.mat) := by
    ext i j
    rw [phase_entry]
    simp [τ,unitaryConjDensity,unitaryConj,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
      Complex.real_smul,contactFactor,div_eq_mul_inv]
    ring
  rw [eq]
  refine ⟨⟨_,(ρ.posSemidef.add (τ.posSemidef.smul hr)).smul
    (show (0 : ℝ) ≤ (1+r)⁻¹ by positivity),?_⟩,rfl⟩
  rw [trace_smul,trace_add,trace_smul,ρ.trace_eq_one,τ.trace_eq_one,
    show (1 : ℂ) + r • (1 : ℂ) = (1+r) • (1 : ℂ) by rw [add_smul,one_smul],
    smul_smul,inv_mul_cancel₀ (show 1+r ≠ 0 by linarith),one_smul]

variable {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem history_density (G : QuantumHistory J B) (r : ℝ) (hr : 0 ≤ r) (n m : ℕ) :
    ∃ σ : DensityMatrix J, σ.mat = contactHistory G r n m := by
  induction m with
  | zero => exact ⟨G.ρ₀,rfl⟩
  | succ m ih =>
    obtain ⟨ρ,hρ⟩ := ih
    rw [contactHistory,← hρ]
    generalize n = k
    induction k with
    | zero => exact ⟨unitaryConjDensity (G.unitary m) ρ,rfl⟩
    | succ k ih =>
      obtain ⟨σ,hσ⟩ := ih
      rw [Function.iterate_succ_apply',← hσ]
      exact phase_density _ (fun i => PhaseOrbit.frequency_unit _) r hr σ

noncomputable def batchState (G : QuantumHistory J B) (r : ℝ) (hr : 0 ≤ r) (n m : ℕ) :=
  (history_density G r hr n m).choose

theorem batch_entropy (G : QuantumHistory J B) (r : ℝ) (hr : 0 < r) (m : ℕ) :
    Tendsto (fun n => vonNeumannEntropy (batchState G r hr.le n m)) atTop
      (𝓝 (vonNeumannEntropy (PhaseOrbit.density G m))) := by
  apply entropy_limit
  intro i j
  simp only [batchState,(history_density G r hr.le _ m).choose_spec]
  exact contact_history_limit G r hr m i j

open Jacobson MeasuredSpacetime HorizonPencil PhaseOrbit Spine SpineWitness Interlock
variable {d : ℕ} {H : Measurer d}

noncomputable def batchGain (D : Reading H) (a : ℝ) (ha : 0 < a) (k : Fin d → ℝ) (n : ℕ) :=
  let G := (D.quantum.quantum k).hist
  vonNeumannEntropy (batchState G a ha.le n (D.cut.pencil k).q) -
    vonNeumannEntropy (batchState G a ha.le n (D.cut.pencil k).p)

theorem batch_gain_limit (D : Reading H) (a : ℝ) (ha : 0 < a) (k : Fin d → ℝ) :
    Tendsto (batchGain D a ha k) atTop (𝓝 (entropy D k)) :=
  (batch_entropy (D.quantum.quantum k).hist a ha (D.cut.pencil k).q).sub
    (batch_entropy (D.quantum.quantum k).hist a ha (D.cut.pencil k).p)

theorem batch_budget (D : Reading H) (a : ℝ) (ha : 0 < a) {k : Fin d → ℝ}
    (hk : IsNull k) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, batchGain D a ha k n < Real.log 2 * D.loss.bits k + ε ∧
      Real.log 2 * D.loss.bits k ≤ PhaseOrbit.accounted D.cut k ∧
      Real.log 2 * D.loss.bits k ≤ H.deltaQ k / H.bath.kT := by
  obtain ⟨le,fluxBound⟩ := bounds D hk
  have t := (batch_gain_limit D a ha k).eventually
    (gt_mem_nhds (le.trans_lt (lt_add_of_pos_right _ pos)))
  exact t.mono fun _ h => ⟨h,(PhaseOrbit.squeeze D.quantum hk).2,fluxBound⟩

theorem batch_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (a : ℝ) (ha : 0 < a) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k → Tendsto (batchGain (R x) a ha k) atTop
        (𝓝 ((ms.measurer x).η * (ms.measurer x).deltaA k)) := by
  rw [field R E hd]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have t := batch_gain_limit (R x) a ha k
  exact ⟨fun h => h ▸ t,fun h => tendsto_nhds_unique t h⟩

end ContactEntropy


section SpectrumContact
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def phaseAt (s x : ℝ) := Complex.exp (((s*x : ℝ) : ℂ) * Complex.I)

theorem phase_at_unit (s x : ℝ) : ‖phaseAt s x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_wrap (s x y : ℝ) :
    phaseAt s x = phaseAt s y ↔ ∃ k : ℤ, s * (x-y) = k * (2 * Real.pi) := by
  rw [phaseAt,phaseAt,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro h
    have e := congrArg Complex.im h
    simp [Complex.mul_im,Complex.mul_re] at e
    linarith
  · intro h
    have e := congrArg Complex.ofReal h
    push_cast at e ⊢
    linear_combination Complex.I * e

theorem phase_resolve (s : ℝ) (irr : Irrational s) (x y : ℝ) :
    phaseAt 1 x = phaseAt 1 y ∧ phaseAt s x = phaseAt s y ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  obtain ⟨k,hk⟩ := (phase_wrap 1 x y).mp h.1
  obtain ⟨l,hl⟩ := (phase_wrap s x y).mp h.2
  rw [one_mul] at hk
  by_cases z : k = 0
  · simp [z] at hk
    simpa [sub_eq_zero] using hk
  exfalso
  apply irr.ne_rational l k
  apply (eq_div_iff (by exact_mod_cast z : (k : ℝ) ≠ 0)).mpr
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  rw [mul_assoc,← hk,hl]

theorem phase_alias (p q : ℤ) (hq : q ≠ 0) :
    ∃ x : ℝ, x ≠ 0 ∧ phaseAt 1 x = phaseAt 1 0 ∧
      phaseAt (p/q : ℝ) x = phaseAt (p/q : ℝ) 0 := by
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  refine ⟨q * (2 * Real.pi),mul_ne_zero hn (by positivity),?_,?_⟩
  · exact (phase_wrap _ _ _).mpr ⟨q,by ring⟩
  · exact (phase_wrap _ _ _).mpr ⟨p,by rw [sub_zero,← mul_assoc,div_mul_cancel₀ _ hn]⟩

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def spectralBatch (E : J → ℝ) (s r : ℝ) (n : ℕ) (R : Matrix J J ℂ) :=
  (phaseContact (phaseAt s ∘ E) r)^[n] ((phaseContact (phaseAt 1 ∘ E) r)^[n] R)

theorem spectral_entry (E : J → ℝ) (s r : ℝ) (n : ℕ) (R : Matrix J J ℂ) (i j : J) :
    spectralBatch E s r n R i j =
      (contactFactor r (phaseAt s (E i)) (phaseAt s (E j)) *
       contactFactor r (phaseAt 1 (E i)) (phaseAt 1 (E j))) ^ n * R i j := by
  rw [spectralBatch,phase_contacts,phase_contacts,mul_pow,mul_assoc]
  rfl

theorem spectral_factor (r : ℝ) (hr : 0 < r) (s x y : ℝ) :
    (phaseAt s x = phaseAt s y → contactFactor r (phaseAt s x) (phaseAt s y) = 1) ∧
    ‖contactFactor r (phaseAt s x) (phaseAt s y)‖ ≤ 1 := by
  by_cases e : phaseAt s x = phaseAt s y
  · have nz : ((1+r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1+r ≠ 0 by linarith)
    have one : contactFactor r (phaseAt s x) (phaseAt s y) = 1 := by
      rw [contactFactor,e,show phaseAt s y * conj (phaseAt s y) = 1 by
        simp [Complex.mul_conj',phase_at_unit],mul_one,← Complex.ofReal_one,
        ← Complex.ofReal_add,div_self nz]
      exact Complex.ofReal_one.symm
    exact ⟨fun _ => one,by rw [one,norm_one]⟩
  exact ⟨fun h => (e h).elim,(factor_small r hr _ _ (phase_at_unit _ _) (phase_at_unit _ _) e).le⟩

theorem spectral_decay (s : ℝ) (irr : Irrational s) (r : ℝ) (hr : 0 < r)
    (x y : ℝ) (ne : x ≠ y) :
    ‖contactFactor r (phaseAt s x) (phaseAt s y) *
      contactFactor r (phaseAt 1 x) (phaseAt 1 y)‖ < 1 := by
  rw [norm_mul]
  by_cases e : phaseAt 1 x = phaseAt 1 y
  · have h : phaseAt s x ≠ phaseAt s y := fun p => ne ((phase_resolve s irr x y).mp ⟨e,p⟩)
    rw [(spectral_factor r hr 1 x y).1 e,norm_one,mul_one]
    exact factor_small r hr _ _ (phase_at_unit _ _) (phase_at_unit _ _) h
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (spectral_factor r hr s x y).2)
    (factor_small r hr _ _ (phase_at_unit _ _) (phase_at_unit _ _) e)

variable {B : Type} [Fintype B] [DecidableEq B]

theorem spectral_cut (E : J → ℝ) (s : ℝ) (irr : Irrational s) (r : ℝ) (hr : 0 < r)
    (blk : J → B) (classes : ∀ i j, E i = E j ↔ blk i = blk j)
    (R : Matrix J J ℂ) (A : ℕ → Matrix J J ℂ) (i j : J)
    (lim : Tendsto (fun n => A n i j) atTop (𝓝 (R i j))) :
    Tendsto (fun n => spectralBatch E s r n (A n) i j) atTop (𝓝 (pinch blk R i j)) := by
  simp only [spectral_entry,pinch_apply,← classes]
  split
  · next e =>
      simpa only [e,(spectral_factor r hr s (E j) (E j)).1 rfl,
        (spectral_factor r hr 1 (E j) (E j)).1 rfl,one_mul,one_pow] using lim
  · next ne =>
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (spectral_decay s irr r hr _ _ ne)).mul lim

/-- Only the preparation, intervening gates and energy levels enter the dynamics. -/
structure EnergyInputs (J : Type) [Fintype J] [DecidableEq J] where
  start : DensityMatrix J
  gate : ℕ → Matrix J J ℂ
  rev : ∀ m, (gate m)ᴴ * gate m = 1
  levels : ℕ → J → ℝ

noncomputable def energyLabel (E : J → ℝ) (i : J) : J :=
  Classical.choose (show ∃ j, E j = E i from ⟨i,rfl⟩)

omit [Fintype J] [DecidableEq J] in
theorem energy_classes (E : J → ℝ) (i j : J) :
    E i = E j ↔ energyLabel E i = energyLabel E j := by
  have rep (k : J) : E (energyLabel E k) = E k :=
    Classical.choose_spec (show ∃ l, E l = E k from ⟨k,rfl⟩)
  constructor
  · intro h
    unfold energyLabel
    congr 1
    rw [h]
  · intro h
    exact (rep i).symm.trans ((congrArg E h).trans (rep j))

noncomputable def energyHistory (P : EnergyInputs J) : QuantumHistory J J :=
  ⟨P.start,P.gate,P.rev,fun m => energyLabel (P.levels m)⟩

noncomputable def energyRun (P : EnergyInputs J) (s r : ℝ) (n : ℕ) :
    ℕ → Matrix J J ℂ
  | 0 => P.start.mat
  | m+1 => spectralBatch (P.levels m) s r n (unitaryConj (P.gate m) (energyRun P s r n m))

theorem spectral_history (G : QuantumHistory J B) (E : ℕ → J → ℝ)
    (matchE : ∀ m i j, E m i = E m j ↔ G.blk m i = G.blk m j)
    (s : ℝ) (irr : Irrational s) (r : ℝ) (hr : 0 < r) (m : ℕ) (i j : J) :
    Tendsto (fun n => energyRun ⟨G.ρ₀,G.U,G.unitary,E⟩ s r n m i j) atTop
      (𝓝 ((G.state m).mat i j)) := by
  induction m generalizing i j with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    rw [QuantumHistory.state_succ]
    refine spectral_cut (E m) s irr r hr _ (matchE m) _
      (fun n => unitaryConj (G.U m) (energyRun ⟨G.ρ₀,G.U,G.unitary,E⟩ s r n m)) i j ?_
    change Tendsto _ _ (𝓝 (unitaryConj (G.U m) (G.state m).mat i j))
    simp only [unitaryConj,Matrix.mul_apply]
    apply tendsto_finsetSum
    intro k _
    apply Filter.Tendsto.mul_const
    apply tendsto_finsetSum
    intro l _
    exact (ih l k).const_mul _

theorem energy_limit (P : EnergyInputs J) (s : ℝ) (irr : Irrational s)
    (r : ℝ) (hr : 0 < r) (m : ℕ) (i j : J) :
    Tendsto (fun n => energyRun P s r n m i j) atTop
      (𝓝 (((energyHistory P).state m).mat i j)) :=
  spectral_history (energyHistory P) P.levels (fun m => energy_classes (P.levels m)) s irr r hr m i j

theorem energy_density (P : EnergyInputs J) (s r : ℝ) (hr : 0 ≤ r) (n m : ℕ) :
    ∃ σ : DensityMatrix J, σ.mat = energyRun P s r n m := by
  have batch (E : J → ℝ) (u : ℝ) (ρ : DensityMatrix J) (k : ℕ) :
      ∃ σ : DensityMatrix J, σ.mat = (phaseContact (phaseAt u ∘ E) r)^[k] ρ.mat := by
    induction k with
    | zero => exact ⟨ρ,rfl⟩
    | succ k ih =>
      obtain ⟨σ,hσ⟩ := ih
      rw [Function.iterate_succ_apply',← hσ]
      exact phase_density _ (fun i => phase_at_unit _ _) r hr σ
  induction m with
  | zero => exact ⟨P.start,rfl⟩
  | succ m ih =>
    obtain ⟨ρ,hρ⟩ := ih
    obtain ⟨σ,hσ⟩ := batch (P.levels m) 1 (unitaryConjDensity (P.rev m) ρ) n
    rw [energyRun,← hρ,spectralBatch]
    refine ⟨_,(batch (P.levels m) s σ n).choose_spec.trans ?_⟩
    rw [hσ]
    rfl

noncomputable def energyState (P : EnergyInputs J) (s r : ℝ) (hr : 0 ≤ r) (n m : ℕ) :=
  (energy_density P s r hr n m).choose

theorem energy_entropy (G : QuantumHistory J B) (E : ℕ → J → ℝ)
    (matchE : ∀ m i j, E m i = E m j ↔ G.blk m i = G.blk m j)
    (s : ℝ) (irr : Irrational s) (r : ℝ) (hr : 0 < r) (m : ℕ) :
    Tendsto (fun n => vonNeumannEntropy (energyState ⟨G.ρ₀,G.U,G.unitary,E⟩ s r hr.le n m))
      atTop (𝓝 (vonNeumannEntropy (PhaseOrbit.density G m))) := by
  rw [PhaseOrbit.density_eq]
  apply entropy_limit
  intro i j
  simp only [energyState,(energy_density _ s r hr.le _ m).choose_spec]
  exact spectral_history G E matchE s irr r hr m i j

open Jacobson MeasuredSpacetime HorizonPencil PhaseOrbit Spine SpineWitness Interlock
variable {d : ℕ} {H : Measurer d}

structure EnergyReading (D : Reading H) where
  levels : ∀ k, ℕ → D.quantum.V k → ℝ
  agrees : ∀ k m i j, levels k m i = levels k m j ↔
    (D.quantum.quantum k).hist.blk m i = (D.quantum.quantum k).hist.blk m j

noncomputable def energyGain (D : Reading H) (L : EnergyReading D)
    (s r : ℝ) (hr : 0 < r) (k : Fin d → ℝ) (n : ℕ) :=
  let G := (D.quantum.quantum k).hist
  let P : EnergyInputs (D.quantum.V k) := ⟨G.ρ₀,G.U,G.unitary,L.levels k⟩
  vonNeumannEntropy (energyState P s r hr.le n (D.cut.pencil k).q) -
    vonNeumannEntropy (energyState P s r hr.le n (D.cut.pencil k).p)

theorem energy_gain_limit (D : Reading H) (L : EnergyReading D) (s : ℝ)
    (irr : Irrational s) (r : ℝ) (hr : 0 < r) (k : Fin d → ℝ) :
    Tendsto (energyGain D L s r hr k) atTop (𝓝 (entropy D k)) :=
  (energy_entropy (D.quantum.quantum k).hist _ (L.agrees k) s irr r hr (D.cut.pencil k).q).sub
    (energy_entropy (D.quantum.quantum k).hist _ (L.agrees k) s irr r hr (D.cut.pencil k).p)

theorem energy_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (L : ∀ x, EnergyReading (R x)) (s : ℝ) (irr : Irrational s) (a : ℝ) (ha : 0 < a) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k → Tendsto (energyGain (R x) (L x) s a ha k) atTop
        (𝓝 ((ms.measurer x).η * (ms.measurer x).deltaA k)) := by
  rw [field R E hd]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  have t := energy_gain_limit (R x) (L x) s irr a ha k
  exact ⟨fun h => h ▸ t,fun h => tendsto_nhds_unique t h⟩

end SpectrumContact


section GapContact
open Filter Topology
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def residual (r : ℝ) := |1-r| / (1+r)

theorem residual_lt (r : ℝ) (hr : 0 < r) : residual r < 1 := by
  rw [residual,div_lt_one (by linarith),abs_lt]
  constructor <;> linarith

theorem residual_floor (r : ℝ) (hr : 0 < r) (s x y : ℝ) :
    residual r ≤ ‖contactFactor r (phaseAt s x) (phaseAt s y)‖ := by
  rw [residual,contactFactor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < 1+r by linarith)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have h := abs_norm_sub_norm_le (1 : ℂ) (-(r * (phaseAt s x * conj (phaseAt s y))))
  rw [sub_neg_eq_add,norm_one,norm_neg,norm_mul,norm_mul,Complex.norm_conj,
    phase_at_unit,phase_at_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one,mul_one] at h
  exact h

theorem residual_hit (r : ℝ) (hr : 0 < r) (x y : ℝ) (ne : x ≠ y) :
    let t := Real.pi / |x-y|
    ‖contactFactor r (phaseAt t x) (phaseAt t y)‖ = residual r := by
  intro t
  have h : phaseAt t x * conj (phaseAt t y) = -1 := by
    let E : Bool → ℝ := fun b => if b then x else y
    change energyPhase E t true * conj (energyPhase E t false) = _
    rw [phase_difference]
    change Complex.exp (((t * (x-y) : ℝ) : ℂ) * Complex.I) = _
    unfold t
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr ne) with h | h
    · rw [abs_of_neg h,div_neg,neg_mul,div_mul_cancel₀ _ h.ne,Complex.ofReal_neg,neg_mul,
        Complex.exp_neg,Complex.exp_pi_mul_I]
      simp
    rw [abs_of_pos h,div_mul_cancel₀ _ h.ne',Complex.exp_pi_mul_I]
  rw [contactFactor,h,mul_neg_one,← sub_eq_add_neg,← Complex.ofReal_one,
    ← Complex.ofReal_sub,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (show 0 < 1+r by linarith)]
  rfl

noncomputable def gapContacts (E : J → ℝ) (r : ℝ) : List ℝ → Matrix J J ℂ → Matrix J J ℂ
  | [], R => R
  | t :: ts, R => phaseContact (phaseAt t ∘ E) r (gapContacts E r ts R)

theorem gap_gate (E : J → ℝ) (t g : ℝ) :
    let U := phaseControl (phaseAt t ∘ E)
    Uᴴ * U = 1 ∧ Commute (jointLevels E g) U :=
  ⟨control_unit _ (fun i => phase_at_unit t (E i)),control_energy _ E g⟩

theorem gap_bounds (E : J → ℝ) (r : ℝ) (hr : 0 < r) (ts : List ℝ) (R : Matrix J J ℂ)
    (i j : J) :
    residual r ^ ts.length * ‖R i j‖ ≤ ‖gapContacts E r ts R i j‖ ∧
    ‖gapContacts E r ts R i j‖ ≤ ‖R i j‖ := by
  induction ts with
  | nil => simp [gapContacts]
  | cons t ts ih =>
    rw [gapContacts,phase_entry,norm_mul,List.length_cons,pow_succ',mul_assoc]
    have h : 0 ≤ residual r := by unfold residual; positivity
    exact ⟨mul_le_mul (residual_floor r hr t _ _) ih.1 (by positivity) (norm_nonneg _),
      (mul_le_of_le_one_left (norm_nonneg _) (spectral_factor r hr t _ _).2).trans ih.2⟩

theorem matched_gap (E : J → ℝ) (r : ℝ) (hr : 0 < r) (ts : List ℝ) (R : Matrix J J ℂ)
    {i j : J} (ne : E i ≠ E j) (hit : Real.pi / |E i - E j| ∈ ts) :
    ‖gapContacts E r ts R i j‖ ≤ residual r * ‖R i j‖ := by
  induction ts with
  | nil => simp at hit
  | cons t ts ih =>
    rw [gapContacts,phase_entry,norm_mul,Function.comp_apply,Function.comp_apply]
    rcases List.mem_cons.mp hit with rfl | rest
    · rw [residual_hit r hr _ _ ne]
      exact mul_le_mul_of_nonneg_left (gap_bounds E r hr ts R i j).2 (by unfold residual; positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (spectral_factor r hr t _ _).2).trans (ih rest)

theorem gap_rounds (E : J → ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ) (R : Matrix J J ℂ)
    {i j : J} (ne : E i ≠ E j) :
    ‖(gapContacts E r (gapTimes E))^[n] R i j‖ ≤ residual r ^ n * ‖R i j‖ := by
  have hit : Real.pi / |E i - E j| ∈ gapTimes E := by
    apply List.mem_map.mpr
    refine ⟨_,Finset.mem_toList.mpr (Finset.mem_erase.mpr
      ⟨abs_ne_zero.mpr (sub_ne_zero.mpr ne),?_⟩),rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (matched_gap E r hr _ _ ne hit).trans
      (mul_le_mul_of_nonneg_left ih (by unfold residual; positivity))

theorem gap_same (E : J → ℝ) (r : ℝ) (hr : 0 < r) (ts : List ℝ) (R : Matrix J J ℂ)
    {i j : J} (eq : E i = E j) :
    gapContacts E r ts R i j = R i j := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [gapContacts,phase_entry,ih,Function.comp_apply,Function.comp_apply,eq,
      (spectral_factor r hr t (E j) (E j)).1 rfl,one_mul]

variable {B : Type} [Fintype B] [DecidableEq B]

theorem balanced_gap (E : J → ℝ) (blk : J → B)
    (classes : ∀ i j, E i = E j ↔ blk i = blk j) (R : Matrix J J ℂ) :
    gapContacts E 1 (gapTimes E) R = pinch blk R := by
  ext i j
  simp only [pinch_apply,← classes]
  split
  · next h => exact gap_same E 1 one_pos _ _ h
  · next h =>
      have t := gap_rounds E 1 one_pos 1 R h
      simpa [residual] using t

noncomputable def gapRun (P : EnergyInputs J) : ℕ → Matrix J J ℂ
  | 0 => P.start.mat
  | m+1 => gapContacts (P.levels m) 1 (gapTimes (P.levels m))
      (unitaryConj (P.gate m) (gapRun P m))

theorem gap_history (G : QuantumHistory J B) (E : ℕ → J → ℝ)
    (matchE : ∀ m i j, E m i = E m j ↔ G.blk m i = G.blk m j) (m : ℕ) :
    gapRun ⟨G.ρ₀,G.U,G.unitary,E⟩ m = (G.state m).mat := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gapRun,ih,QuantumHistory.state_succ]
    exact balanced_gap (E m) (G.blk m) (matchE m) _

noncomputable def gapState (P : EnergyInputs J) (m : ℕ) : DensityMatrix J where
  mat := gapRun P m
  posSemidef := by
    have e : gapRun P m = ((energyHistory P).state m).mat :=
      gap_history (energyHistory P) P.levels (fun k => energy_classes (P.levels k)) m
    rw [e]
    exact ((energyHistory P).state m).posSemidef
  trace_eq_one := by
    have e : gapRun P m = ((energyHistory P).state m).mat :=
      gap_history (energyHistory P) P.levels (fun k => energy_classes (P.levels k)) m
    rw [e]
    exact ((energyHistory P).state m).trace_eq_one

theorem gap_density (G : QuantumHistory J B) (E : ℕ → J → ℝ)
    (matchE : ∀ m i j, E m i = E m j ↔ G.blk m i = G.blk m j) (m : ℕ) :
    gapState ⟨G.ρ₀,G.U,G.unitary,E⟩ m = PhaseOrbit.density G m := by
  rw [PhaseOrbit.density_eq]
  exact DensityMatrix.ext (gap_history G E matchE m)

theorem gap_survives (E : J → ℝ) (r : ℝ) (hr : 0 < r) (bias : r ≠ 1)
    (ts : List ℝ) (R : Matrix J J ℂ) {i j : J} (live : R i j ≠ 0) :
    gapContacts E r ts R i j ≠ 0 := by
  have pos : 0 < residual r := div_pos (abs_pos.mpr (sub_ne_zero.mpr bias.symm)) (by linarith)
  exact norm_pos_iff.mp ((mul_pos (pow_pos pos ts.length) (norm_pos_iff.mpr live)).trans_le
    (gap_bounds E r hr ts R i j).1)

open Jacobson MeasuredSpacetime HorizonPencil PhaseOrbit Spine SpineWitness Interlock
variable {d : ℕ} {H : Measurer d}

noncomputable def gapGain (D : Reading H) (L : EnergyReading D) (k : Fin d → ℝ) :=
  let G := (D.quantum.quantum k).hist
  let P : EnergyInputs (D.quantum.V k) := ⟨G.ρ₀,G.U,G.unitary,L.levels k⟩
  vonNeumannEntropy (gapState P (D.cut.pencil k).q) -
    vonNeumannEntropy (gapState P (D.cut.pencil k).p)

theorem gap_gain (D : Reading H) (L : EnergyReading D) (k : Fin d → ℝ) :
    gapGain D L k = entropy D k := by
  unfold gapGain
  dsimp only
  rw [gap_density _ _ (L.agrees k),gap_density _ _ (L.agrees k)]
  rfl

theorem finite_gap_field {X : Type} {r : Geometry.Region X d} {ms : MeasurerField r}
    (R : ∀ x, Reading (ms.measurer x)) (E : ∀ x, NoGap (R x)) (hd : 3 ≤ d)
    (L : ∀ x, EnergyReading (R x)) :
    (∃ Λ : ℝ, ∀ x : X,
      r.R x - ((1 / 2 : ℝ) * minkowskiTrace (r.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = (8 * Real.pi * newtonG ms.ħ ms.η) • r.T x) ↔
      ∀ x k, IsNull k → gapGain (R x) (L x) k =
        (ms.measurer x).η * (ms.measurer x).deltaA k := by
  rw [field R E hd]
  simp only [gap_gain,AreaLaw]

end GapContact


section RetainedPhase
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The same auxiliary participates throughout. Only the final joint state is reduced. -/
noncomputable def retainedGate (E : J → ℝ) : List ℝ → Matrix (J ⊕ J) (J ⊕ J) ℂ
  | [] => 1
  | t :: ts => phaseControl (phaseAt t ∘ E) * retainedGate E ts

noncomputable def retainedRead (E : J → ℝ) (r : ℝ) (ts : List ℝ) (R : Matrix J J ℂ) :=
  traceBath (unitaryConj (retainedGate E ts) (bathStart r R))

theorem retained_sum (E : J → ℝ) (ts : List ℝ) :
    retainedGate E ts = phaseControl (phaseAt ts.sum ∘ E) := by
  induction ts with
  | nil =>
    simp [retainedGate,phaseControl,Function.comp_def,phaseAt,fromBlocks_one]
  | cons t ts ih =>
    rw [retainedGate,ih]
    simp only [phaseControl,fromBlocks_multiply,one_mul,zero_mul,mul_zero,
      add_zero,zero_add,diagonal_mul_diagonal,List.sum_cons]
    congr 2
    funext i
    simp [phaseAt,add_mul,Complex.exp_add]

theorem retained_single (E : J → ℝ) (r : ℝ) (ts : List ℝ) (R : Matrix J J ℂ) :
    retainedRead E r ts R = phaseContact (phaseAt ts.sum ∘ E) r R := by
  rw [retainedRead,retained_sum]; rfl

theorem retained_inverse (E : J → ℝ) (ts : List ℝ) :
    retainedGate E (-ts.sum :: ts) = 1 := by
  rw [retained_sum,List.sum_cons,neg_add_cancel]
  simp [phaseControl,Function.comp_def,phaseAt,fromBlocks_one]

theorem retained_echo (E : J → ℝ) (r : ℝ) (hr : 0 ≤ r) (ts : List ℝ) (R : Matrix J J ℂ) :
    retainedRead E r (-ts.sum :: ts) R = R := by
  rw [retainedRead,retained_inverse]
  simpa [bathRead,exchangePath,exchangeTurn] using bath_return (0 : Matrix J J ℂ) r hr R

theorem triple_phase (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    -(1/2 : ℝ) ≤ (a * conj b).re ∨ -(1/2 : ℝ) ≤ (a * conj c).re ∨
      -(1/2 : ℝ) ≤ (b * conj c).re := by
  have h := Complex.normSq_nonneg (a+b+c)
  rw [Complex.normSq_add,Complex.normSq_add,add_mul,Complex.add_re,
    Complex.normSq_eq_norm_sq a,Complex.normSq_eq_norm_sq b,Complex.normSq_eq_norm_sq c,
    ha,hb,hc] at h
  by_contra! p
  linarith

theorem half_retained (r : ℝ) (hr : 0 ≤ r) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -(1/2 : ℝ) ≤ (a * conj b).re) : 1/2 ≤ ‖contactFactor r a b‖ := by
  rw [contactFactor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
    le_div_iff₀ (by linarith)]
  suffices q : (1/2 * (1+r))^2 ≤ Complex.normSq (1 + r * (a * conj b)) by
    rw [Complex.normSq_eq_norm_sq] at q
    nlinarith [norm_nonneg (1 + r * (a * conj b))]
  rw [Complex.normSq_add,map_mul,map_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq a,
    Complex.normSq_eq_norm_sq (conj b),Complex.norm_conj,ha,hb]
  simp only [map_one,one_mul,Complex.conj_re,Complex.mul_re (r : ℂ),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hr,sq_nonneg (1-r)]

theorem retained_triple (E : J → ℝ) (r : ℝ) (hr : 0 ≤ r) (ts : List ℝ)
    (R : Matrix J J ℂ) (i j k : J) :
    ‖R i j‖ / 2 ≤ ‖retainedRead E r ts R i j‖ ∨
    ‖R i k‖ / 2 ≤ ‖retainedRead E r ts R i k‖ ∨
    ‖R j k‖ / 2 ≤ ‖retainedRead E r ts R j k‖ := by
  let w := phaseAt ts.sum ∘ E
  have u (a : J) : ‖w a‖ = 1 := phase_at_unit _ _
  have bound (a b : J) (h : -(1/2 : ℝ) ≤ (w a * conj (w b)).re) :
      ‖R a b‖ / 2 ≤ ‖retainedRead E r ts R a b‖ := by
    rw [retained_single,phase_entry,norm_mul,div_eq_inv_mul,← one_div]
    exact mul_le_mul_of_nonneg_right (half_retained r hr _ _ (u a) (u b) h) (norm_nonneg _)
  exact (triple_phase _ _ _ (u i) (u j) (u k)).imp (bound i j)
    (Or.imp (bound i k) (bound j k))

theorem retained_hit (E : J → ℝ) (R : Matrix J J ℂ) {i j : J} (ne : E i ≠ E j) :
    retainedRead E 1 [Real.pi / |E i - E j|] R i j = 0 := by
  rw [retained_single,phase_entry,List.sum_singleton,Function.comp_apply,Function.comp_apply]
  have z := residual_hit 1 one_pos _ _ ne
  simp [residual] at z
  rw [z,zero_mul]

theorem retained_binary (E : J → ℝ) (x y : ℝ) (levels : ∀ i, E i = x ∨ E i = y)
    (R : Matrix J J ℂ) :
    retainedRead E 1 [Real.pi / |x-y|] R = pinch (energyLabel E) R := by
  ext i j
  simp only [pinch_apply,← energy_classes]
  split
  · next h =>
      rw [retained_single]
      exact gap_same E 1 one_pos [_] R h
  · next ne =>
      have d : |x-y| = |E i - E j| := by
        rcases levels i with a|a <;> rcases levels j with b|b <;>
          rw [a,b] at ne ⊢ <;> first | exact (ne rfl).elim | exact abs_sub_comm _ _
      rw [d]
      exact retained_hit E R ne

theorem retained_capacity (E : J → ℝ) :
    (∃ (r : ℝ) (_ : 0 ≤ r) (ts : List ℝ), ∀ ρ : DensityMatrix J,
      retainedRead E r ts ρ.mat = pinch (energyLabel E) ρ.mat) ↔
    ∃ x y : ℝ, ∀ i, E i = x ∨ E i = y := by
  constructor
  · rintro ⟨r,hr,ts,all⟩
    by_cases two : ∃ i j, E i ≠ E j
    · obtain ⟨i,j,ne⟩ := two
      refine ⟨E i,E j,fun k => ?_⟩
      by_contra! h
      let : Nonempty J := ⟨i⟩
      let ρ : DensityMatrix J := sqrtState ProbDist.uniform
      have pos (u v : J) : 0 < ‖ρ.mat u v‖ / 2 := by
        have hc : 0 < Fintype.card J := Fintype.card_pos
        simp [ρ,sqrtState,vecMulVec,sqrtAmp,ProbDist.uniform,hc.ne']
      have tri := retained_triple E r hr ts ρ.mat i j k
      simp only [all ρ,pinch_apply,← energy_classes,ite_eq_right ne,ite_eq_right h.1.symm,
        ite_eq_right h.2.symm,norm_zero,not_le.mpr (pos _ _),or_self] at tri
    push Not at two
    cases isEmpty_or_nonempty J with
    | inl empty => exact ⟨0,0,fun i => (empty.false i).elim⟩
    | inr non =>
      obtain ⟨i⟩ := non
      exact ⟨E i,E i,fun k => Or.inl (two k i)⟩
  · rintro ⟨x,y,h⟩
    exact ⟨1,zero_le_one,[Real.pi / |x-y|],fun ρ => retained_binary E x y h ρ.mat⟩

theorem reuse_criterion (E : J → ℝ) :
    (∃ (r : ℝ) (_ : 0 ≤ r) (ts : List ℝ), ∀ ρ : DensityMatrix J,
      retainedRead E r ts ρ.mat = gapContacts E 1 (gapTimes E) ρ.mat) ↔
    ∃ x y : ℝ, ∀ i, E i = x ∨ E i = y := by
  simp only [balanced_gap E (energyLabel E) (energy_classes E)]
  exact retained_capacity E

theorem fresh_echo_loss (E : J → ℝ) (R : Matrix J J ℂ) {i j : J} (ne : E i ≠ E j) :
    let t := Real.pi / |E i - E j|
    retainedRead E 1 [-t,t] R = R ∧ gapContacts E 1 [-t,t] R i j = 0 := by
  intro t
  constructor
  · simpa only [List.sum_singleton] using retained_echo E 1 zero_le_one [t] R
  · have h := matched_gap E 1 one_pos [-t,t] R ne (by simp [t])
    simpa [residual] using h

end RetainedPhase

end CurrentVote

end FinitePeak

end CurrentMetric

end CountMetric

end QuarterField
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
#print axioms lag_zero
#print axioms lag_move
#print axioms local_entry
#print axioms lag_local
#print axioms extended
#print axioms start_lag
#print axioms stored_lag
#print axioms reuse
#print axioms places_succ
#print axioms places_dvd
#print axioms places_pos
#print axioms digit_eq
#print axioms low_digit
#print axioms safe_schedule
#print axioms single_ring
#print axioms distinguish
#print axioms address_bound
#print axioms minimum_ring
#print axioms sector_step
#print axioms local_symmetry
#print axioms symmetry
#print axioms untouched
#print axioms blind_register
#print axioms hidden_history
#print axioms sector_window
#print axioms ring_eq
#print axioms ring_field
#print axioms area_capacity
#print axioms moved_entropy
#print axioms total_entropy
#print axioms accumulated
#print axioms correlations_eq
#print axioms correlation_field
#print axioms monotone_prefix
#print axioms address_iff
#print axioms word_next
#print axioms path_exists
#print axioms slice_step
#print axioms branch_entry
#print axioms blank_slice
#print axioms read_path
#print axioms encoded_inj
#print axioms read_law
#print axioms read_entropy
#print axioms truncate_law
#print axioms snapshot_law
#print axioms clear_address
#print axioms recorded_eq
#print axioms read_bounds
#print axioms price_iff
#print axioms affordable
#print axioms tight_read_iff
#print axioms tight_of_exact
#print axioms read_balance
#print axioms read_field
#print axioms decoded_step
#print axioms counted
#print axioms read_tight
#print axioms advance_step
#print axioms advance_path
#print axioms register_law
#print axioms register_decodes
#print axioms write_heat
#print axioms charge_later
#print axioms split_bounds
#print axioms read_funds
#print axioms read_ledgers
#print axioms growth_nonneg
#print axioms device_load
#print axioms device_info
#print axioms device_heat
#print axioms duration_nonneg
#print axioms clock_count
#print axioms reserve_minimal
#print axioms surface_count
#print axioms realize_readable
#print axioms realize_tight
#print axioms realize_amount
#print axioms realize_mergeFree
#print axioms saturated_iff
#print axioms saturation_balance
#print axioms single_growth
#print axioms tuned_growth
#print axioms tuned_matches
#print axioms reading_iff
#print axioms calibrated_exact
#print axioms scheduled_field
#print axioms point_temperature
#print axioms point_flux
#print axioms common_schedule
#print axioms one_balances
#print axioms calibrated_price
#print axioms necessary_form
#print axioms normalized_temp
#print axioms local_iff
#print axioms scale_growth
#print axioms size_floor
#print axioms unbounded_ring
#print axioms contact_load
#print axioms threshold_iff
#print axioms least_reset
#print axioms contact_excess
#print axioms raw_diverges
#print axioms excess_limit
#print axioms calibrated_iff
#print axioms excess_field
#print axioms fan_response
#print axioms fan_flux
#print axioms fan_area
#print axioms null_agree
#print axioms finite_field
#print axioms tensor_unique
#print axioms cooler_ground
#print axioms moving_ground
#print axioms moving_last
#print axioms moving_pop
#print axioms moving_gain
#print axioms running_base
#print axioms running_heat
#print axioms running_reset
#print axioms running_field
#print axioms sign_diag
#print axioms flip_unit
#print axioms same_pinching
#print axioms flip_decomposition
#print axioms residual_cost
#print axioms sign_gap
#print axioms moving_information
#print axioms sign_flux_exact
#print axioms running_correlations
#print axioms gate_field
#print axioms gate_energy_limit
#print axioms origin_balance
#print axioms rest_test
#print axioms series_iff
#print axioms chart_source
#print axioms chart_field
#print axioms triad_tests
#print axioms reverse_frame
#print axioms frame_sum
#print axioms frame_equation
#print axioms frame_shape
#print axioms flow_observations
#print axioms flow_area_iff
#print axioms flow_field
#print axioms flow_realization
#print axioms triad_flow
#print axioms one_area
#print axioms current_change
#print axioms wave_escape
#print axioms current_branch
#print axioms current_clock
#print axioms finite_drawdown
#print axioms current_criterion
#print axioms current_field
#print axioms arbitrary_drawdown
#print axioms initial_projection
#print axioms clock_sign
#print axioms one_direction
#print axioms minimal_load
#print axioms minimal_clock
#print axioms initial_field
#print axioms symmetric_no_clock
#print axioms persistent_deficit
#print axioms recenter_first
#print axioms recenter_solves
#print axioms finite_turn
#print axioms turning_budget
#print axioms long_finite
#print axioms writes_bound
#print axioms profile_energy
#print axioms profile_source
#print axioms stress_split
#print axioms coupling_amplitude
#print axioms profile_identity
#print axioms profile_necessity
#print axioms deficit_field
#print axioms term_clock
#print axioms metric_shift
#print axioms finite_field_window
#print axioms current_split
#print axioms shift_currents
#print axioms load_split
#print axioms hidden_dimension
#print axioms extra_current
#print axioms projected_load
#print axioms projected_clock
#print axioms projected_field
#print axioms arbitrary_hidden
#print axioms turn_add
#print axioms turn_undo
#print axioms turn_invisible
#print axioms spin_readout
#print axioms spin_load
#print axioms pair_load
#print axioms spin_law
#print axioms stationary_iff
#print axioms hidden_oscillator
#print axioms rotating_field
#print axioms pair_sub
#print axioms pair_sym
#print axioms pair_pos
#print axioms reflect_twice
#print axioms reflect_load
#print axioms reflect_target
#print axioms switch_laws
#print axioms switch_neg
#print axioms boundary_exchange
#print axioms fixed_term_clock
#print axioms switch_obstruction
#print axioms offset_required
#print axioms exchange_conserved
#print axioms exchange_reverse
#print axioms bounce_first
#print axioms bounce_square
#print axioms bounce_law
#print axioms exchange_continuity
#print axioms exchange_equation
#print axioms exchange_field
#print axioms bounce_clocks
#print axioms bounce_stress
#print axioms bounce_negative
#print axioms bounce_density
#print axioms exchange_area
#print axioms unit_exists
#print axioms mode_read
#print axioms mode_pair
#print axioms visible_modes
#print axioms hidden_modes
#print axioms lift_law
#print axioms array_reduction
#print axioms lift_load
#print axioms array_field
#print axioms array_bounce
#print axioms exchange_offset
#print axioms exchange_bound
#print axioms bounded_clock
#print axioms exchange_clocks
#print axioms array_clocks
#print axioms bounded_slope
#print axioms exchange_turn
#print axioms exchange_deficit
#print axioms array_gap
#print axioms history_iff
#print axioms history_wave
#print axioms history_accel
#print axioms history_square
#print axioms history_mode
#print axioms history_calibration
#print axioms history_field
#print axioms history_reverse
#print axioms history_static
#print axioms history_lambda
#print axioms history_prediction
#print axioms energy_slope
#print axioms three_levels
#print axioms slope_limit
#print axioms fit_limit
#print axioms sampled_wave
#print axioms sample_speed
#print axioms noisy_samples
#print axioms six_fit
#print axioms six_gate
#print axioms finite_gate
#print axioms curve_forward
#print axioms curve_mode_deriv
#print axioms curve_product
#print axioms force_smooth
#print axioms curve_flat
#print axioms curve_converse
#print axioms curve_balance
#print axioms curve_array
#print axioms curve_field
#print axioms curve_fit
#print axioms gate_criterion
#print axioms gate_prediction
#print axioms frame_excluded
#print axioms scan_shape
#print axioms shape_capacity
#print axioms scan_criterion
#print axioms scan_response
#print axioms scan_energy
#print axioms scan_source
#print axioms scan_coupling
#print axioms scan_field
#print axioms current_projection
#print axioms current_dynamics
#print axioms current_smooth
#print axioms current_frame
#print axioms current_profile
#print axioms normalized_current
#print axioms current_iff
#print axioms spatial_drive
#print axioms transport_iff
#print axioms current_spine
#print axioms axis_shape
#print axioms axis_scan
#print axioms match_cone
#print axioms match_metric
#print axioms null_clock
#print axioms orientation_from_continuity
#print axioms matched_transport
#print axioms matched_path_iff
#print axioms readings_metric
#print axioms measured_spine
#print axioms reference_connection
#print axioms reference_iff
#print axioms reference_scale
#print axioms matched_parallel
#print axioms affine_ratio
#print axioms clock_flux_iff
#print axioms flux_unique
#print axioms reference_unique
#print axioms clock_metric
#print axioms flux_spine
#print axioms batch_affordable
#print axioms batch_remainder
#print axioms batch_spend
#print axioms spend_rate
#print axioms matched_limits
#print axioms batch_information
#print axioms batch_clock
#print axioms packing_ratio
#print axioms ratio_clock
#print axioms packing_spine
#print axioms batch_growth
#print axioms address_positive
#print axioms address_limit
#print axioms address_split
#print axioms full_limit
#print axioms full_rate
#print axioms full_plateau
#print axioms extra_limit
#print axioms full_information
#print axioms extra_clock
#print axioms reset_comparison
#print axioms pointer_observed
#print axioms pointer_price
#print axioms pointer_clear
#print axioms retained_clear
#print axioms joint_clear
#print axioms pointer_ledger
#print axioms copy_ledger
#print axioms finite_clearance
#print axioms reset_growth
#print axioms bit_growth
#print axioms retain_bit
#print axioms retention_required
#print axioms retention_cost
#print axioms retained_clock
#print axioms joint_ledger
#print axioms joint_capacity
#print axioms copy_marginals
#print axioms copy_prices
#print axioms joint_threshold
#print axioms array_entropy
#print axioms independent_price
#print axioms shared_price
#print axioms joint_growth
#print axioms shared_limit
#print axioms joint_scale
#print axioms joint_clock
#print axioms share_involution
#print axioms share_recovers
#print axioms share_visible
#print axioms share_law
#print axioms share_energy
#print axioms hidden_entropy
#print axioms auxiliary_reset
#print axioms sharing_price
#print axioms sharing_scale
#print axioms sharing_clock
#print axioms sharing_balance
#print axioms fresh_obstruction
#print axioms battery_ready
#print axioms battery_involution
#print axioms battery_energy
#print axioms basis_unitary
#print axioms basis_conserves
#print axioms basis_entry
#print axioms battery_pinching
#print axioms battery_entropy
#print axioms battery_average
#print axioms share_unitary
#print axioms sharing_transfer
#print axioms transfer_extreme
#print axioms reservoir_span
#print axioms charge_span
#print axioms clock_span
#print axioms energy_unitary
#print axioms phase_difference
#print axioms transfer_echo
#print axioms half_entry
#print axioms half_zero
#print axioms gap_keeps
#print axioms gap_kills
#print axioms gap_average
#print axioms gap_fixed
#print axioms blind_half
#print axioms transfer_readout
#print axioms gap_positive
#print axioms transfer_spine
#print axioms transfer_marginal
#print axioms transfer_system
#print axioms transfer_budget
#print axioms transfer_contrast
#print axioms ladder_heat
#print axioms rung_separates
#print axioms ladder_read
#print axioms ladder_spacing
#print axioms ladder_field
#print axioms passive_drift
#print axioms passive_obstruction
#print axioms return_joint
#print axioms retained_entropy
#print axioms reuse_budget
#print axioms reuse_shortfall
#print axioms write_reversible
#print axioms write_basis
#print axioms write_unitary
#print axioms written_entry
#print axioms written_return
#print axioms written_pointer
#print axioms write_obstruction
#print axioms written_budget
#print axioms travel_group
#print axioms line_trace
#print axioms line_rewind
#print axioms bit_trace
#print axioms ring_trace
#print axioms ring_window
#print axioms line_budget
#print axioms line_history
#print axioms head_cancel
#print axioms head_group
#print axioms head_local
#print axioms head_read
#print axioms head_budget
#print axioms head_mirror
#print axioms head_direction
#print axioms head_product
#print axioms head_growth
#print axioms selector_cancel
#print axioms switch_group
#print axioms switch_memory
#print axioms switch_record
#print axioms tagged_entropy
#print axioms switch_split
#print axioms switch_arrow
#print axioms switch_balance
#print axioms switch_clear
#print axioms switch_price
#print axioms price_population
#print axioms scan_population
#print axioms scan_exact
#print axioms switch_field
#print axioms oscillator_bias
#print axioms oscillator_arrow
#print axioms record_marginal
#print axioms record_product
#print axioms record_control
#print axioms controller_entropy
#print axioms gate_control
#print axioms gate_record_entropy
#print axioms gate_population
#print axioms quantum_readings
#print axioms controller_field
#print axioms perm_entry
#print axioms tick_entry
#print axioms tick_next
#print axioms tick_run
#print axioms tick_return
#print axioms tick_blank
#print axioms tick_read
#print axioms orbit_blank
#print axioms clock_joint
#print axioms clock_reset
#print axioms clock_entropy
#print axioms orbit_population
#print axioms orbit_reading
#print axioms orbit_responses
#print axioms orbit_field
#print axioms sweep_step
#print axioms slide_chain
#print axioms slide_inverse
#print axioms slide_stored
#print axioms slide_slot
#print axioms edge_run
#print axioms sweep_run
#print axioms sweep_joint
#print axioms sweep_reset
#print axioms sweep_memory
#print axioms sweep_pair
#print axioms sweep_population
#print axioms sweep_responses
#print axioms sweep_field
#print axioms sweep_choice
#print axioms retain_state
#print axioms tick_pointer
#print axioms retain_run
#print axioms sweep_retained
#print axioms retained_reset
#print axioms retained_pair
#print axioms first_datum
#print axioms retained_gain
#print axioms hidden_gain
#print axioms copied_population
#print axioms return_projector
#print axioms intact_score
#print axioms return_collision
#print axioms release_blank
#print axioms copied_data
#print axioms score_law
#print axioms intact_data
#print axioms thermal_score
#print axioms score_dephasing
#print axioms score_frequency
#print axioms score_entropy
#print axioms selected_entropy
#print axioms reset_test
#print axioms tie_undisturbed
#print axioms tie_rate
#print axioms tie_frequency
#print axioms centre_inside
#print axioms tie_side
#print axioms band_certificate
#print axioms band_limit
#print axioms band_frequency
#print axioms tie_gap
#print axioms band_selection
#print axioms tie_interval
#print axioms band_field
#print axioms bias_half
#print axioms power_separation
#print axioms contrast_distance
#print axioms tie_distance
#print axioms tie_ambiguous
#print axioms tie_moments
#print axioms tie_covariance
#print axioms tie_variance
#print axioms tie_tail
#print axioms false_accept
#print axioms batch_decision
#print axioms search_range
#print axioms search_total
#print axioms search_risk
#print axioms search_certificate
#print axioms angular_order
#print axioms rate_cover
#print axioms adaptive_frequency
#print axioms search_budget
#print axioms trial_risk
#print axioms trial_shrink
#print axioms sampled_frequency
#print axioms sampled_mode
#print axioms inferred_base
#print axioms inferred_limit
#print axioms inferred_flux
#print axioms inferred_information
#print axioms inferred_signal
#print axioms ideal_accurate
#print axioms uniform_trial
#print axioms array_risk
#print axioms uniform_array
#print axioms joint_risk
#print axioms event_overlap
#print axioms sampled_unique
#print axioms sampled_horizon
#print axioms tape_sum
#print axioms draw_event
#print axioms constant_event
#print axioms replay_law
#print axioms mode_event
#print axioms record_samples
#print axioms recorded_horizon
#print axioms first_positive
#print axioms first_marginal
#print axioms tape_floor
#print axioms batch_positive
#print axioms record_floor
#print axioms record_clear
#print axioms search_growth
#print axioms search_reset
#print axioms decision_suffices
#print axioms choices_recover
#print axioms choices_reset
#print axioms copy_defers
#print axioms product_event
#print axioms left_event
#print axioms right_event
#print axioms point_event
#print axioms bank_events
#print axioms map_product
#print axioms singleton_event
#print axioms mapped_event
#print axioms visit_law
#print axioms compute_reverse
#print axioms compute_clean
#print axioms read_replay
#print axioms controller_samples
#print axioms source_floor
#print axioms controller_horizon
#print axioms reuse_correlated
#print axioms advance_iterate
#print axioms supply_period
#print axioms cycle_law
#print axioms cycle_records
#print axioms independent_budget
#print axioms sharp_budget
#print axioms atom_gap
#print axioms image_mass
#print axioms finite_support_limit
#print axioms finite_separation
#print axioms record_separation
#print axioms operate_reflect
#print axioms feedback_reflect
#print axioms trace_reflect
#print axioms advantage_sum
#print axioms feedback_bound
#print axioms feedback_balanced
#print axioms independent_feedback
#print axioms passive_move
#print axioms inspect_passive
#print axioms direction_optimal
#print axioms direction_iff
#print axioms reference_marginals
#print axioms pair_match
#print axioms reference_gap
#print axioms reference_positive
#print axioms calibration_direction
#print axioms contact_undo
#print axioms contact_mirror
#print axioms contact_reverse
#print axioms contact_ready
#print axioms supply_invariant
#print axioms contact_law
#print axioms head_reflected
#print axioms local_balance
#print axioms oriented_probe
#print axioms contact_price
#print axioms calibration_inverse
#print axioms mixed_density
#print axioms mixed_ring
#print axioms mixed_info
#print axioms mixed_symmetry
#print axioms mixed_product
#print axioms mixed_blind
#print axioms entropy_direction
#print axioms full_support_blind
#print axioms mixed_clear
#print axioms supported_blind
#print axioms direction_surcharge
#print axioms noisy_calibration
#print axioms mixed_local_balance
#print axioms swap_polarity
#print axioms contact_walk
#print axioms contact_echo
#print axioms lap_symmetry
#print axioms lap_blind
#print axioms product_polarity
#print axioms memory_bias
#print axioms memory_growth
#print axioms even_walk
#print axioms gate_walk
#print axioms memory_reflection
#print axioms walk_price
#print axioms gate_peak
#print axioms latch_reverse
#print axioms latch_run
#print axioms latch_lap
#print axioms latch_echo
#print axioms saved_law
#print axioms saved_gap
#print axioms saved_price
#print axioms saved_closed
#print axioms latch_balance
#print axioms gate_latch
#print axioms latch_position
#print axioms latch_offset
#print axioms phased_mirror
#print axioms phase_bound
#print axioms random_phase
#print axioms phase_reset
#print axioms prepared_phase
#print axioms phase_first
#print axioms phase_contrast
#print axioms shared_density
#print axioms shared_marginals
#print axioms shared_information
#print axioms pair_average
#print axioms pair_preserved
#print axioms shared_uniform
#print axioms exchange_law
#print axioms exchange_bill
#print axioms pair_contrast
#print axioms phase_resource
#print axioms pair_resource
#print axioms movePair_entropy
#print axioms pair_extended
#print axioms pair_total
#print axioms pair_local
#print axioms pair_factor
#print axioms pair_system
#print axioms pair_register
#print axioms pair_information
#print axioms pair_timing
#print axioms pair_window
#print axioms pair_gain_eq
#print axioms pair_field
#print axioms pair_contrast_field
#print axioms bit_chance
#print axioms bit_readout
#print axioms uniform_split
#print axioms ring_readout
#print axioms ring_required
#print axioms split_readout
#print axioms supply_size
#print axioms scan_law
#print axioms pair_required
#print axioms ring_entropy
#print axioms readout_contrast
#print axioms readout_field
#print axioms trit_law
#print axioms word_law
#print axioms aux_law
#print axioms word_match_law
#print axioms trit_size
#print axioms bank_reservoir
#print axioms compare_supply
#print axioms words_fit
#print axioms end_reservoir
#print axioms word_dephase
#print axioms word_field
#print axioms swap_cancel
#print axioms quarter_mean
#print axioms flag_total
#print axioms flag_tie
#print axioms quarter_total
#print axioms flag_mismatch
#print axioms quarter_limit
#print axioms word_quarter
#print axioms quarter_account
#print axioms quarter_information
#print axioms comparison_entropy
#print axioms comparison_limit
#print axioms comparison_price
#print axioms comparison_shortfall
#print axioms quarter_gap
#print axioms quarter_response
#print axioms quarter_flux
#print axioms quarter_correlations
#print axioms quarter_field
#print axioms quarter_fit
#print axioms finite_comparison
#print axioms local_rate
#print axioms zip_law
#print axioms output_comparisons
#print axioms recover_collision
#print axioms read_rate
#print axioms output_risk
#print axioms mode_consistent
#print axioms mode_identified
#print axioms read_rate_field
#print axioms certain_limit
#print axioms prob_pair
#print axioms prob_unique
#print axioms prob_sum
#print axioms prob_transfer
#print axioms bank_consistent
#print axioms noisy_energy
#print axioms noisy_flux_iff
#print axioms noisy_test_iff
#print axioms noisy_field
#print axioms count_error
#print axioms prob_pull
#print axioms shot_population
#print axioms counted_response
#print axioms reference_count
#print axioms counted_information
#print axioms count_marginal
#print axioms count_energy_limit
#print axioms count_info_limit
#print axioms count_transfer
#print axioms counted_field
#print axioms count_balance
#print axioms source_curvature
#print axioms count_einstein
#print axioms canonical_conserved
#print axioms canonical_read
#print axioms conserved_shift
#print axioms source_family
#print axioms cone_counts
#print axioms count_focus_iff
#print axioms forward_iff
#print axioms metric_counts
#print axioms count_reversal
#print axioms counted_triad
#print axioms level_counts
#print axioms span_pos
#print axioms wave_interpolate
#print axioms exact_wave
#print axioms level_unique
#print axioms reversal_level
#print axioms interpolate_cont
#print axioms two_point_metric
#print axioms load_deriv
#print axioms load_projection
#print axioms load_profile
#print axioms frame_load
#print axioms triad_load
#print axioms load_geometry
#print axioms load_exists
#print axioms load_unique
#print axioms load_clock
#print axioms load_range
#print axioms load_interval_field
#print axioms drive_projection
#print axioms load_count_limit
#print axioms count_identifies_current
#print axioms load_reverse
#print axioms current_reversal_iff
#print axioms reversal_counts
#print axioms hidden_reversal
#print axioms hidden_threshold
#print axioms residual_fixed
#print axioms residual_pair
#print axioms write_involutive
#print axioms polarity_law
#print axioms polarity_majority
#print axioms polarity_price
#print axioms hidden_channel
#print axioms control_laws
#print axioms control_hit
#print axioms control_price
#print axioms polarity_feedback
#print axioms reserve_field
#print axioms reserve_range
#print axioms reserve_unique
#print axioms reserve_balance
#print axioms exchange_components
#print axioms exchange_needs_pressure
#print axioms live_offset
#print axioms live_field
#print axioms pressure_read
#print axioms current_exchange_field
#print axioms fit_required
#print axioms fit_dynamics
#print axioms fit_profile
#print axioms fit_array
#print axioms fit_field
#print axioms fit_excludes_free
#print axioms fit_pair
#print axioms gap_acceleration
#print axioms noisy_gap
#print axioms gap_stress
#print axioms gap_counts
#print axioms gap_decision
#print axioms count_gap_test
#print axioms bounce_gap
#print axioms event_cover
#print axioms peak_tail
#print axioms peak_budget
#print axioms probe_order
#print axioms finite_peak_test
#print axioms bounce_population
#print axioms window_positive
#print axioms window_small
#print axioms free_pair
#print axioms free_window
#print axioms thermal_ready
#print axioms geometric_ready
#print axioms window_alarm
#print axioms design_mono
#print axioms window_test
#print axioms thermal_window
#print axioms moved_wave
#print axioms translate_derivative
#print axioms moved_law
#print axioms moved_order
#print axioms moved_peak
#print axioms peak_swap
#print axioms moved_reverse
#print axioms peak_blind
#print axioms ordered_tail
#print axioms ordered_center
#print axioms relative_symmetry
#print axioms batch_reversal
#print axioms relative_reversal
#print axioms relative_error
#print axioms oriented_law
#print axioms orientation_price
#print axioms relative_price
#print axioms relative_write
#print axioms relative_no_choice
#print axioms record_components
#print axioms anchors_iff
#print axioms sample_exact
#print axioms anchor_reset
#print axioms network_risk
#print axioms component_hidden
#print axioms component_price
#print axioms align_inverse
#print axioms align_relative
#print axioms align_reverse
#print axioms align_local
#print axioms crowd_majority
#print axioms crowd_align
#print axioms crowd_reverse
#print axioms crowd_fair
#print axioms crowd_price
#print axioms crowd_uniform_price
#print axioms sample_mark_exact
#print axioms sample_align
#print axioms alignment_stable
#print axioms alignment_no_capture
#print axioms pulse_inverse
#print axioms pulse_read
#print axioms pulse_lift
#print axioms board_inverse
#print axioms pulse_consensus
#print axioms pulse_corner
#print axioms pulse_branches
#print axioms moved_speed
#print axioms moved_balance
#print axioms bounce_current
#print axioms bounce_board
#print axioms balance_riccati
#print axioms riccati_unique
#print axioms bounce_unique
#print axioms bounce_array_unique
#print axioms bounce_slice
#print axioms bounce_pulse
#print axioms bounce_time
#print axioms bounce_load_path
#print axioms smooth_pulse
#print axioms bounce_wait
#print axioms no_common_wait
#print axioms blend_ends
#print axioms drive_work
#print axioms drive_field
#print axioms drive_array
#print axioms drive_match
#print axioms pulse_path
#print axioms board_path
#print axioms pulse_work
#print axioms board_needs_drive
#print axioms acceleration_budget
#print axioms return_budget
#print axioms pulse_ceiling
#print axioms pulse_speed
#print axioms pulse_budget
#print axioms pulse_duration
#print axioms drive_square
#print axioms fast_drive
#print axioms fast_limit
#print axioms current_duration
#print axioms challenge_count
#print axioms challenge_single
#print axioms challenge_pivot
#print axioms challenge_identifies
#print axioms transcript_bound
#print axioms challenge_capacity
#print axioms challenge_echo
#print axioms area_boundary
#print axioms return_area
#print axioms challenge_return
#print axioms challenge_gap
#print axioms hidden_switch
#print axioms response_geometry
#print axioms response_undo
#print axioms response_average
#print axioms response_reset
#print axioms response_correct
#print axioms hidden_dephase
#print axioms response_coherence
#print axioms response_symmetry
#print axioms symmetric_reply
#print axioms single_reply
#print axioms switch_diagonal
#print axioms switch_relative
#print axioms switch_entry
#print axioms switch_sectors
#print axioms qubit_switch
#print axioms switch_reads_entry
#print axioms sign_switch
#print axioms switch_capacity
#print axioms energy_reply
#print axioms turn_group
#print axioms turn_word
#print axioms joint_uniform
#print axioms word_real
#print axioms word_switch
#print axioms word_toggle
#print axioms word_cancel
#print axioms word_average
#print axioms component_channel
#print axioms component_design
#print axioms thermal_components
#print axioms packet_scale
#print axioms packet_unit
#print axioms packet_joint_unit
#print axioms packet_entropy
#print axioms phase_swap
#print axioms packet_entry
#print axioms packet_pinched
#print axioms packet_balance
#print axioms packet_complete
#print axioms packet_reset
#print axioms packet_probe
#print axioms packet_control
#print axioms packet_witness
#print axioms digit_injective
#print axioms observer_balance
#print axioms observer_prices
#print axioms observer_signal
#print axioms observer_total
#print axioms observer_binary
#print axioms observer_only
#print axioms observer_obstruction
#print axioms observer_field
#print axioms target_inverse
#print axioms target_order
#print axioms slope_witness
#print axioms competition_iff
#print axioms target_between
#print axioms target_window
#print axioms relative_pair
#print axioms comparison_ceiling
#print axioms pattern_gibbs
#print axioms pattern_window
#print axioms overlap_sum
#print axioms overlap_site
#print axioms overlap_rival
#print axioms overlap_shift
#print axioms overlap_test
#print axioms overlap_window
#print axioms overlap_bound
#print axioms overlap_dominant
#print axioms overlap_energy_gap
#print axioms jump_cancel
#print axioms thermal_jump
#print axioms collective_balance
#print axioms bath_residual
#print axioms bath_fixed
#print axioms bath_selection
#print axioms port_scale
#print axioms port_unit
#print axioms port_rates
#print axioms port_steady
#print axioms port_unique
#print axioms interference_port
#print axioms port_window
#print axioms port_current
#print axioms current_selection
#print axioms port_decay
#print axioms ground_relaxes
#print axioms port_relaxes
#print axioms ground_path
#print axioms port_capture
#print axioms export_law
#print axioms fill_derivative
#print axioms fill_run
#print axioms selection_export
#print axioms exchange_adjoint
#print axioms exchange_unit
#print axioms trace_blocks
#print axioms exchange_diff
#print axioms drift_smul
#print axioms read_response
#print axioms bath_return
#print axioms exchange_energy
#print axioms port_energy
#print axioms contact_pair
#print axioms contact_selection
#print axioms control_unit
#print axioms control_energy
#print axioms phase_entry
#print axioms factor_small
#print axioms phase_contacts
#print axioms empty_contact
#print axioms contact_dephase
#print axioms finite_survival
#print axioms contact_history_limit
#print axioms contact_state_limit
#print axioms density_spectrum
#print axioms entropy_trace
#print axioms entropy_limit
#print axioms phase_density
#print axioms history_density
#print axioms batch_entropy
#print axioms batch_gain_limit
#print axioms batch_budget
#print axioms batch_field
#print axioms phase_at_unit
#print axioms phase_wrap
#print axioms phase_resolve
#print axioms phase_alias
#print axioms spectral_entry
#print axioms spectral_factor
#print axioms spectral_decay
#print axioms spectral_cut
#print axioms energy_classes
#print axioms spectral_history
#print axioms energy_limit
#print axioms energy_density
#print axioms energy_entropy
#print axioms energy_gain_limit
#print axioms energy_field
#print axioms residual_lt
#print axioms residual_floor
#print axioms residual_hit
#print axioms gap_gate
#print axioms gap_bounds
#print axioms matched_gap
#print axioms gap_rounds
#print axioms gap_same
#print axioms balanced_gap
#print axioms gap_history
#print axioms gap_density
#print axioms gap_survives
#print axioms gap_gain
#print axioms finite_gap_field
#print axioms retained_sum
#print axioms retained_single
#print axioms retained_inverse
#print axioms retained_echo
#print axioms triple_phase
#print axioms half_retained
#print axioms retained_triple
#print axioms retained_hit
#print axioms retained_binary
#print axioms retained_capacity
#print axioms reuse_criterion
#print axioms fresh_echo_loss
end
end SpineCutBudget.Orbit
