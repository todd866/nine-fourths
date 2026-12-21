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
end
end SpineCutBudget.Orbit
