import Unification.RegistrationHeat.ContactDimension

/-!
# Access to correlations and reversal of the sign gate

Compare coherent reversal with any unitary acting on the reduced probe
alone. Energy refers to the excited population times a positive gap.
Returning that energy to a usable store is a separate physical requirement.
-/

namespace Unification.RegistrationCore.ThermalDigits.ContactRecovery

open Filter Topology Landauer MeasurementAsErasure InfiniteLadder Matrix
open Jacobson ContactField Response CutStationarity ContactDimension
open PhaseOrbit.Retarded.Tape.Hidden.Exchange.PhaseFlow.Pointer.Wave.Box.MixedPort.Compare
  (classicalState)
open scoped Kronecker ComplexOrder

noncomputable section

def undo {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (h : Uᴴ * U = 1) (ρ : DensityMatrix ι) :=
  unitaryConjDensity (U := Uᴴ) (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mpr h]) ρ

theorem undo_apply {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (h : Uᴴ * U = 1) (ρ : DensityMatrix ι) : undo h (unitaryConjDensity h ρ) = ρ :=
  DensityMatrix.ext (unitaryConj_invertible (mul_eq_one_comm.mpr h) h ρ.mat).1

variable (P : LadderState ℕ) {q : ℝ} (hq : 0 < q)

theorem coherent (k l : ℕ) (x : ℝ) :
    let restored := undo (ContactField.unit k Real.pi) (signJoint P hq k l x)
    undo (Response.unitary x) (margL restored) = classicalState (pair P hq l) ∧
    CutStationarity.mutualInfo restored = 0 := by
  dsimp only [signJoint]
  rw [undo_apply,mutualInfo_kron]
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  let M := classicalState (reservoir hq k)
  have e : margL (kronDensity R M) = R := DensityMatrix.ext (by
    show partialTraceRight (R.mat ⊗ₖ M.mat) = R.mat
    rw [partialTraceRight_kron,M.trace_eq_one,one_smul])
  exact ⟨by rw [e]; exact undo_apply _ _,rfl⟩

/-- An isolated unitary cannot lower the excited population of a
diagonal qubit whose excited level is no more likely than its ground level. -/
theorem passive (ρ : DensityMatrix Qubit)
    (diag : ∀ i j, i ≠ j → ρ.mat i j = 0)
    (low : (diagDist ρ).prob 1 ≤ 1/2)
    {U : Matrix Qubit Qubit ℂ} (h : Uᴴ * U = 1) :
    (diagDist ρ).prob 1 ≤ (diagDist (unitaryConjDensity h ρ)).prob 1 := by
  have sum := (diagDist ρ).sum_eq_one
  rw [Fin.sum_univ_two] at sum
  have cmp : (ρ.mat 1 1).re ≤ (ρ.mat 0 0).re := by
    change (diagDist ρ).prob 1 ≤ (diagDist ρ).prob 0
    linarith
  have row := congrArg (fun M => (M 1 1).re) (mul_eq_one_comm.mpr h)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] at row
  change (ρ.mat 1 1).re ≤ (unitaryConj U ρ.mat 1 1).re
  simp [unitaryConj,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
    diag 0 1 (by decide),diag 1 0 (by decide)]
  have nonneg := mul_nonneg (sub_nonneg.mpr cmp)
    (add_nonneg (sq_nonneg (U 1 0).re) (sq_nonneg (U 1 0).im))
  linear_combination nonneg - (ρ.mat 1 1).re * row

theorem local_bound {k : ℕ} (exactGate : ExactSign hq k) (l : ℕ) (x : ℝ)
    (low : pop (last P hq l) x ≤ 1/2)
    {U : Matrix Qubit Qubit ℂ} (h : Uᴴ * U = 1) :
    let ρ := margL (signJoint P hq k l x)
    (diagDist ρ).prob 1 ≤ (diagDist (unitaryConjDensity h ρ)).prob 1 := by
  rw [sign_system P hq exactGate,final_eq]
  apply passive _ _ _ h
  · intro i j ne
    rw [QuantumHistory.state_succ,pinchDensity_mat,pinch_apply]
    simp [ContactField.probe,ne]
  · change (observed P hq l x).prob 1 ≤ _
    rwa [ContactField.born]

variable {depth : ℝ → ℕ}

theorem eventually_low (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop) (b : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), pop (last P hq (depth t)) (t*b) ≤ 1/2 := by
  have hx : Tendsto (fun t => last P hq (depth t)) (𝓝[≠] 0) (𝓝 (excited q)) :=
    (prepared P hq lt).comp deep
  have t : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t => pop (last P hq (depth t)) (t*b)) (𝓝[≠] 0)
      (𝓝 (excited q)) := by
    simpa [pop] using hx.add (((hx.const_mul 2).const_sub 1).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp (t.mul_const b)).pow 2))
  have small : excited q < 1/2 := (div_lt_iff₀ (by positivity : 0 < 1+q)).mpr (by linarith)
  exact (lim.eventually (Iio_mem_nhds small)).mono fun _ e => le_of_lt e

theorem numerator {x y : ℝ} (h : 0 < x / y) (hy : 0 ≤ y) : 0 < x := by
  by_contra! e
  exact h.not_ge (div_nonpos_of_nonpos_of_nonneg e hy)

theorem separation (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    {k : ℕ} (exactGate : ExactSign hq k) {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let joint := signJoint P hq k (depth t) (t*b)
      let restored := undo (ContactField.unit k Real.pi) joint
      0 < CutStationarity.mutualInfo joint ∧ CutStationarity.mutualInfo restored = 0 ∧
      undo (Response.unitary (t*b)) (margL restored) = classicalState (pair P hq (depth t)) ∧
      ∀ (U : Matrix Qubit Qubit ℂ) (h : Uᴴ * U = 1),
        last P hq (depth t) < (diagDist (unitaryConjDensity h (margL joint))).prob 1 := by
  have pos : 0 < Response.contrast q * b^2 := by
    have small : excited q < 1/2 := (div_lt_iff₀ (by positivity : 0 < 1+q)).mpr (by linarith)
    exact mul_pos (by unfold Response.contrast; linarith) (sq_pos_of_ne_zero hb)
  filter_upwards [eventually_low P hq lt deep b,
    (weak_pop P hq lt deep b).eventually (Ioi_mem_nhds pos),
    (weak_gain P hq lt deep b).eventually
      (Ioi_mem_nhds (mul_pos pos (neg_pos.mpr (Real.log_neg hq lt))))] with t low hp hg
  have e := coherent P hq k (depth t) (t*b)
  refine ⟨?_,e.2,e.1,?_⟩
  · rw [sign_information P hq exactGate,final_eq]
    exact numerator hg (sq_nonneg t)
  · intro U h
    apply lt_of_lt_of_le _ (local_bound P hq exactGate _ _ low h)
    rw [sign_system P hq exactGate,final_eq]
    change _ < (observed P hq (depth t) (t*b)).prob 1
    rw [ContactField.born]
    exact sub_pos.mp (numerator hp (sq_nonneg t))

variable (r : ℕ) (init : Fin 3 → LadderState ℕ) (i : Fin 3)

def reducedProbe (depth : ℝ → ℕ) (j : Fin 3) (t : ℝ) :=
  let B := axes 3 r
  margL (signJoint (init j) ((modes B).valid j).1 (B.extra j+2) (depth t)
    (t * ((modes B).row j ⬝ᵥ basisVec i.succ)))

def Local := {U : Matrix Qubit Qubit ℂ // Uᴴ * U = 1}

def credit (depth : ℝ → ℕ) (t : ℝ) (ops : Fin 3 → Local) :=
  ∑ j, let ρ := reducedProbe r init i depth j t
       let D := modes (axes 3 r)
       D.ħ * D.ω j * ((diagDist ρ).prob 1 -
         (diagDist (unitaryConjDensity (ops j).2 ρ)).prob 1)

theorem no_local_credit (deep : Tendsto depth (𝓝[≠] 0) atTop) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ ops, credit r init i depth t ops ≤ 0 := by
  let B := axes 3 r
  let D := modes B
  have lows : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j,
      pop (last (init j) (D.valid j).1 (depth t)) (t * (D.row j ⬝ᵥ basisVec i.succ)) ≤ 1/2 :=
    eventually_all.mpr fun j => eventually_low (init j) (D.valid j).1 (D.valid j).2 deep _
  filter_upwards [lows] with t low
  intro ops
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos D.hp (D.wp j)).le
  apply sub_nonpos.mpr
  have sign : ExactSign (D.valid j).1 (B.extra j+2) := bank_exact B.hp B.kp B.extra B.row j
  exact local_bound (init j) (D.valid j).1 sign _ _ (low j) (ops j).2

variable {a ε : ℝ}

/-- The ledger can only credit reductions in the energy of the
individual probes. Different slots may choose different local unitaries. -/
def LocalFunding (depth : ℝ → ℕ) (a ε : ℝ) (recover : ℕ → ℝ) (k : ℕ) :=
  ∃ ops : Fin (count 3 a (ticks a k)) → Fin 3 → Local,
    recover k * Reuse.transfer r init i depth a ε k ≤
      ∑ j, credit r init i depth (drive a ε (ticks a k)) (ops j)

theorem unfunded (deep : Tendsto depth (𝓝[≠] 0) atTop) (ha : 0 < a) (hε : 0 < ε)
    (recover : ℕ → ℝ) :
    ∀ᶠ k in atTop, LocalFunding r init i depth a ε recover k → recover k ≤ 0 := by
  have late : Tendsto (ticks a) atTop atTop := (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).atTop_div_const ha
  have low := ((drive_limit ha hε).comp late).eventually (no_local_credit r init i deep)
  filter_upwards [low,(Reuse.transfer_grows r init i deep ha hε).eventually_gt_atTop 0]
    with k h pos
  rintro ⟨ops,bound⟩
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [zero_mul]
  exact bound.trans (Finset.sum_nonpos fun j _ => h (ops j))

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq A] [DecidableEq Y]
  (bath : ThermalBath) (p : ProbDist X) (first : X → A) (later : X → Y) (blank : A)

theorem local_obstruction (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (c : ℝ) (ha : 0 < a) (hε : 0 < ε) (recover : ℕ → ℝ) :
    ∀ᶠ k in atTop, LocalFunding r init i depth a ε recover (k+1) →
      ¬ Reuse.FitsTick r init i bath p first later blank depth c a ε recover k := by
  have late : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  have up := Reuse.transfer_grows r init i deep ha hε
  filter_upwards [late.eventually (unfunded r init i deep ha hε recover),
    late.eventually (up.eventually_gt_atTop (energyFactor 3 r c)),
    late.eventually (up.eventually_gt_atTop 0)] with k h large pos
  intro funded fit
  have paid := (Reuse.tick_iff r init i bath p first later blank depth c ha ε recover k).mp fit
  have loss := mul_nonpos_of_nonpos_of_nonneg (h funded) pos.le
  linarith [Reuse.price_nonneg bath p first later]

/-- If every unit of reversed probe energy can be credited and the
record is independent of the undo operation, only reset remains. -/
theorem full_credit (depth : ℝ → ℕ) (c : ℝ) (ha : 0 < a) (ε : ℝ) (k : ℕ) :
    Reuse.FitsTick r init i bath p first later blank depth c a ε (fun _ => 1) k ↔
      Reuse.price bath p first later ≤ energyFactor 3 r c := by
  rw [Reuse.tick_iff r init i bath p first later blank depth c ha ε]
  simp

/-- Excitation gap times the population decrease under joint uncomputation
and inverse drive. No work reservoir is included in this quantity. -/
def released (depth : ℝ → ℕ) (t : ℝ) :=
  let B := axes 3 r
  let D := modes B
  ∑ j, let x := t * (D.row j ⬝ᵥ basisVec i.succ)
       let ρ := signJoint (init j) (D.valid j).1 (B.extra j+2) (depth t) x
       let σ := undo (ContactField.unit (B.extra j+2) Real.pi) ρ
       let restored := undo (Response.unitary x) (margL σ)
       D.ħ * D.ω j * ((diagDist (margL ρ)).prob 1 - (diagDist restored).prob 1)

theorem released_eq (depth : ℝ → ℕ) {t : ℝ} (ht : 0 < t) :
    released r init i depth t =
      t^2 * arrayFlux (modes (axes 3 r)) init (axes 3 r).extra depth (basisVec i.succ) t := by
  dsimp only [released,arrayFlux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let B := axes 3 r
  let D := modes B
  have e := (coherent (init j) (D.valid j).1 (B.extra j+2)
    (depth t) (t * (D.row j ⬝ᵥ basisVec i.succ))).1
  have p : (diagDist (classicalState (pair (init j) (D.valid j).1 (depth t)))).prob 1 =
      last (init j) (D.valid j).1 (depth t) := by
    simp [diagDist,classicalState,pair]
  rw [e,p]
  field_simp

theorem batch_reversal (depth : ℝ → ℕ) (a : ℝ) (hε : 0 < ε) (k : ℕ) :
    (count 3 a (ticks a k) : ℝ) * released r init i depth (drive a ε (ticks a k)) =
      Reuse.transfer r init i depth a ε k := by
  rw [released_eq r init i depth (show 0 < drive a ε (ticks a k) from
    mul_pos hε (Real.exp_pos _)),Reuse.transfer,batchExchange,mul_assoc]

/-! ### Copying an excitation and keeping the pointer -/

variable {k : ℕ}

def writeBit (ρ : DensityMatrix (Joint k)) :=
  unitaryConjDensity (measurementUnitary_isUnitary (Prod.fst : Joint k → Qubit) 0).2
    (initialJointDensity ρ (0 : Qubit))

theorem eraseBit (ρ : DensityMatrix (Joint k)) :
    undo (measurementUnitary_isUnitary (Prod.fst : Joint k → Qubit) 0).2 (writeBit ρ) =
      initialJointDensity ρ (0 : Qubit) := undo_apply _ _

theorem bit_entry (ρ : DensityMatrix (Joint k)) (u v : Joint k) (b d : Qubit) :
    (writeBit ρ).mat (u,b) (v,d) = if b = u.1 ∧ d = v.1 then ρ.mat u v else 0 :=
  measurementDilation_apply Prod.fst 0 ρ.mat u v b d

theorem pointer_dist (ρ : DensityMatrix (Joint k)) (b : Qubit) :
    (diagDist (margM (writeBit ρ))).prob b = (diagDist (margL ρ)).prob b := by
  change (partialTraceLeft (writeBit ρ).mat b b).re = (partialTraceRight ρ.mat b b).re
  rw [partialTraceLeft_apply,partialTraceRight_apply,Fintype.sum_prod_type]
  simp [bit_entry,Finset.sum_ite_irrel]

theorem cut (ρ : DensityMatrix (Joint k)) :
    margL (writeBit ρ) = pinchDensity Prod.fst ρ :=
  DensityMatrix.ext (partialTraceRight_measurementDilation Prod.fst 0 ρ.mat)

/-- The pointer remains outside the inverse operation. -/
theorem inverse_cut (ρ : DensityMatrix (Joint k)) :
    undo (ContactField.unit k Real.pi)
      (margL (writeBit (unitaryConjDensity (ContactField.unit k Real.pi) ρ))) =
      pinchDensity Prod.fst ρ := by
  have commute : pinchDensity Prod.fst (unitaryConjDensity (ContactField.unit k Real.pi) ρ) =
      unitaryConjDensity (ContactField.unit k Real.pi) (pinchDensity Prod.fst ρ) := by
    apply DensityMatrix.ext
    ext u v
    change pinch Prod.fst (unitaryConj (gate k Real.pi) ρ.mat) u v =
      unitaryConj (gate k Real.pi) (pinch Prod.fst ρ.mat) u v
    rw [pinch_apply,ContactField.entry,ContactField.entry,pinch_apply]
    split <;> simp
  rw [cut,commute,undo_apply]

theorem kept_probe (k l : ℕ) (x : ℝ) :
    margL (undo (ContactField.unit k Real.pi)
      (margL (writeBit (signJoint P hq k l x)))) = finalState P hq l x := by
  rw [signJoint,inverse_cut,final_eq,QuantumHistory.state_succ]
  let R := unitaryConjDensity (Response.unitary x) (classicalState (pair P hq l))
  let M := classicalState (reservoir hq k)
  apply DensityMatrix.ext
  change partialTraceRight (pinch Prod.fst (R.mat ⊗ₖ M.mat)) = pinch id R.mat
  ext i j
  rw [partialTraceRight_apply,pinch_apply]
  by_cases e : i = j
  · subst j
    simp only [pinch_apply,ite_true,Matrix.kroneckerMap_apply,← Finset.mul_sum]
    change R.mat i i * M.mat.trace = _
    rw [M.trace_eq_one,mul_one]
  · simp [pinch_apply,e]

theorem kept_obstruction (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    {k : ℕ} (exactGate : ExactSign hq k) {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let written := writeBit (signJoint P hq k (depth t) (t*b))
      let probeState := margL (undo (ContactField.unit k Real.pi) (margL written))
      (diagDist (margM written)).prob 1 = pop (last P hq (depth t)) (t*b) ∧
      ∀ (U : Matrix Qubit Qubit ℂ) (h : Uᴴ * U = 1),
        last P hq (depth t) < (diagDist (unitaryConjDensity h probeState)).prob 1 := by
  filter_upwards [separation P hq lt deep exactGate hb] with t e
  constructor
  · rw [pointer_dist,sign_system P hq exactGate,final_eq]
    exact ContactField.born _ _ _ _
  · rw [kept_probe,← sign_system P hq exactGate]
    exact e.2.2.2

/-- Reversible feedback on the probe controlled by the pointer. -/
def feedback (k : ℕ) : Equiv.Perm (Joint k × Qubit) where
  toFun p := ((Equiv.swap 0 p.2 p.1.1,p.1.2),p.2)
  invFun p := ((Equiv.swap 0 p.2 p.1.1,p.1.2),p.2)
  left_inv p := by simp
  right_inv p := by simp

def move (ρ : DensityMatrix (Joint k × Qubit)) : DensityMatrix (Joint k × Qubit) where
  mat := ρ.mat.submatrix (feedback k) (feedback k)
  posSemidef := ρ.posSemidef.submatrix _
  trace_eq_one := by
    change (∑ p, ρ.mat (feedback k p) (feedback k p)) = 1
    rw [Equiv.sum_comp (feedback k) (fun u => ρ.mat u u)]
    exact ρ.trace_eq_one

theorem move_twice (ρ : DensityMatrix (Joint k × Qubit)) : move (move ρ) = ρ := by
  apply DensityMatrix.ext
  ext i j
  simp [move,feedback]

theorem moved_entry (ρ : DensityMatrix (Joint k)) (u v : Joint k) (b d : Qubit) :
    (move (writeBit ρ)).mat (u,b) (v,d) =
      if u.1 = 0 ∧ v.1 = 0 then ρ.mat (b,u.2) (d,v.2) else 0 := by
  change (writeBit ρ).mat ((Equiv.swap 0 b u.1,u.2),b) ((Equiv.swap 0 d v.1,v.2),d) = _
  rw [bit_entry]
  have e (i j : Qubit) : i = Equiv.swap 0 i j ↔ j = 0 := by
    rw [← (Equiv.swap 0 i).injective.eq_iff,Equiv.swap_apply_right,Equiv.swap_apply_self,eq_comm]
  simp only [e]
  split
  · rename_i h
    simp [h.1,h.2]
  · rfl

theorem moved_state (ρ : DensityMatrix (Joint k)) :
    (diagDist (margL (margL (move (writeBit ρ))))).prob 1 = 0 ∧
    margM (move (writeBit ρ)) = margL ρ := by
  constructor
  · change (partialTraceRight (partialTraceRight (move (writeBit ρ)).mat) 1 1).re = 0
    simp [partialTraceRight_apply,moved_entry]
  · apply DensityMatrix.ext
    ext b d
    change partialTraceLeft (move (writeBit ρ)).mat b d = partialTraceRight ρ.mat b d
    rw [partialTraceLeft_apply,partialTraceRight_apply,Fintype.sum_prod_type]
    simp [moved_entry]

theorem moved_sign {k : ℕ} (exactGate : ExactSign hq k) (l : ℕ) (x : ℝ) :
    let out := move (writeBit (signJoint P hq k l x))
    (diagDist (margL (margL out))).prob 1 = 0 ∧ margM out = finalState P hq l x := by
  exact ⟨(moved_state _).1,(moved_state _).2.trans (sign_system P hq exactGate l x)⟩

def label (k l : ℕ) (x : ℝ) := diagDist (margM (move (writeBit (signJoint P hq k l x))))

theorem recorded_gain {k : ℕ} (exactGate : ExactSign hq k) (l : ℕ) (x : ℝ) :
    shannonEntropy (label P hq k l x) =
      shannonEntropy (pair P hq l) + CutStationarity.mutualInfo (signJoint P hq k l x) := by
  rw [label,(moved_sign P hq exactGate l x).2,final_eq]
  have e : CutStationarity.mutualInfo (signJoint P hq k l x) = ContactField.gain P hq l x := by
    rw [sign_information P hq exactGate,final_eq]
    rfl
  rw [e,ContactField.gain_eq,Response.binary,Response.binary]
  change Real.binEntropy ((observed P hq l x).prob 1) = _
  rw [ContactField.born]
  simp [pair]

theorem reset_budget (bath : ThermalBath) (Q : ℝ) (exactGate : ExactSign hq k)
    (l : ℕ) (x : ℝ) :
    RecordRecovery.ClearGiven bath (label P hq k l x) id (fun _ => ()) 0 Q ↔
      bath.kT * (shannonEntropy (pair P hq l) +
        CutStationarity.mutualInfo (signJoint P hq k l x)) ≤ Q := by
  have inj : Function.Injective (fun y : Qubit => (id y,())) := fun _ _ e => congrArg Prod.fst e
  rw [RecordRecovery.clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
    pushDist_const,shannonEntropy_pointMass,sub_zero,recorded_gain P hq exactGate]

theorem reset_with_copy (bath : ThermalBath) (k l : ℕ) (x : ℝ) :
    RecordRecovery.ClearGiven bath (label P hq k l x) id id 0 0 := by
  rw [RecordRecovery.predict_iff]
  exact fun _ _ _ _ e => e

/-- Charge one separately cleared pointer per array, without side information. -/
theorem reuse_overrun (lt : q < 1) (deep : Tendsto depth (𝓝[≠] 0) atTop)
    (exactGate : ExactSign hq k) (ha : 0 < a) (hε : 0 < ε)
    (bath : ThermalBath) (b c : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ t in atTop, ∀ Q : ℝ,
      RecordRecovery.ClearGiven bath
        (label P hq k (depth (drive a ε t)) (drive a ε t*b)) id (fun _ => ()) 0 Q →
      cellEnergy m r c a t < (count m a t : ℝ) * Q := by
  have hx := (prepared P hq lt).comp (deep.comp (drive_limit ha hε))
  have ht := (drive_limit ha hε).mono_right nhdsWithin_le_nhds
  have lim : Tendsto (fun t => pop (last P hq (depth (drive a ε t))) (drive a ε t*b))
      atTop (𝓝 (excited q)) := by
    simpa [pop,Function.comp_def] using hx.add (((hx.const_mul 2).const_sub 1).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp (ht.mul_const b)).pow 2))
  have pos : 0 < bath.kT * Real.binEntropy (excited q) :=
    mul_pos bath.kT_pos (Real.binEntropy_pos (by unfold excited; positivity)
      ((div_lt_iff₀ (by positivity : 0 < 1+q)).mpr (by linarith)))
  have lim' := (Real.binEntropy_continuous.continuousAt.tendsto.comp lim).const_mul bath.kT
  filter_upwards [fixed_cost r hm c ha (half_pos pos),
    lim'.eventually (Ioi_mem_nhds (half_lt_self pos))] with t small large
  intro Q paid
  apply small.trans_le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [reset_budget P hq bath Q exactGate,← recorded_gain P hq exactGate,label,
    (moved_sign P hq exactGate _ _).2,final_eq,Response.binary] at paid
  apply le_trans _ paid
  change _ ≤ bath.kT * Real.binEntropy ((observed P hq _ _).prob 1)
  rw [ContactField.born]
  exact le_of_lt large

#print axioms undo_apply
#print axioms coherent
#print axioms passive
#print axioms local_bound
#print axioms eventually_low
#print axioms numerator
#print axioms separation
#print axioms no_local_credit
#print axioms unfunded
#print axioms local_obstruction
#print axioms full_credit
#print axioms released_eq
#print axioms batch_reversal
#print axioms eraseBit
#print axioms bit_entry
#print axioms pointer_dist
#print axioms cut
#print axioms inverse_cut
#print axioms kept_probe
#print axioms kept_obstruction
#print axioms move_twice
#print axioms moved_entry
#print axioms moved_state
#print axioms moved_sign
#print axioms recorded_gain
#print axioms reset_budget
#print axioms reset_with_copy
#print axioms reuse_overrun
end
end Unification.RegistrationCore.ThermalDigits.ContactRecovery
