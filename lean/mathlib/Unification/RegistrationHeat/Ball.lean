import Unification.RegistrationHeat.CutStationarity
import Unification.RegistrationHeat.HorizonForced

/-!
# One ball and its books

**Given.** A ball holds the inside ends of entangled links (`A`, in a state `ρL`) and matter (`M`, in a state `ρ`). Both
states are faithful, and links and matter start uncorrelated. For each rest frame `u` one reversible exchange `U u` acts
on both. Every space here is finite.

**Proved, with nothing further assumed.**
* `Ball.books`: the entanglement the links lose is the heat the matter takes less the waste. The waste is how far the
  matter ends from `ρ` plus the correlation left between matter and links. It is never negative, and it is positive as
  soon as any heat moves. This is Landauer's floor with both of its loss terms written out.
* `Ball.gained_eq`: the entropy the matter gains is what the links lose plus that correlation. It is never more than the
  heat.
* `Ball.unbalanced_eq`: the heats of matter and links, each over its own temperature, add up to the waste plus how far the
  links end from their start. So if the two heats balance, nothing is wasted.
* `Ball.waste_le`: if the links give `r` times the heat that the matter takes (`Ball.Conserves r`), at most the share `1 - r`
  of the heat is wasted. When energy is conserved `r` is the matter's temperature over the links', and this is Carnot's
  bound. At `r = 1` no heat moves.
* `Ball.blind_reading`: a reading of the matter that is additive, cannot tell where along the matter's own flow it is
  taken, and leaves alone what that flow leaves alone, is unique. It does not change the heat, and the entropy it
  creates is at most the waste.

**Not shown.** That links and matter are at one temperature. `RindlerModes` and `BallModular` prove one temperature, the
`2π` of one full turn, for the patterns of one whole that continue across a horizon or a small ball. That the links are
such patterns is a reading. The matter's own flow is `X ↦ ρ^{-it} X ρ^{it}`; nothing here says it is a motion in space.
-/

namespace Unification.RegistrationCore

open Matrix MeasurementAsErasure Landauer ModularFlow EntropyFirstLaw
open CutStationarity (margL margM kronDensity entropy_kron)
open scoped Kronecker ComplexOrder

noncomputable section

/-- One ball: link ends held inside it (`A`, in the state `ρL`), its matter (`M`, in the state `ρ`), and one reversible
exchange for each rest frame. -/
structure Ball (d : ℕ) (A M : Type*) [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] where
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  ρL : DensityMatrix A
  ρL_faithful : Faithful ρL
  ρ : DensityMatrix M
  faithful : Faithful ρ
  U : (Fin d → ℝ) → Matrix (A × M) (A × M) ℂ
  U_unitary : ∀ u, (U u)ᴴ * U u = 1

namespace Ball

/-! ## Two parts never hold more entropy together than apart -/

section States

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem trace_conj_mul {ι : Type*} [Fintype ι] (U X Y : Matrix ι ι ℂ) :
    (Uᴴ * X * U * Y).trace = (X * (U * Y * Uᴴ)).trace := by
  rw [show Uᴴ * X * U * Y = Uᴴ * (X * U * Y) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Turning each part in its own basis turns each part's own state. -/
theorem partialTrace_conj (X : Matrix (A × B) (A × B) ℂ) {V : Matrix A A ℂ} {W : Matrix B B ℂ}
    (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) :
    partialTraceRight ((V ⊗ₖ W)ᴴ * X * (V ⊗ₖ W)) = Vᴴ * partialTraceRight X * V ∧
      partialTraceLeft ((V ⊗ₖ W)ᴴ * X * (V ⊗ₖ W)) = Wᴴ * partialTraceLeft X * W := by
  constructor <;> refine Matrix.ext_iff_trace_mul_right.mpr fun Y => ?_
  · refine (PageCurve.partialTraceRight_mul_trace _ Y).trans ?_
    rw [trace_conj_mul, trace_conj_mul, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, hW]
    exact (PageCurve.partialTraceRight_mul_trace X _).symm
  · refine (PageCurve.partialTraceLeft_mul_trace _ Y).trans ?_
    rw [trace_conj_mul, trace_conj_mul, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, hV]
    exact (PageCurve.partialTraceLeft_mul_trace X _).symm

theorem diag_own_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) (i : ι) :
    (((eb ρ)ᴴ * ρ.mat * eb ρ) i i).re = ew ρ i := by
  have h := ρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact (congrArg Complex.re (congrFun (congrFun h i) i)).trans (by simp)

/-- **Two parts never hold more entropy together than apart.** Read the pair in the two parts' own bases; there the
claim is Shannon's, and such a reading only raises the pair's entropy. -/
theorem mutualInfo_nonneg (σ : DensityMatrix (A × B)) : 0 ≤ CutStationarity.mutualInfo σ := by
  have hV : eb (margL σ) * (eb (margL σ))ᴴ = 1 := eb_mul_star _
  have hW : eb (margM σ) * (eb (margM σ))ᴴ = 1 := eb_mul_star _
  set U := eb (margL σ) ⊗ₖ eb (margM σ)
  have hU : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, hV, hW, one_kronecker_one]
  set τ := unitaryConjDensity hU σ
  have hτ : τ.mat = Uᴴ * σ.mat * U := by
    show _ * _ * _ᴴ = _; rw [conjTranspose_conjTranspose]
  obtain ⟨h1, h2⟩ := partialTrace_conj σ.mat hV hW
  rw [← hτ] at h1 h2
  have e1 : (fstDist (diagDist τ)).prob = ew (margL σ) := funext fun a => by
    rw [fstDist, pushDist_fst_prob, ← diag_own_basis]
    exact (Complex.re_sum _ _).symm.trans (congrArg Complex.re (congrFun (congrFun h1 a) a))
  have e2 : (sndDist (diagDist τ)).prob = ew (margM σ) := funext fun b => by
    rw [sndDist, pushDist_snd_prob, ← diag_own_basis]
    exact (Complex.re_sum _ _).symm.trans (congrArg Complex.re (congrFun (congrFun h2 b) b))
  have h0 := vonNeumann_pinch_ge (fun i => i) τ
  rw [vonNeumann_pinch_id, vonNeumann_unitaryConj] at h0
  refine sub_nonneg.mpr (h0.trans ((shannonEntropy_le_add_marginals (diagDist τ)).trans_eq ?_))
  simp only [shannonEntropy, e1, e2, vonNeumannEntropy]

end States

/-! ## The books -/

section Books

variable {d : ℕ} {A M : Type*} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] (B : Ball d A M)
  (u : Fin d → ℝ)

/-- Links and matter after the exchange of frame `u`. -/
def after : DensityMatrix (A × M) := unitaryConjDensity (B.U_unitary u) (kronDensity B.ρL B.ρ)

/-- The links after the exchange. -/
def links : DensityMatrix A := margL (B.after u)

/-- The matter after the exchange. -/
def matter : DensityMatrix M := margM (B.after u)

/-- The entanglement the links lose. -/
def linksLost : ℝ := vonNeumannEntropy B.ρL - vonNeumannEntropy (B.links u)

/-- The heat the matter takes, over its temperature: the change of the mean of `-log ρ`. -/
def heat : ℝ := modEnergy B.ρ (B.matter u) - modEnergy B.ρ B.ρ

/-- The heat the links take, over their temperature: the change of the mean of `-log ρL`. -/
def linkHeat : ℝ := modEnergy B.ρL (B.links u) - modEnergy B.ρL B.ρL

/-- What is wasted: how far the matter ends from `ρ`, plus the correlation left between matter and links. -/
def waste : ℝ := quantumRelEnt (B.matter u) B.ρ + CutStationarity.mutualInfo (B.after u)

/-- What the exchange leaves unbalanced: the heat of the matter and the heat of the links, each over its own
temperature. -/
def unbalanced : ℝ := B.heat u + B.linkHeat u

/-- The entropy the matter gains. -/
def gained : ℝ := vonNeumannEntropy (B.matter u) - vonNeumannEntropy B.ρ

/-- The whole ball holds as much entropy after the exchange as before. -/
theorem entropy_after : vonNeumannEntropy (B.after u) = vonNeumannEntropy (kronDensity B.ρL B.ρ) :=
  vonNeumann_unitaryConj _ _

/-- **The books of one ball.** The exchange is reversible, and that alone gives them. -/
theorem books : B.linksLost u = B.heat u - B.waste u := by
  have h1 := first_law B.ρ (B.matter u)
  have h2 := B.entropy_after u
  rw [entropy_kron] at h2
  unfold linksLost heat waste CutStationarity.mutualInfo
  unfold matter links at *
  linarith

theorem waste_nonneg : 0 ≤ B.waste u := add_nonneg (relEnt_nonneg B.faithful _) (mutualInfo_nonneg _)

/-- **What the matter gains is what the links lose and what the two share afterwards**, because the exchange is
reversible. -/
theorem gained_eq : B.gained u = B.linksLost u + CutStationarity.mutualInfo (B.after u) := by
  have h : B.gained u = B.heat u - quantumRelEnt (B.matter u) B.ρ := first_law B.ρ (B.matter u)
  rw [h, B.books u, waste]; ring

/-- The matter gains at least what the links lose and at most the heat. -/
theorem gained_bounds : B.linksLost u ≤ B.gained u ∧ B.gained u ≤ B.heat u := by
  have h : B.gained u = B.heat u - quantumRelEnt (B.matter u) B.ρ := first_law B.ρ (B.matter u)
  exact ⟨by linarith [B.gained_eq u, mutualInfo_nonneg (B.after u)], by linarith [relEnt_nonneg B.faithful (B.matter u)]⟩

/-- **What is left unbalanced** is the waste and how far the links end from their start. That second part is not wasted: the
links could still give it back as work. -/
theorem unbalanced_eq : B.unbalanced u = B.waste u + quantumRelEnt (B.links u) B.ρL := by
  have h1 := first_law B.ρL (B.links u)
  have h2 := B.books u
  unfold linksLost at h2
  unfold unbalanced linkHeat
  linarith

theorem waste_le_unbalanced : B.waste u ≤ B.unbalanced u := by
  linarith [B.unbalanced_eq u, relEnt_nonneg B.ρL_faithful (B.links u)]

/-- Something is wasted as soon as any heat moves. -/
theorem waste_pos (h : B.heat u ≠ 0) : 0 < B.waste u := by
  have hI := mutualInfo_nonneg (B.after u)
  rcases (relEnt_nonneg B.faithful (B.matter u)).lt_or_eq with hD | hD
  · exact add_pos_of_pos_of_nonneg hD hI
  · refine absurd ?_ h
    rw [heat, ((quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful B.faithful _)).2).1 hD.symm, sub_self]

/-- The links have only so much room. -/
theorem abs_linksLost_le : |B.linksLost u| ≤ Real.log (Fintype.card A) := by
  have : Nonempty A := by
    by_contra h
    have := not_nonempty_iff.mp h
    simpa [Matrix.trace] using B.ρL.trace_eq_one
  have h0 := EntanglementSharedStructure.vonNeumannEntropy_nonneg (ι := A)
  have h1 := HorizonForced.entropy_le_forced (S := A)
  rw [linksLost, abs_le]
  constructor <;> linarith [h0 B.ρL, h1 B.ρL, h0 (B.links u), h1 (B.links u)]

/-- One ball takes only so much heat, whatever the frame. -/
theorem heat_bounded : ∃ K, ∀ u, |B.heat u| ≤ K :=
  ⟨_, fun u => (abs_sub _ _).trans (add_le_add (CutStationarity.charge_bound (B.matter u) (modHam B.ρ))
    (CutStationarity.charge_bound B.ρ (modHam B.ρ)))⟩

/-! ### Carnot's bound -/

/-- The links give `r` times what the matter takes, each heat over its own temperature. If the exchange conserves energy in
the mean, `r` is the matter's temperature over the links'. The condition alone does not say which it is: a difference of
temperature and energy that comes from elsewhere look the same here. Links that start fully mixed have `r = 0`, and then the
bound below says nothing. -/
def Conserves (r : ℝ) : Prop := ∀ u, B.linkHeat u + r * B.heat u = 0

variable {B} {r : ℝ}

theorem unbalanced_of_conserves (h : B.Conserves r) : B.unbalanced u = (1 - r) * B.heat u := by
  unfold unbalanced; linarith [h u]

/-- **Carnot's bound.** At most the share `1 - r` of the heat is wasted. -/
theorem waste_le (h : B.Conserves r) : B.waste u ≤ (1 - r) * B.heat u :=
  (B.waste_le_unbalanced u).trans_eq (unbalanced_of_conserves u h)

/-- Heat goes from the hotter links to the matter. -/
theorem heat_nonneg (h : B.Conserves r) (hr : r < 1) : 0 ≤ B.heat u :=
  nonneg_of_mul_nonneg_right ((B.waste_nonneg u).trans (waste_le u h)) (sub_pos.mpr hr)

/-- At one temperature no heat moves. -/
theorem heat_eq_zero (h : B.Conserves 1) : B.heat u = 0 := by
  by_contra h0; linarith [B.waste_pos u h0, waste_le u h]

/-- An exchange that commutes with the sum of the two energies conserves energy. -/
theorem conserves_of_commute (h : ∀ u, Commute (B.U u)
    (modHam B.ρL ⊗ₖ (1 : Matrix M M ℂ) + (r : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ modHam B.ρ))) : B.Conserves r := fun u => by
  set H := modHam B.ρL ⊗ₖ (1 : Matrix M M ℂ) + (r : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ modHam B.ρ)
  have key : ∀ σ : DensityMatrix (A × M),
      ((σ.mat * H).trace).re = modEnergy B.ρL (margL σ) + r * modEnergy B.ρ (margM σ) := fun σ => by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    exact congrArg₂ (fun x y => x.re + r * y.re) (PageCurve.partialTraceRight_mul_trace σ.mat _).symm
      (PageCurve.partialTraceLeft_mul_trace σ.mat _).symm
  have e : ((B.after u).mat * H).trace = ((kronDensity B.ρL B.ρ).mat * H).trace := by
    show (B.U u * (kronDensity B.ρL B.ρ).mat * (B.U u)ᴴ * H).trace = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← (h u).eq,
      ← Matrix.mul_assoc (B.U u)ᴴ, B.U_unitary, Matrix.one_mul]
  have hL : margL (kronDensity B.ρL B.ρ) = B.ρL := DensityMatrix.ext (by
    show partialTraceRight (_ ⊗ₖ _) = _
    rw [CutStationarity.partialTraceRight_kron, B.ρ.trace_eq_one, one_smul])
  have hM : margM (kronDensity B.ρL B.ρ) = B.ρ := DensityMatrix.ext (by
    show partialTraceLeft (_ ⊗ₖ _) = _
    rw [CutStationarity.partialTraceLeft_kron, B.ρL.trace_eq_one, one_smul])
  have := (key (B.after u)).symm.trans ((congrArg Complex.re e).trans (key _))
  rw [hL, hM] at this
  unfold linkHeat heat links matter
  linarith

end Books

/-! ## The blind reading -/

section Blind

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : DensityMatrix ι}

/-- A reading that cannot tell where along the flow of `ρ` it is taken, and leaves alone what that flow leaves
alone. -/
def Blind (ρ : DensityMatrix ι) (read : Matrix ι ι ℂ →+ Matrix ι ι ℂ) : Prop :=
  (∀ (t : ℝ) X, read (recordFlow ρ t X) = read X) ∧ ∀ X, (∀ t : ℝ, recordFlow ρ t X = X) → read X = X

/-- From the basis of `ρ` to the given one. -/
abbrev turn (ρ : DensityMatrix ι) :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) ρ.isHermitian.eigenvectorUnitary

/-- How far the flow of `ρ` turns the entry between two of its modes by `t`. -/
def phase (ρ : DensityMatrix ι) (t : ℝ) (i j : ι) : ℂ :=
  Complex.exp ((t * (Real.log (ew ρ j) - Real.log (ew ρ i)) : ℝ) * Complex.I)

theorem flow_turn (t : ℝ) (X : Matrix ι ι ℂ) :
    recordFlow ρ t (turn ρ X) = turn ρ (Matrix.of fun i j => phase ρ t i j * X i j) := by
  show modPow ρ _ * (eb ρ * _ * star (eb ρ)) * modPow ρ _ = eb ρ * _ * star (eb ρ)
  unfold modPow spec
  rw [conj_mul_conj, conj_mul_conj]
  congr 2
  ext i j
  rw [mul_diagonal, diagonal_mul, of_apply, phase, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Modes of one weight turn together. -/
theorem phase_same (t : ℝ) {i j : ι} (h : ew ρ i = ew ρ j) : phase ρ t i j = 1 := by simp [phase, h]

/-- Half a turn changes the sign of any other entry. -/
theorem phase_half (hf : Faithful ρ) {i j : ι} (h : ew ρ i ≠ ew ρ j) : ∃ t, phase ρ t i j = -1 := by
  have hne : Real.log (ew ρ j) - Real.log (ew ρ i) ≠ 0 := sub_ne_zero.mpr fun e =>
    h (Real.log_injOn_pos (hf.ew_pos j) (hf.ew_pos i) e).symm
  exact ⟨Real.pi / _, by rw [phase, div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I]⟩

/-- The weight of a mode, as a label. -/
def weight (ρ : DensityMatrix ι) (i : ι) : Finset.univ.image (ew ρ) :=
  ⟨ew ρ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

theorem pinch_weight (X : Matrix ι ι ℂ) (i j : ι) :
    pinch (weight ρ) X i j = if ew ρ i = ew ρ j then X i j else 0 := by
  rw [pinch_apply]; simp only [weight, Subtype.mk.injEq]

/-- What is left of `X` when only the entries between modes of one weight are kept. -/
def steady (ρ : DensityMatrix ι) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  turn ρ (pinch (weight ρ) ((turn ρ).symm X))

/-- **There is exactly one blind reading.** -/
theorem blind_iff (hf : Faithful ρ) (read : Matrix ι ι ℂ →+ Matrix ι ι ℂ) :
    Blind ρ read ↔ ∀ X, read X = steady ρ X := by
  constructor
  · rintro ⟨blind, fixed⟩ X
    let P : Matrix ι ι ℂ →+ Matrix ι ι ℂ := ⟨⟨pinch (weight ρ), by ext; simp [pinch_weight]⟩, pinch_add _⟩
    suffices h : read.comp (turn ρ : _ →+ _) = (turn ρ : _ →+ _).comp P by
      rw [← (turn ρ).apply_symm_apply X, steady, StarAlgEquiv.symm_apply_apply]
      exact DFunLike.congr_fun h _
    refine Matrix.ext_addMonoidHom fun i j => AddMonoidHom.ext fun c => ?_
    show read (turn ρ (single i j c)) = turn ρ (pinch (weight ρ) (single i j c))
    have e : ∀ t : ℝ, recordFlow ρ t (turn ρ (single i j c)) = turn ρ (single i j (phase ρ t i j * c)) := fun t => by
      refine (flow_turn t _).trans (congrArg (turn ρ) ?_); ext a b
      by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp [h]
    have e' : pinch (weight ρ) (single i j c) = if ew ρ i = ew ρ j then single i j c else 0 := by
      ext a b; rw [pinch_weight]
      by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h; split <;> simp
      · split <;> split <;> simp [h]
    rw [e']
    split
    · next h => exact fixed _ fun t => by rw [e, phase_same t h, one_mul]
    · next h =>
      obtain ⟨t, ht⟩ := phase_half hf h
      have := blind t (turn ρ (single i j c))
      rw [e, ht, neg_one_mul, ← single_neg, map_neg, map_neg] at this
      rw [map_zero]
      ext a b
      exact self_eq_neg.mp (congrFun (congrFun this.symm a) b)
  · intro h
    refine ⟨fun t X => ?_, fun X hX => ?_⟩ <;>
      obtain ⟨X, rfl⟩ : ∃ Y, turn ρ Y = X := ⟨_, (turn ρ).apply_symm_apply X⟩
    · rw [h, h, flow_turn, steady, steady]
      simp only [StarAlgEquiv.symm_apply_apply]
      refine congrArg (turn ρ) ?_; ext i j
      rw [pinch_weight, pinch_weight]; split
      · next e => rw [of_apply, phase_same t e, one_mul]
      · rfl
    · rw [h, steady, StarAlgEquiv.symm_apply_apply]
      refine congrArg (turn ρ) ?_; ext i j
      rw [pinch_weight]; split
      · rfl
      · next e =>
        obtain ⟨t, ht⟩ := phase_half hf e
        have := congrFun (congrFun ((turn ρ).injective ((flow_turn t X).symm.trans (hX t))) i) j
        rw [of_apply, ht, neg_one_mul] at this
        exact (self_eq_neg.mp this.symm).symm

/-- `σ` as the blind reading returns it. -/
def steadyState (ρ σ : DensityMatrix ι) : DensityMatrix ι :=
  unitaryConjDensity (eb_star_mul ρ) (pinchDensity (weight ρ)
    (unitaryConjDensity (U := star (eb ρ)) (by
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose]; exact eb_mul_star ρ) σ))

theorem steadyState_mat (σ : DensityMatrix ι) : (steadyState ρ σ).mat = steady ρ σ.mat := by
  show eb ρ * pinch _ (star (eb ρ) * _ * (star (eb ρ))ᴴ) * star (eb ρ) = _
  rw [star_eq_conjTranspose, conjTranspose_conjTranspose, steady, Unitary.conjStarAlgAut_symm_apply]
  rfl

/-- The reading does not change the mean of `-log ρ`. -/
theorem modEnergy_steadyState (σ : DensityMatrix ι) : modEnergy ρ (steadyState ρ σ) = modEnergy ρ σ := by
  have key : ∀ X, (turn ρ X * modHam ρ).trace = ∑ i, X i i * -((Real.log (ew ρ i) : ℝ) : ℂ) := fun X => by
    rw [modHam_eq_spec]
    show (eb ρ * X * star (eb ρ) * (eb ρ * _ * star (eb ρ))).trace = _
    rw [conj_mul_conj, ModularFlow.trace_conj]
    simp [Matrix.trace, mul_diagonal]
  obtain ⟨Y, hY⟩ : ∃ Y, turn ρ Y = σ.mat := ⟨_, (turn ρ).apply_symm_apply _⟩
  rw [modEnergy, modEnergy, steadyState_mat, steady, ← hY, StarAlgEquiv.symm_apply_apply, key, key]
  simp only [pinch_weight, ite_true]

end Blind

section BlindBall

variable {d : ℕ} {A M : Type*} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] (B : Ball d A M)
  (u : Fin d → ℝ)

/-- The matter's end state as the blind reading returns it. -/
def seen : DensityMatrix M := steadyState B.ρ (B.matter u)

/-- The entropy the blind reading creates. -/
def readCost : ℝ := vonNeumannEntropy (B.seen u) - vonNeumannEntropy (B.matter u)

/-- **The blind reading of the matter** is unique, does not change the heat, and creates entropy, at most the
waste. -/
theorem blind_reading :
    (∀ read, Blind B.ρ read → read (B.matter u).mat = (B.seen u).mat) ∧
      modEnergy B.ρ (B.seen u) - modEnergy B.ρ B.ρ = B.heat u ∧ 0 ≤ B.readCost u ∧ B.readCost u ≤ B.waste u := by
  have hheat : modEnergy B.ρ (B.seen u) - modEnergy B.ρ B.ρ = B.heat u := by
    rw [seen, modEnergy_steadyState]; rfl
  refine ⟨fun read h => by rw [(blind_iff B.faithful read).mp h, seen, steadyState_mat], hheat, ?_, ?_⟩
  · refine sub_nonneg.mpr ?_
    rw [seen, steadyState, vonNeumann_unitaryConj]
    exact (vonNeumann_unitaryConj _ _).ge.trans (vonNeumann_pinch_ge _ _)
  · have h1 := entropy_gain_le B.faithful (B.seen u)
    have h2 := first_law B.ρ (B.matter u)
    have h3 := mutualInfo_nonneg (B.after u)
    unfold readCost waste
    unfold heat at hheat
    linarith

end BlindBall

end Ball

end

end Unification.RegistrationCore
