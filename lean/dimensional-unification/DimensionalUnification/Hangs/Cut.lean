import DimensionalUnification.Hangs.FirstLaw

/-!
# A horizon is a cut of a wave, not a record

Spacetime is not made of registrations. Here the whole is one wave, and nothing in it is registered. A horizon is where a view of
the wave is cut: one side is seen and the other is not. Heat and entropy belong to what is seen, and the whole has neither.
The unseen side has infinitely many dimensions. Only the view is finite.

* `cut_blind`: whatever is done reversibly to the unseen side, what is seen does not change.
* `thermalWave_still`: the wave of a vacuum does not change under the boost, which runs one way on one side and the other way on the
  other. Only a view of one side has a clock.
* `gibbs_of_thermal`: if the correlations that are seen are thermal (the KMS condition), what is seen is in its thermal state. So
  that is not a separate input, and no record has to stand there.
* `Change.first_law`: when the wave changes, the entropy of what is seen changes by its energy over the temperature, to first order.
  This is for von Neumann's entropy, so for waves whose parts interfere.

**Area is a cap, not a tally.** Let the area of a horizon limit the entropy that a view cut there can have. The room left is the cap
less the entropy. It need not be zero.
* `balance_of_least_room`: suppose that a small change of the wave, in either direction, never leaves less room than the vacuum does.
  Then the energy is **exactly** the temperature times the change of the cap, to first order. A least value has no slope.
* `le_of_least_room_ahead`: suppose it for changes in one direction only. Then the energy is at most that, and no more follows.
* `exists_unreached`, `holds_iff`: the cap is never reached, and says as much as an equation.

`Spacetime.einstein_iff_cut`: at every horizon let the vacuum leave the least room under the cap `η × area`, against the wave that
brings the energy that crosses. That is possible at all of them **exactly when** Einstein's equation holds.

**What this does and does not remove.** The equality between entropy and area is no longer assumed, and nothing is registered. What
stands in its place is that the vacuum leaves the least room. This is Jacobson's maximal vacuum entanglement (2015), put for a
cap, and here it is an assumption. So the input is weaker in form and as strong in effect (`holds_iff`). The view here has finitely
many levels, which a field's does not, though the whole has infinitely many dimensions. The
proofs do not use how many there are. `WholeCut` takes the wave from the prime modes. The change of the wave is one that brings the given energy, and it is not computed from the field.
-/

namespace DimensionalUnification.Cut

open Matrix Finset Filter Topology
open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3
open scoped ComplexOrder

noncomputable section

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype B] [DecidableEq B]

/-! ## The whole and the view -/

/-- What is seen of a wave. `ψ i` is the state of the unseen side that goes with reading `i`, and it lives in a space `H` of any
dimension. Two readings interfere as far as their unseen partners overlap. -/
def seen (ψ : B → H) : Matrix B B ℂ := (gram ℂ ψ)ᵀ

omit [Fintype B] [DecidableEq B] in
theorem seen_apply (ψ : B → H) (i j : B) : seen ψ i j = inner ℂ (ψ j) (ψ i) := rfl

omit [Fintype B] [DecidableEq B] in
theorem seen_posSemidef (ψ : B → H) : (seen ψ).PosSemidef := (posSemidef_gram ℂ ψ).transpose

omit [Fintype B] [DecidableEq B] in
/-- **What is done to the unseen side is not seen.** -/
theorem cut_blind (ψ : B → H) (V : H →ₗᵢ[ℂ] H) : seen (fun i => V (ψ i)) = seen ψ := by
  ext i j
  rw [seen_apply, seen_apply, V.inner_map_map]

/-- The entropy of what is seen: von Neumann's, from the eigenvalues. -/
def entropy {ρ : Matrix B B ℂ} (h : ρ.IsHermitian) : ℝ := -∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)

/-- The energy of what is seen, for levels `E`. -/
def energy (E : B → ℝ) (ρ : Matrix B B ℂ) : ℝ := ∑ i, E i * (ρ i i).re

/-! ## Thermal correlations -/

/-- The weights `e^{-βE}`. -/
def weight (E : B → ℝ) (β : ℝ) : Matrix B B ℂ := diagonal fun i => ((Real.exp (-β * E i) : ℝ) : ℂ)

/-- **What is seen has thermal correlations** at inverse temperature `β`: the KMS condition, for every pair of readings `X` and
`Y`. Moving `Y` by `iβ` along the clock of the view swaps their order. -/
def IsThermalView (E : B → ℝ) (β : ℝ) (ρ : Matrix B B ℂ) : Prop :=
  ∀ X Y : Matrix B B ℂ, (ρ * X * (weight E β * Y * weight E (-β))).trace = (ρ * Y * X).trace

/-- **Thermal correlations leave one state.** What is seen is then in its thermal state. -/
theorem gibbs_of_thermal [Nonempty B] {E : B → ℝ} {β : ℝ} {ρ : Matrix B B ℂ} (h : IsThermalView E β ρ) (h1 : ρ.trace = 1) :
    ρ = diagonal fun i => (((gibbsDist E β).prob i : ℝ) : ℂ) := by
  have key : ∀ Y : Matrix B B ℂ, weight E β * Y * weight E (-β) * ρ = ρ * Y := fun Y => by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
    rw [Matrix.trace_mul_comm X (ρ * Y), ← h X Y, Matrix.mul_assoc ρ, Matrix.trace_mul_comm ρ, Matrix.mul_assoc X]
  have entry : ∀ i j l, ((Real.exp (-β * E i) : ℝ) : ℂ) * ((Real.exp (β * E j) : ℝ) : ℂ) * ρ j l =
      if j = l then ρ i i else 0 := fun i j l => by
    have := congrFun (congrFun (key (single i j 1)) i) l
    simpa [weight, Matrix.mul_apply, single_apply, diagonal_apply, Finset.sum_ite_eq, ite_and, neg_neg] using this
  have hne : ∀ i, ((Real.exp (-β * E i) : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have off : ∀ j l, j ≠ l → ρ j l = 0 := fun j l hjl => by
    have := entry j j l
    rw [ite_eq_right hjl, ← Complex.ofReal_mul, ← Real.exp_add] at this
    simpa using this
  obtain ⟨o⟩ := ‹Nonempty B›
  have diag : ∀ i, ρ i i = ((Real.exp (-β * E i) : ℝ) : ℂ) * (((Real.exp (β * E o) : ℝ) : ℂ) * ρ o o) := fun i => by
    have := entry i o o
    rw [ite_eq_left rfl] at this
    rw [← this, mul_assoc]
  set c := ((Real.exp (β * E o) : ℝ) : ℂ) * ρ o o with hc
  have hZ : ((partition E β : ℝ) : ℂ) * c = 1 := by
    rw [← h1, Matrix.trace, partition, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, diag i]
  have hZ0 : ((partition E β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos E β).ne'
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, diag i, gibbsDist, Complex.ofReal_div, eq_div_iff hZ0, mul_assoc, mul_comm c, hZ, mul_one]
  · rw [diagonal_apply_ne _ hij, off i j hij]

/-- A wave with the shares `p`. Each level that is seen goes with a direction of its own, `e i`, on the side that is not. -/
def paired (e : B → H) (p : B → ℝ) (i : B) : H := ((√(p i) : ℝ) : ℂ) • e i

omit [Fintype B] in
theorem seen_paired {e : B → H} (he : Orthonormal ℂ e) {p : B → ℝ} (hp : ∀ i, 0 ≤ p i) :
    seen (paired e p) = diagonal fun i => ((p i : ℝ) : ℂ) := by
  ext i j
  rw [seen_apply, paired, paired, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true, mul_one, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  · simp [h, Ne.symm h]

/-- **The wave of a vacuum.** -/
def thermalWave [Nonempty B] (e : B → H) (E : B → ℝ) (β : ℝ) : B → H := paired e (gibbsDist E β).prob

omit [DecidableEq B] in
/-- **The whole has no clock.** The boost turns the phase of a level one way on the side that is seen and the other way on the side
that is not. The wave does not change. -/
theorem thermalWave_still [Nonempty B] (e : B → H) (E : B → ℝ) (β t : ℝ) (V : H →ₗᵢ[ℂ] H)
    (hV : ∀ i, V (e i) = Complex.exp (E i * t * Complex.I) • e i) (i : B) :
    Complex.exp (-(E i * t * Complex.I)) • V (thermalWave e E β i) = thermalWave e E β i := by
  rw [thermalWave, paired, map_smul, hV, smul_comm, smul_smul, smul_smul, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-- A view in its thermal state has thermal correlations. -/
theorem thermal_of_gibbs [Nonempty B] (E : B → ℝ) (β : ℝ) :
    IsThermalView E β (diagonal fun i => (((gibbsDist E β).prob i : ℝ) : ℂ)) := fun X Y => by
  have hρ : (diagonal fun i => (((gibbsDist E β).prob i : ℝ) : ℂ)) = ((partition E β : ℝ) : ℂ)⁻¹ • weight E β := by
    rw [weight, ← diagonal_smul]
    congr 1
    funext i
    simp [gibbsDist, div_eq_inv_mul]
  have hw : weight E (-β) * weight E β = 1 := by
    rw [weight, weight, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [hρ]
  simp only [Matrix.smul_mul, trace_smul]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (weight E (-β)), hw, Matrix.mul_one, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-! ## The entropy of a view close to its thermal state -/

section bounds

variable {ρ : Matrix B B ℂ} (h : ρ.IsHermitian)

/-- The share of level `j` in the `i`-th eigenvector. -/
def share (i j : B) : ℝ := ‖(h.eigenvectorUnitary : Matrix B B ℂ) j i‖ ^ 2

theorem share_nonneg (i j : B) : 0 ≤ share h i j := sq_nonneg _

theorem share_sum_right (i : B) : ∑ j, share h i j = 1 := by
  have := congrFun (congrFun (mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2) i) i
  rw [Matrix.mul_apply, one_apply_eq] at this
  have e : ((∑ j, share h i j : ℝ) : ℂ) = 1 := by
    rw [← this, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [share, star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast e

theorem share_sum_left (j : B) : ∑ i, share h i j = 1 := by
  have := congrFun (congrFun (mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2) j) j
  rw [Matrix.mul_apply, one_apply_eq] at this
  have e : ((∑ i, share h i j : ℝ) : ℂ) = 1 := by
    rw [← this, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [share, star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast e

theorem spectral : ρ = (h.eigenvectorUnitary : Matrix B B ℂ) * diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) *
    star (h.eigenvectorUnitary : Matrix B B ℂ) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using h.spectral_theorem

/-- Diagonal entries of `U f U*`. -/
theorem conj_diag (f : B → ℝ) (j : B) : ((h.eigenvectorUnitary : Matrix B B ℂ) * diagonal (fun i => ((f i : ℝ) : ℂ)) *
    star (h.eigenvectorUnitary : Matrix B B ℂ)) j j = ((∑ i, share h i j * f i : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, Complex.star_def, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, share]
  push_cast
  ring

theorem diag_eq (j : B) : (ρ j j).re = ∑ i, share h i j * h.eigenvalues i := by
  conv_lhs => rw [spectral h]
  rw [conj_diag, Complex.ofReal_re]

theorem sq_diag_eq (j : B) : ((ρ * ρ) j j).re = ∑ i, share h i j * h.eigenvalues i ^ 2 := by
  have e : ρ * ρ = (h.eigenvectorUnitary : Matrix B B ℂ) * diagonal (fun i => ((h.eigenvalues i ^ 2 : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix B B ℂ) := by
    have hU : star (h.eigenvectorUnitary : Matrix B B ℂ) * (h.eigenvectorUnitary : Matrix B B ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
    conv_lhs => rw [spectral h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star _) (h.eigenvectorUnitary : Matrix B B ℂ), hU, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
    congr 3
    funext i
    push_cast
    ring
  rw [e, conj_diag, Complex.ofReal_re]

/-- What the entropy falls short of, against levels with the shares `q`: the relative entropy. -/
def shortfall (q : B → ℝ) : ℝ := -∑ j, (ρ j j).re * Real.log (q j) - entropy h

theorem shortfall_eq (q : B → ℝ) : shortfall h q =
    ∑ i, ∑ j, share h i j * (h.eigenvalues i * (Real.log (h.eigenvalues i) - Real.log (q j))) := by
  have e1 : ∑ i, ∑ j, share h i j * (h.eigenvalues i * Real.log (h.eigenvalues i)) =
      ∑ i, h.eigenvalues i * Real.log (h.eigenvalues i) :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, share_sum_right, one_mul]
  have e2 : ∑ i, ∑ j, share h i j * (h.eigenvalues i * Real.log (q j)) = ∑ j, (ρ j j).re * Real.log (q j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_eq h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e1, e2, shortfall, entropy]
  ring

variable {h} {q : B → ℝ} (hρ : ρ.PosSemidef) (h1 : ∑ j, (ρ j j).re = 1) (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1)

include hρ h1 hq hq1 in
/-- **Klein's inequality.** The shortfall is never negative. -/
theorem shortfall_nonneg : 0 ≤ shortfall h q := by
  have hp : ∀ i, 0 ≤ h.eigenvalues i := fun i => hρ.eigenvalues_nonneg i
  have low : ∀ i j, h.eigenvalues i - q j ≤ h.eigenvalues i * (Real.log (h.eigenvalues i) - Real.log (q j)) := fun i j => by
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using (hq j).le
    · have := Real.log_le_sub_one_of_pos (div_pos (hq j) h0)
      rw [Real.log_div (hq j).ne' h0.ne'] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h0.ne'] at this
      linarith
  have e : ∑ i, ∑ j, share h i j * (h.eigenvalues i - q j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm, Finset.sum_comm (f := fun i j => share h i j * q j)]
    simp only [← Finset.sum_mul, share_sum_left, one_mul, ← diag_eq h]
    rw [h1, hq1]
  rw [shortfall_eq, ← e]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (low i j) (share_nonneg h i j)

include hρ h1 hq in
/-- The shortfall is at most a quantity that is smooth in the view. -/
theorem shortfall_le : shortfall h q ≤ ∑ j, ((ρ * ρ) j j).re / q j - 1 := by
  have hp : ∀ i, 0 ≤ h.eigenvalues i := fun i => hρ.eigenvalues_nonneg i
  have up : ∀ i j, h.eigenvalues i * (Real.log (h.eigenvalues i) - Real.log (q j)) ≤
      h.eigenvalues i ^ 2 / q j - h.eigenvalues i := fun i j => by
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := Real.log_le_sub_one_of_pos (div_pos h0 (hq j))
      rw [Real.log_div h0.ne' (hq j).ne'] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      calc _ ≤ _ := this
        _ = _ := by ring
  have e : ∑ i, ∑ j, share h i j * (h.eigenvalues i ^ 2 / q j - h.eigenvalues i) = ∑ j, ((ρ * ρ) j j).re / q j - 1 := by
    rw [Finset.sum_comm, ← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq_diag_eq h, diag_eq h, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [shortfall_eq, ← e]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (up i j) (share_nonneg h i j)

end bounds

/-! ## A change of the wave -/

/-- **A change of the whole wave**, by an amount `x` in either direction. At `x = 0` it is the vacuum: what is seen has thermal
correlations at the temperature of `b`. -/
structure Change (b : ThermalBath) where
  /-- The side that is not seen. -/
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  /-- It has infinitely many dimensions. -/
  infinite : ¬ FiniteDimensional ℂ H
  /-- The side that is. -/
  B : Type
  [finB : Fintype B]
  [dec : DecidableEq B]
  [non : Nonempty B]
  level : B → ℝ
  wave : ℝ → B → H
  one : ∀ x, (seen (wave x)).trace = 1
  vacuum : IsThermalView level (1 / b.kT) (seen (wave 0))
  smooth : ∀ i, DifferentiableAt ℝ (fun x => wave x i) 0

attribute [instance] Change.normed Change.inner Change.finB Change.dec Change.non

namespace Change

variable {b : ThermalBath} (X : Change b)

def view (x : ℝ) : Matrix X.B X.B ℂ := seen (X.wave x)

theorem view_herm (x : ℝ) : (X.view x).IsHermitian := (seen_posSemidef _).isHermitian

def energy (x : ℝ) : ℝ := Cut.energy X.level (X.view x)

def entropy (x : ℝ) : ℝ := Cut.entropy (X.view_herm x)

/-- The thermal shares of the levels. -/
def q (i : X.B) : ℝ := (gibbsDist X.level (1 / b.kT)).prob i

theorem q_pos (i : X.B) : 0 < X.q i := gibbsDist_pos _ _ i

theorem view_zero : X.view 0 = diagonal fun i => ((X.q i : ℝ) : ℂ) := gibbs_of_thermal X.vacuum (X.one 0)

theorem sum_diag (x : ℝ) : ∑ i, (X.view x i i).re = 1 := by
  rw [← Complex.re_sum]
  exact congrArg Complex.re (X.one x)

/-- What the entropy of the view falls short of. -/
def short (x : ℝ) : ℝ := shortfall (X.view_herm x) X.q

theorem short_nonneg (x : ℝ) : 0 ≤ X.short x :=
  shortfall_nonneg (seen_posSemidef _) (X.sum_diag x) X.q_pos (gibbsDist _ _).sum_eq_one

/-- **The first law, exactly.** The entropy of the view is its energy over the temperature, less the shortfall, up to a constant. -/
theorem entropy_eq (x : ℝ) : X.entropy x = X.energy x / b.kT + Real.log (partition X.level (1 / b.kT)) - X.short x := by
  have e : ∑ j, (X.view x j j).re * Real.log (X.q j) = -(X.energy x / b.kT) - Real.log (partition X.level (1 / b.kT)) := by
    have : ∀ j, Real.log (X.q j) = -(1 / b.kT) * X.level j - Real.log (partition X.level (1 / b.kT)) := fun j =>
      log_gibbsDist _ _ j
    simp only [this, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, X.sum_diag, one_mul, energy, Cut.energy, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [short, shortfall, e, entropy]
  ring

theorem view_differentiable (i j : X.B) : DifferentiableAt ℝ (fun x => X.view x i j) 0 := by
  exact (X.smooth j).inner ℂ (X.smooth i)

/-- A bound on the shortfall that is smooth, never negative, and zero for the vacuum. -/
def bound (x : ℝ) : ℝ := ∑ j, ((X.view x * X.view x) j j).re / X.q j - 1

theorem short_le (x : ℝ) : X.short x ≤ X.bound x := shortfall_le (seen_posSemidef _) (X.sum_diag x) X.q_pos

theorem bound_zero : X.bound 0 = 0 := by
  have : ∀ j, ((X.view 0 * X.view 0) j j).re / X.q j = X.q j := fun j => by
    rw [X.view_zero, diagonal_mul_diagonal, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_div_cancel_right₀ _ (X.q_pos j).ne']
  rw [bound, Finset.sum_congr rfl fun j _ => this j, sub_eq_zero]
  exact (gibbsDist _ _).sum_eq_one

theorem short_zero : X.short 0 = 0 := le_antisymm ((X.short_le 0).trans_eq X.bound_zero) (X.short_nonneg 0)

theorem bound_deriv : HasDerivAt X.bound 0 0 := by
  have hd : DifferentiableAt ℝ X.bound 0 := by
    unfold bound
    refine (DifferentiableAt.fun_sum fun j _ => DifferentiableAt.div_const ?_ _).sub_const _
    have : (fun x => ((X.view x * X.view x) j j).re) = fun x => Complex.reCLM (∑ k, X.view x j k * X.view x k j) := by
      funext x
      simp [Matrix.mul_apply]
    rw [this]
    exact Complex.reCLM.differentiableAt.comp _
      (DifferentiableAt.fun_sum fun k _ => (X.view_differentiable j k).mul (X.view_differentiable k j))
  have hmin : IsLocalMin X.bound 0 := Eventually.of_forall fun x => by
    rw [X.bound_zero]
    exact (X.short_nonneg x).trans (X.short_le x)
  have := hd.hasDerivAt
  rwa [hmin.deriv_eq_zero] at this

/-- **The shortfall has no part of first order.** -/
theorem short_deriv : HasDerivAt X.short 0 0 := by
  have hb := X.bound_deriv
  rw [hasDerivAt_iff_isLittleO] at hb ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) hb
  rw [X.short_zero, X.bound_zero, one_mul]
  simp only [smul_zero, sub_zero, Real.norm_eq_abs]
  rw [abs_of_nonneg (X.short_nonneg x)]
  exact (X.short_le x).trans (le_abs_self _)

/-- **The first law of a cut.** To first order the entropy of what is seen changes by its energy over the temperature. Nothing is
registered. -/
theorem first_law {Q : ℝ} (hQ : HasDerivAt X.energy Q 0) : HasDerivAt X.entropy (Q / b.kT) 0 := by
  have := ((hQ.div_const b.kT).add_const (Real.log (partition X.level (1 / b.kT)))).sub X.short_deriv
  rw [sub_zero] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall X.entropy_eq)

/-- **The room left** under a cap on the entropy of the view. -/
def room (cap : ℝ → ℝ) (x : ℝ) : ℝ := cap x - X.entropy x

/-- **If the vacuum leaves the least room, the balance is exact.** The cap need not be reached. -/
theorem balance_of_least_room {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0)
    (least : ∀ᶠ x in 𝓝 0, X.room cap 0 ≤ X.room cap x) : Q = b.kT * A := by
  have h := hA.sub (X.first_law hQ)
  have h0 : A - Q / b.kT = 0 := IsLocalMin.hasDerivAt_eq_zero (f := X.room cap) least h
  have := b.hkT.ne'
  field_simp at h0
  linarith

/-- **A cap on changes in one direction gives one side only.** -/
theorem le_of_least_room_ahead {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0)
    (least : ∀ᶠ x in 𝓝[>] 0, X.room cap 0 ≤ X.room cap x) : Q ≤ b.kT * A := by
  have h := (hA.sub (X.first_law hQ)).hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have h0 : 0 ≤ A - Q / b.kT := ge_of_tendsto h (by
    filter_upwards [least, self_mem_nhdsWithin] with x hx hpos
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hx) (le_of_lt hpos))
  rwa [sub_nonneg, div_le_iff₀ b.hkT, mul_comm] at h0

/-- An unseen side with infinitely many dimensions: a direction for each whole number. -/
abbrev Unseen := lp (fun _ : ℕ => ℂ) 2

def direction : HilbertBasis ℕ ℂ Unseen := .ofRepr (.refl ℂ _)

theorem unseen_infinite : ¬ FiniteDimensional ℂ Unseen := fun _ =>
  not_finite_iff_infinite.mpr inferInstance direction.orthonormal.linearIndependent.finite

/-- One direction of the unseen side for each level. -/
def partner (B : Type) [Fintype B] (i : B) : Unseen := direction (Fintype.equivFin B i)

theorem partner_orthonormal (B : Type) [Fintype B] : Orthonormal ℂ (partner B) :=
  direction.orthonormal.comp _ (Fin.val_injective.comp (Fintype.equivFin B).injective)

/-- A change of a thermal record, as a change of a wave. Each level goes with a direction that is not seen. -/
def ofSmall (Y : FirstLaw.SmallChange b) : Change b := by
  classical
  exact
  { H := Unseen
    infinite := unseen_infinite
    B := Y.B
    level := Y.level
    wave := fun x => paired (partner Y.B) (Y.state x).prob
    one := fun x => by
      rw [seen_paired (partner_orthonormal _) (Y.state x).nonneg, trace_diagonal, ← Complex.ofReal_sum, (Y.state x).sum_eq_one,
        Complex.ofReal_one]
    vacuum := by
      rw [seen_paired (partner_orthonormal _) (Y.state 0).nonneg, Y.thermal]
      exact thermal_of_gibbs _ _
    smooth := fun i =>
      (Complex.ofRealCLM.differentiableAt.comp (0 : ℝ) ((Y.smooth i).sqrt (Y.prob_pos i).ne')).smul_const _ }

theorem energy_ofSmall (Y : FirstLaw.SmallChange b) : (ofSmall Y).energy = Y.energy := by
  funext x
  classical
  change Cut.energy Y.level (seen (paired (partner Y.B) (Y.state x).prob)) = _
  rw [seen_paired (partner_orthonormal _) (Y.state x).nonneg]
  simp [Cut.energy, FirstLaw.SmallChange.energy, meanEnergy, mul_comm]

end Change

/-- **The vacuum leaves the least room.** Some change of the wave brings the view the energy `Q` while the cap on its entropy changes by
`A`, to first order. The entropy stays under the cap. In both directions the change leaves at least as much room as the vacuum does. -/
def Holds (b : ThermalBath) (Q A : ℝ) : Prop :=
  ∃ (X : Change b) (cap : ℝ → ℝ), HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ (∀ᶠ x in 𝓝 0, X.entropy x ≤ cap x) ∧
    ∀ᶠ x in 𝓝 0, X.room cap 0 ≤ X.room cap x

/-- **The cap need not be reached.** When the balance is exact there is a change of the wave that always leaves room to spare. -/
theorem exists_unreached {b : ThermalBath} {Q A : ℝ} (h : Q = b.kT * A) :
    ∃ (X : Change b) (cap : ℝ → ℝ), HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ (∀ x, X.entropy x < cap x) ∧
      ∀ x, X.room cap 0 ≤ X.room cap x := by
  obtain ⟨Y, hY⟩ := FirstLaw.exists_change b Q
  set X := Change.ofSmall Y
  have hE : HasDerivAt X.energy Q 0 := by rwa [Change.energy_ofSmall]
  have room : ∀ x, X.room (fun x => X.energy x / b.kT + (Real.log (partition X.level (1 / b.kT)) + 1)) x = 1 + X.short x := fun x => by
    rw [Change.room, X.entropy_eq]
    ring
  refine ⟨X, fun x => X.energy x / b.kT + (Real.log (partition X.level (1 / b.kT)) + 1), hE, ?_, fun x => ?_, fun x => ?_⟩
  · have := (hE.div_const b.kT).add_const (Real.log (partition X.level (1 / b.kT)) + 1)
    rwa [h, mul_div_cancel_left₀ _ b.hkT.ne'] at this
  · have h1 := room x
    have h2 := X.short_nonneg x
    rw [Change.room] at h1
    linarith
  · rw [room, room, X.short_zero]
    linarith [X.short_nonneg x]

/-- **A cap that is never reached says as much as an equation.** -/
theorem holds_iff {b : ThermalBath} {Q A : ℝ} : Holds b Q A ↔ Q = b.kT * A :=
  ⟨fun ⟨X, _, hQ, hA, _, least⟩ => X.balance_of_least_room hQ hA least, fun h =>
    let ⟨X, cap, hQ, hA, under, least⟩ := exists_unreached h
    ⟨X, cap, hQ, hA, .of_forall fun x => (under x).le, .of_forall least⟩⟩

end

end DimensionalUnification.Cut

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.Cut

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **Einstein's equation says that the vacuum leaves the least room at every horizon.** The cap on the entropy of a view is `η × area`.
Nothing is registered, and the cap need not be reached. The stress tensor is any conserved one. -/
theorem einstein_iff_cut (hd : 3 ≤ d) :
    (∀ p k, IsNull k → Holds (S.bath K p) (S.heatAcross K p k) (S.areaEntropy K p k)) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_absorbed K hd]
  exact forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => by rw [holds_iff, FirstLaw.absorbed_iff]

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.Cut.cut_blind
#print axioms DimensionalUnification.Cut.gibbs_of_thermal
#print axioms DimensionalUnification.Cut.thermalWave_still
#print axioms DimensionalUnification.Cut.Change.first_law
#print axioms DimensionalUnification.Cut.Change.balance_of_least_room
#print axioms DimensionalUnification.Cut.Change.le_of_least_room_ahead
#print axioms DimensionalUnification.Cut.holds_iff
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_cut
