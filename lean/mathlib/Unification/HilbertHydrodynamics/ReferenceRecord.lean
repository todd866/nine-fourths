import Unification.HilbertHydrodynamics.TwoChannel
import Unification.MeasurementAsErasure

/-!
A phase reference supplies the distinction lost by homogeneous quadratic
measurements. Each coordinate uses a unit spinor. The inverse reads a ratio
of two entries of its exact two-channel density matrix. The two observables
are the off-diagonal coherence and the reference population.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification.OnsagerFlux Unification.RecordAnomalyD
open scoped Topology ComplexOrder MatrixOrder

def scale (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

theorem scale_pos (z : ℂ) : 0 < scale z := by unfold scale; positivity

/-- Affine chart with common nonzero reference amplitude, followed by normalization. -/
def reference (z : ℂ) : ChannelVec := ![1 / (scale z : ℂ), z / (scale z : ℂ)]

theorem reference_unit (z : ℂ) : unitChannel (reference z) := by
  have hp := scale_pos z
  have hs : scale z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [unitChannel, reference, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_pow]
  rw [← add_div, one_pow, hs, div_self (by positivity)]

def record (z : ℂ) : ChannelMat := dyad (reference z)
def decode (A : ChannelMat) : ℂ := A 1 0 / A 0 0

/-- This is a trace-one positive matrix, with the same convention as the
measurement-dilation results. -/
def density (z : ℂ) : Unification.MeasurementAsErasure.DensityMatrix (Fin 2) where
  mat := record z
  posSemidef := Matrix.posSemidef_vecMulVec_self_star (reference z)
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, record, dyad,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add]
    exact_mod_cast reference_unit z

theorem population (z : ℂ) : (record z 0 0).re = 1 / (1 + ‖z‖ ^ 2) := by
  have hs : scale z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hs]
  change ((1 / (scale z : ℂ)) * star (1 / (scale z : ℂ))).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos z),
    div_pow, one_pow]

theorem decode_record (z : ℂ) : decode (record z) = z := by
  have hs : (scale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos z).ne'
  change (z / (scale z : ℂ) * star (1 / (scale z : ℂ))) /
    (1 / (scale z : ℂ) * star (1 / (scale z : ℂ))) = z
  rw [mul_div_mul_right _ _ (star_ne_zero.mpr (one_div_ne_zero hs))]
  field_simp

/-- Dephasing this detector before reading it destroys the sign information again. -/
theorem pinch_sign (z : ℂ) :
    Unification.MeasurementAsErasure.pinch id (record (-z)) =
    Unification.MeasurementAsErasure.pinch id (record z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Unification.MeasurementAsErasure.pinch_apply, record, dyad, reference, scale]
  ring

def records (u : Field) (k : Wave) (j : Fin 3) := record (coeff u k j)

def reconstruct (n : ℕ) (A : Wave → Fin 3 → ChannelMat) : Field :=
  ∑ k ∈ cubeFinset 3 n, lp.single 2 k (WithLp.toLp 2 (fun j => decode (A k j)) : Mode)

theorem reconstruct_eq (u : Field) (n : ℕ) : reconstruct n (records u) = cut n u := by
  simp only [reconstruct, records, decode_record, coeff, cut, WithLp.toLp_ofLp]

/-- For finite cubes the decoder uses only the matrix entries within the cube. -/
theorem local_reconstruct {A B : Wave → Fin 3 → ChannelMat} (n : ℕ)
    (h : ∀ k ∈ cubeFinset 3 n, A k = B k) : reconstruct n A = reconstruct n B := by
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem records_injective : Function.Injective records := by
  intro u v h
  apply lp.ext
  funext k
  apply PiLp.ext
  intro j
  exact (decode_record _).symm.trans <|
    (congrArg decode (congrFun (congrFun h k) j)).trans (decode_record _)

def observedFlux (K : ℝ) (n : ℕ) (A : Wave → Fin 3 → ChannelMat) : ℝ :=
  energyFlux (cubeTrunc 3 n) K (restrictCube n (coeff (reconstruct n A)))

theorem flux_eq (u : Field) (K : ℝ) (n : ℕ) :
    observedFlux K n (records u) =
    energyFlux (cubeTrunc 3 n) K (restrictCube n (coeff u)) := by
  unfold observedFlux
  rw [reconstruct_eq]
  congr 1
  funext k
  exact (cut_coeff n u k.val).trans (ite_eq_left k.property)

/-- The same finite matrix data approximate the state in norm and the nonlinear
flux at a fixed scale. Flux convergence uses the actual Galerkin theorem,
without assuming a globally continuous cubic function on the Hilbert space. -/
theorem simultaneous_limit {u : Field} (hu : physical u) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n => (reconstruct n (records u), observedFlux K n (records u)))
      atTop (𝓝 (u, energyFluxInf K (coeff u))) := by
  simp only [flux_eq, reconstruct_eq]
  exact (cut_tendsto u).prodMk_nhds
    (energyFlux_restrictCube_tendsto hK hu.1 hu.2 (square u))

theorem flux_limit {u : Field} (hu : physical u) {M α : ℝ} (hM : 0 ≤ M)
    (hα : 1 / 3 < α) (hdecay : HasBesovShellDecayInf (coeff u) M α) :
    Tendsto (fun K => energyFluxInf K (coeff u)) atTop (𝓝 0) :=
  energyFluxInf_tendsto_zero_of_besov hM hα hu.1 hu.2 (square u) hdecay

end HilbertSpine

#print axioms HilbertSpine.scale_pos
#print axioms HilbertSpine.reference_unit
#print axioms HilbertSpine.population
#print axioms HilbertSpine.decode_record
#print axioms HilbertSpine.pinch_sign
#print axioms HilbertSpine.reconstruct_eq
#print axioms HilbertSpine.local_reconstruct
#print axioms HilbertSpine.records_injective
#print axioms HilbertSpine.flux_eq
#print axioms HilbertSpine.simultaneous_limit
#print axioms HilbertSpine.flux_limit
