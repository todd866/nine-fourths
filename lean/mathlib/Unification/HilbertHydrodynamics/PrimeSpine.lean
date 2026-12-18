import Unification.Spine
import Unification.HilbertHydrodynamics.PhaseMinimum

/-!
# Compare the prime readout with the capstone's own exterior acceleration

Use the source mass and the derived coupling of the same WeakFieldLimit.
The prime occupation cutoff is removed at each positive core width, before
taking the point limit at a fixed exterior radius. This is conditional on
the capstone premises and on the prescribed spatial readout r/a. In
particular it does not establish the ledger or the weak-field assumptions.
-/

noncomputable section
namespace HilbertSpine.PrimeSpine

open Filter Unification Unification.Spine Unification.LedgerOrbit
open scoped Topology

def strength (P : SpinePremises) := P.weakField.Gd * P.weakField.sourceMass

/-- Recover the *signed* acceleration of the potential in P, without
selecting the potential's arbitrary additive constant. -/
theorem exterior (P : SpinePremises) {r : ℝ} (hr : 0 < r) :
    -deriv P.weakField.potential r = -strength P / r^2 := by
  have hd := spatialDim_eq_three_of_premises P
  let reg := Chain.horizonRegistrar P.measurerField.toPencils
  have ht : ∀ x, (reg x).kT = (P.measurerField.measurer x).temperature := fun x => by
    rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, P.measurerField.measurer_temperature_eq_TU x]
  have h := weak_field_potential_up_to_const (le_of_eq hd.symm)
    (s := P.spacetimeRegion) (ms := P.measurerField) (reg := reg)
    ht P.ledgersBalance P.weakField hr
  have he : (P.spatialDim : ℝ) - 1 = ((2 : ℕ) : ℝ) := by rw [hd]; norm_num
  rw [(h.2.1 r hr).deriv, radialField, he, Real.rpow_natCast, strength, neg_div]

def read (P : SpinePremises) (r a : ℝ) (N : ℕ) :=
  PrimePotential.readField (strength P) a (Bath.occupied N (r/a))

/-- Existence of the inner limit is essential. A default value from
limUnder at a divergent sequence would be meaningless here. -/
theorem cutoff (P : SpinePremises) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (read P r a) atTop (𝓝 (PhasePotential.field (strength P) a r)) := by
  exact (PrimePotential.decode (strength P) ha (N := id) (s := fun _ => r)
    tendsto_id tendsto_const_nhds).snd_nhds

theorem acceleration (P : SpinePremises) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => limUnder atTop (read P r a)) (𝓝[>] 0)
      (𝓝 (-deriv P.weakField.potential r)) := by
  rw [exterior P hr]
  refine (PhasePotential.point_limit (strength P) hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (cutoff P r (show 0 < a from ha)).limUnder_eq.symm

/-- Any positive core softens the force strictly. The softened model
cannot supply the capstone's exact exterior vacuum law at finite width. -/
theorem finite_core (P : SpinePremises) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    -deriv P.weakField.potential r < limUnder atTop (read P r a) := by
  have hμ : 0 < strength P :=
    mul_pos (P.weakField.Gd_pos (le_of_eq (spatialDim_eq_three_of_premises P).symm))
      P.weakField.sourceMass_pos
  have hD : r < PhasePotential.radius a r :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos ha])
  have hD0 := hr.trans hD
  have hc := pow_lt_pow_left₀ hD hr.le (by decide : 3 ≠ 0)
  rw [exterior P hr, (cutoff P r ha).limUnder_eq, PhasePotential.field,
      div_lt_div_iff₀ (pow_pos hr 2) (pow_pos hD0 3)]
  linarith only [mul_lt_mul_of_pos_left hc hμ]

/-- The negative derivative of the finite occupation potential has
the same fixed-width limit. Its differentiability is proved eventually. -/
theorem derivative_cutoff (P : SpinePremises) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (∀ᶠ N in atTop, DifferentiableAt ℝ (PrimeForce.pot (strength P) a N) r) ∧
    Tendsto (fun N => -deriv (PrimeForce.pot (strength P) a N) r)
      atTop (𝓝 (PhasePotential.field (strength P) a r)) :=
  PrimeForce.force_limit (strength P) ha (N := id) (s := fun _ => r)
    tendsto_id tendsto_const_nhds

/-- Compare the two potentials using only their physical derivatives.
The prime model no longer requires a second signed readout. -/
theorem from_potential (P : SpinePremises) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => limUnder atTop
      (fun N => -deriv (PrimeForce.pot (strength P) a N) r)) (𝓝[>] 0)
      (𝓝 (-deriv P.weakField.potential r)) := by
  rw [exterior P hr]
  refine (PhasePotential.point_limit (strength P) hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (derivative_cutoff P r (show 0 < a from ha)).2.limUnder_eq.symm

/-- At every sufficiently large finite cutoff, a positive-radius probe
can see the opposite sign to the capstone by selecting the core width.
An unrestricted simultaneous limit cannot recover the exterior law. -/
theorem wrong_sign (P : SpinePremises) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ, 0 < a ∧ a < ε ∧ DifferentiableAt ℝ (PrimeForce.pot (strength P) a N) r ∧
        -deriv P.weakField.potential r < 0 ∧
        0 < -deriv (PrimeForce.pot (strength P) a N) r := by
  have hμ : 0 < strength P :=
    mul_pos (P.weakField.Gd_pos (le_of_eq (spatialDim_eq_three_of_premises P).symm))
      P.weakField.sourceMass_pos
  obtain ⟨c, hc, h⟩ := PrimeForce.outward hμ hr
  filter_upwards [h] with N hN ε hε
  obtain ⟨a, ha, hb, hd, hf⟩ := hN ε hε
  refine ⟨a, ha, hb, hd, ?_, (div_pos hc (pow_pos ha 2)).trans hf⟩
  rw [exterior P hr]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (pow_pos hr 2)

/-- A single angle equilibrates against all occupation phases. The derivative
of this minimum converges to the capstone's exterior acceleration in the
ordered limit. Both the spatial lag and the equilibration rule are inputs. -/
theorem from_alignment (P : SpinePremises) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => limUnder atTop
      (fun N => -deriv (PhaseMinimum.relaxed (strength P) a N) r)) (𝓝[>] 0)
      (𝓝 (-deriv P.weakField.potential r)) := by
  have hμ : 0 < strength P :=
    mul_pos (P.weakField.Gd_pos (le_of_eq (spatialDim_eq_three_of_premises P).symm))
      P.weakField.sourceMass_pos
  rw [exterior P hr]
  refine (PhasePotential.point_limit (strength P) hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hf := PhaseMinimum.force_limit hμ.le (show 0 < a from ha)
    (N := id) (s := fun _ => r) tendsto_id tendsto_const_nhds
  exact hf.2.limUnder_eq.symm

end HilbertSpine.PrimeSpine

#print axioms HilbertSpine.PrimeSpine.exterior
#print axioms HilbertSpine.PrimeSpine.cutoff
#print axioms HilbertSpine.PrimeSpine.acceleration
#print axioms HilbertSpine.PrimeSpine.finite_core
#print axioms HilbertSpine.PrimeSpine.derivative_cutoff
#print axioms HilbertSpine.PrimeSpine.from_potential
#print axioms HilbertSpine.PrimeSpine.wrong_sign
#print axioms HilbertSpine.PrimeSpine.from_alignment
