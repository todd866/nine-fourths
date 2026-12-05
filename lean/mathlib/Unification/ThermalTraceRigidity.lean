import Unification.WeilGapTheta
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! # Integer trace weights and the charge lattice

The input is the real positive-type Gram kernel of signed charge multiplicities.
In the continuum argument Gaussian reciprocity and positivity of the spectral measure
imply this positive-type condition on its atoms. Each count here is the absolute
number of states at the indicated signed charge; the ground count is one.
-/

namespace Unification.ThermalTraceRigidity

open Matrix

/-- Real Gram matrices evaluated at arbitrary finite sets of charges. -/
def GramPositive (c : ℝ → ℕ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → ℝ),
    (Matrix.of fun i j => (c (p i - p j) : ℝ)).PosSemidef

/-- The two-point positivity bound makes every unit-normalized integer count binary. -/
theorem count_zero_or_one {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c) (x : ℝ) : c x = 0 ∨ c x = 1 := by
  have h := (hp ![0, x]).dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  simp [dotProduct, mulVec, Fin.sum_univ_two, h0, he] at h
  omega

/-- An occupied charge saturates the two-point positivity inequality. Its column
in every Gram matrix therefore agrees with the column at zero. -/
theorem occupied_translation {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c) {x : ℝ} (hx : c x = 1) (y : ℝ) :
    c (y + x) = c y := by
  let p : Fin 3 → ℝ := ![0, -x, y]
  let G := Matrix.of fun i j => (c (p i - p j) : ℝ)
  let v : Fin 3 → ℝ := ![1, -1, 0]
  have hz : star v ⬝ᵥ G *ᵥ v = 0 := by
    simp [v, G, p, dotProduct, mulVec, Fin.sum_univ_three, h0, he, hx]
  have hz' := ((hp p).dotProduct_mulVec_zero_iff).mp hz
  have hy := congrFun hz' (2 : Fin 3)
  simp [v, p, dotProduct, mulVec, Fin.sum_univ_three] at hy
  have hR : (c (y + x) : ℝ) = (c y : ℝ) := by linarith only [hy]
  exact_mod_cast hR

/-- The support inherits addition and additive inverses from saturation. -/
def occupiedSubgroup (c : ℝ → ℕ) (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c) : AddSubgroup ℝ where
  carrier := {x | c x = 1}
  zero_mem' := h0
  add_mem' := by
    intro x y hx hy
    exact (occupied_translation h0 he hp hy x).trans hx
  neg_mem' := by
    intro x hx
    exact (he x).trans hx

/-- Finite counting in the positive unit interval separates the origin. The
cyclic-subgroup theorem for the real line then supplies a lattice generator. -/
theorem occupied_lattice {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c)
    (hfin : Set.Finite ({x : ℝ | c x = 1} ∩ Set.Ioc 0 1)) :
    ∃ a : ℝ, AddSubgroup.zmultiples a = occupiedSubgroup c h0 he hp := by
  classical
  let H := occupiedSubgroup c h0 he hp
  let S := hfin.toFinset
  have hS : ∀ x, x ∈ S ↔ c x = 1 ∧ 0 < x ∧ x ≤ 1 := by simp [S]
  have hgap : ∃ ε : ℝ, 0 < ε ∧ Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    by_cases hne : S.Nonempty
    · let ε := S.min' hne
      have hm := (hS ε).mp (Finset.min'_mem S hne)
      refine ⟨ε, hm.2.1, Set.disjoint_left.mpr ?_⟩
      intro z hz hinterval
      have hzS := (hS z).mpr ⟨hz, hinterval.1, hinterval.2.le.trans hm.2.2⟩
      exact (not_lt_of_ge (Finset.min'_le S z hzS)) hinterval.2
    · refine ⟨1, zero_lt_one, Set.disjoint_left.mpr ?_⟩
      intro z hz hinterval
      exact hne ⟨z, (hS z).mpr ⟨hz,hinterval.1,hinterval.2.le⟩⟩
  obtain ⟨ε,hε,hd⟩ := hgap
  exact H.isAddCyclic_iff_exists_zmultiples_eq.mp (H.isAddCyclic_of_disjoint_Ioo_zero hε hd)

open Filter Topology

/-- A rescaled reciprocal Gaussian trace has the same reciprocal calibration
only at unit spacing. The large-time limit is its single surviving ground state. -/
theorem reciprocal_spacing {K : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hground : Tendsto K atTop (𝓝 1))
    (hunit : ∀ t : ℝ, 0 < t → K (1/t) = Real.sqrt t * K t)
    (hscaled : ∀ t : ℝ, 0 < t → K (a^2 * (1/t)) = Real.sqrt t * K (a^2 * t)) :
    a = 1 := by
  have hrel : (fun t : ℝ ↦ a * K (a^2 * t)) =ᶠ[atTop] (fun t ↦ K (t / a^2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := hunit (t / a^2) (by positivity)
    rw [show 1 / (t / a^2) = a^2 * (1/t) by field_simp,
      Real.sqrt_div ht.le, Real.sqrt_sq ha.le, hscaled t ht] at h
    have hs := Real.sqrt_pos.mpr ht
    field_simp at h
    exact h
  have left : Tendsto (fun t : ℝ ↦ a * K (a^2*t)) atTop (𝓝 a) := by
    simpa using (hground.comp (tendsto_id.const_mul_atTop (sq_pos_of_pos ha))).const_mul a
  have right : Tendsto (fun t : ℝ ↦ K (t/a^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      hground.comp (tendsto_id.const_mul_atTop (inv_pos.mpr (sq_pos_of_pos ha)))
  exact tendsto_nhds_unique (left.congr' hrel) right

/-- The Gaussian thermal trace over the occupied subgroup. Binary multiplicities
mean that summing once over this subtype counts every state with its actual weight. -/
noncomputable def chargeTrace (H : AddSubgroup ℝ) (t : ℝ) : ℝ :=
  ∑' x : H, Real.exp (-Real.pi * (x : ℝ)^2 * t)

private theorem trace_on_lattice {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    chargeTrace (AddSubgroup.zmultiples a) t = WeilGapTheta.theta (a^2*t) := by
  unfold chargeTrace
  rw [← (AddSubgroup.zmultiplesEquivInt ha).symm.toEquiv.tsum_eq]
  convert (HurwitzZeta.hasSum_int_evenKernel 0 (show 0 < a^2*t by positivity)).tsum_eq using 1
  · apply tsum_congr
    intro n
    simp [zsmul_eq_mul]
    ring_nf
  · simp [WeilGapTheta.theta]

private theorem unit_ground_limit : Tendsto WeilGapTheta.theta atTop (𝓝 1) := by
  obtain ⟨p,hp,hbound⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  have hdecay := hbound.trans_tendsto
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)))
  change Tendsto (fun t : ℝ ↦ HurwitzZeta.evenKernel (0 : UnitAddCircle) t) atTop (𝓝 1)
  simpa [Function.comp_def] using hdecay.add_const 1

/-- Positive-type integral multiplicities with one ground state count exactly
the integer lattice if their occupied-charge heat trace is Jacobi reciprocal. -/
theorem thermal_integer_lattice {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c) (hfin : Set.Finite ({x : ℝ | c x = 1} ∩ Set.Ioc 0 1))
    (hr : WeilGapTheta.Reciprocal (chargeTrace (occupiedSubgroup c h0 he hp))) :
    occupiedSubgroup c h0 he hp = AddSubgroup.zmultiples 1 := by
  obtain ⟨a, hgen⟩ := occupied_lattice h0 he hp hfin
  rw [← hgen] at hr ⊢
  have ha : a ≠ 0 := by
    rintro rfl
    rw [AddSubgroup.zmultiples_zero_eq_bot] at hr
    have hbot (t : ℝ) : chargeTrace ⊥ t = 1 := by
      unfold chargeTrace
      rw [tsum_eq_single (0 : (⊥ : AddSubgroup ℝ))]
      · simp
      · intro x hx
        exact (hx (Subsingleton.elim x 0)).elim
    have h := hr 4 (by norm_num)
    rw [hbot, hbot] at h
    norm_num at h
  have hrec : ∀ t : ℝ, 0 < t →
      WeilGapTheta.theta (|a|^2 * (1/t)) = Real.sqrt t * WeilGapTheta.theta (|a|^2 * t) := by
    intro t ht
    simpa only [sq_abs, trace_on_lattice ha ht, trace_on_lattice ha (one_div_pos.mpr ht)]
      using hr t ht
  have hs := reciprocal_spacing (abs_pos.mpr ha) unit_ground_limit
    WeilGapTheta.theta_reciprocal hrec
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h] at hs
    rw [hs]
  · rw [abs_of_neg h] at hs
    calc
      AddSubgroup.zmultiples a = AddSubgroup.zmultiples (-a) := AddSubgroup.zmultiples_neg.symm
      _ = AddSubgroup.zmultiples 1 := by rw [hs]

/-- A finite partition sum at one temperature supplies the local-finiteness
hypothesis; no lower bound for a nonzero charge is postulated. -/
theorem finite_charges_of_partition {c : ℝ → ℕ}
    (hs : Summable (fun x : ℝ ↦ (c x : ℝ) * Real.exp (-Real.pi * x^2))) :
    Set.Finite ({x : ℝ | c x = 1} ∩ Set.Ioc 0 1) := by
  have hev : ∀ᶠ x : ℝ in cofinite, (c x : ℝ) * Real.exp (-Real.pi * x^2) < Real.exp (-Real.pi) :=
    (tendsto_order.mp hs.tendsto_cofinite_zero).2 _ (Real.exp_pos _)
  refine (Filter.mem_cofinite.mp hev).subset ?_
  intro x hx
  have hc : c x = 1 := hx.1
  have hpos := hx.2.1
  have hle := hx.2.2
  change ¬ (c x : ℝ) * Real.exp (-Real.pi * x^2) < Real.exp (-Real.pi)
  rw [hc, Nat.cast_one, one_mul, Real.exp_lt_exp]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le
    (mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1+x by linarith))]

/-- The canonical trace with absolute signed-charge multiplicities. -/
noncomputable def partition (c : ℝ → ℕ) (t : ℝ) : ℝ :=
  ∑' x : ℝ, (c x : ℝ) * Real.exp (-Real.pi * x^2 * t)

theorem partition_eq_occupied {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c) : partition c = chargeTrace (occupiedSubgroup c h0 he hp) := by
  funext t
  let H := occupiedSubgroup c h0 he hp
  let f := fun x : ℝ ↦ (c x : ℝ) * Real.exp (-Real.pi * x^2 * t)
  have hsupport : Function.support f ⊆ (H : Set ℝ) := by
    intro x hx
    rcases count_zero_or_one h0 he hp x with ha | ha
    · exact False.elim (hx (by simp [f, ha]))
    · exact ha
  change (∑' x : ℝ, f x) = ∑' x : H, Real.exp (-Real.pi * (x : ℝ)^2 * t)
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  apply tsum_congr
  intro x
  have hx : c (x : ℝ) = 1 := x.property
  simp [f, hx]

/-- The actual state-counted heat trace is reciprocal only for the unit charge
lattice, assuming atom-kernel positivity, unit ground count, evenness and
convergence of the partition sum at a single temperature. -/
theorem integer_lattice_of_partition {c : ℝ → ℕ} (h0 : c 0 = 1) (he : ∀ x, c (-x) = c x)
    (hp : GramPositive c)
    (hs : Summable (fun x : ℝ ↦ (c x : ℝ) * Real.exp (-Real.pi * x^2)))
    (hr : WeilGapTheta.Reciprocal (partition c)) :
    occupiedSubgroup c h0 he hp = AddSubgroup.zmultiples 1 := by
  rw [partition_eq_occupied h0 he hp] at hr
  exact thermal_integer_lattice h0 he hp (finite_charges_of_partition hs) hr

/-- The state-counted trace now agrees with the actual Jacobi kernel at every
positive inverse temperature. Its Mellin transform is completed Riemann zeta on
the open half-plane of absolute convergence. -/
theorem partition_mellin_eq_completed {c : ℝ → ℕ} (h0 : c 0 = 1)
    (he : ∀ x, c (-x) = c x) (hp : GramPositive c)
    (hs : Summable (fun x : ℝ ↦ (c x : ℝ) * Real.exp (-Real.pi * x^2)))
    (hr : WeilGapTheta.Reciprocal (partition c)) {s : ℂ} (hRe : 1 < s.re) :
    mellin (fun t => ((partition c t : ℂ) - 1) / 2) (s/2) = completedRiemannZeta s := by
  have hkernel {t : ℝ} (ht : 0 < t) : partition c t = WeilGapTheta.theta t := by
    rw [partition_eq_occupied h0 he hp, integer_lattice_of_partition h0 he hp hs hr]
    simpa using trace_on_lattice (a := 1) one_ne_zero ht
  rw [← WeilGapTheta.gap_mellin_eq_completed hRe]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [hkernel ht]

end Unification.ThermalTraceRigidity
