import DimensionalUnification.Whole

/-!
# How many dimensions the whole has

A number of states is not a dimension. One line has room for any number of points, if they may lie as close together as we like. So
what is said here is about dimension itself (Hausdorff's), and nothing is counted.

**What makes a dimension.** `M` is whatever carries the phases of some modes. It is compact, and each phase can be **read** from it: a
small change of `M` changes the phase by a small amount at most (`LipschitzWith`). Both are needed. If phases need not be read in this way,
one line has room for everything. If `M` need not be compact, the bare line of time carries the whole (`line_carries`): the history
comes back as near as we like to where it was, and the line does not.

* `dimH_torus`: the phases of `m` modes make a space of dimension `m`.
* `history_is_a_line`: the history of the modes is a line. It has dimension one at most.
* `dimH_closure_history`: when the history comes near every combination of phases, what it winds through has dimension `m`. So a time
  with one dimension draws out as many as there are modes.
* `modes_le_dimH`: whatever such a history is read from has a dimension for each mode.
* `join_needs_both`: two records of different modes need the dimensions of both together. So two records with three each are joined by
  nothing with fewer than six.
* `no_finite_dimension`: if there are infinitely many modes, nothing with finitely many dimensions carries the history.

**The whole of the prime modes.** `Whole.flow` comes near every combination of its phases, so for it nothing of that kind is assumed.
* `whole_has_no_finite_dimension`: nothing with finitely many dimensions carries it.
* `prime_records_need_six`: two records that read three primes each, all different, are joined by nothing with fewer than six.
* `exists_carrier`: something does carry the whole, so the first of these is not empty.

**Assumed**: that the carrier is compact and the phases can be read from it in this sense. The dimension is that of the states of the whole. It is not a number of
directions in space, which belongs to a record.
-/

namespace DimensionalUnification.Dimension

open Set Metric MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The phase of one mode, on its circle. -/
abbrev Phase := Whole.ModePhase

variable {ι : Type*} [Fintype ι]

/-- The phases reached from given angles. -/
def wind (x : ι → ℝ) : ι → Phase := fun i => (x i : Phase)

theorem dist_coe_le (x y : ℝ) : dist (x : Phase) (y : Phase) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem wind_lipschitz : LipschitzWith 1 (wind (ι := ι)) := LipschitzWith.of_dist_le_mul fun x y => by
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun i => (dist_coe_le _ _).trans (dist_le_pi_dist x y i)

omit [Fintype ι] in
theorem wind_surjective : Function.Surjective (wind (ι := ι)) := fun y =>
  ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose, funext fun i => (QuotientAddGroup.mk_surjective (y i)).choose_spec⟩

/-- Near one state, angles and phases have the same distances. -/
theorem wind_isometry : Isometry fun x : ball (0 : ι → ℝ) 1 => wind (x : ι → ℝ) := Isometry.of_dist_eq fun x y => by
  have near : ∀ i, dist ((x : ι → ℝ) i : Phase) ((y : ι → ℝ) i : Phase) = dist ((x : ι → ℝ) i) ((y : ι → ℝ) i) := fun i => by
    rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, Real.norm_eq_abs]
    refine (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr ?_
    have hx := (dist_le_pi_dist (x : ι → ℝ) 0 i).trans_lt (mem_ball.mp x.2)
    have hy := (dist_le_pi_dist (y : ι → ℝ) 0 i).trans_lt (mem_ball.mp y.2)
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at hx hy
    have := abs_sub ((x : ι → ℝ) i) ((y : ι → ℝ) i)
    rw [abs_of_pos Real.two_pi_pos]
    linarith [Real.pi_gt_three]
  refine le_antisymm ?_ ?_
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => (near i).trans_le (dist_le_pi_dist (x : ι → ℝ) y i)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => (near i).symm.trans_le (dist_le_pi_dist (wind (x : ι → ℝ)) (wind y) i)

/-- **The phases of `m` modes make a space of dimension `m`.** -/
theorem dimH_torus : dimH (univ : Set (ι → Phase)) = Fintype.card ι := by
  refine le_antisymm ?_ ?_
  · rw [← wind_surjective.range_eq, ← Real.dimH_univ_pi ι]
    exact wind_lipschitz.dimH_range_le
  · rw [← Real.dimH_ball_pi (0 : ι → ℝ) one_pos]
    calc dimH (ball (0 : ι → ℝ) 1) = dimH (univ : Set (ball (0 : ι → ℝ) 1)) := by
          have h : Isometry ((↑) : ball (0 : ι → ℝ) 1 → ι → ℝ) := isometry_subtype_coe
          rw [← h.dimH_image, image_univ, Subtype.range_coe]
      _ = dimH (range fun x : ball (0 : ι → ℝ) 1 => wind (x : ι → ℝ)) := by rw [← image_univ, wind_isometry.dimH_image]
      _ ≤ _ := dimH_mono (subset_univ _)

/-! ## A line that winds through many dimensions -/

/-- The history of modes with frequencies `ω`. The label `t` only orders it. -/
def history (ω : ι → ℝ) (t : ℝ) : ι → Phase := wind fun i => t * ω i

/-- **The history is a line.** -/
theorem history_is_a_line (ω : ι → ℝ) : dimH (range (history ω)) ≤ 1 := by
  have h : LipschitzWith (1 * ‖ω‖₊) (history ω) := wind_lipschitz.comp <| LipschitzWith.of_dist_le_mul fun s t => by
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [Real.dist_eq, ← sub_mul, abs_mul, mul_comm, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm ω i) dist_nonneg
  exact h.dimH_range_le.trans_eq Real.dimH_univ

/-- **What it winds through has a dimension for each mode.** -/
theorem dimH_closure_history {ω : ι → ℝ} (h : Dense (range (history ω))) :
    dimH (closure (range (history ω))) = Fintype.card ι := by rw [h.closure_eq, dimH_torus]

/-! ## What carries it -/

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Whatever the phases are read from has a dimension for each mode.** -/
theorem modes_le_dimH {K : ℝ≥0} {read : M → ι → Phase} (hr : LipschitzWith K read) (h : Dense (range read)) :
    (Fintype.card ι : ℝ≥0∞) ≤ dimH (univ : Set M) := by
  rw [← dimH_torus, ← h.closure_eq, (isCompact_range hr.continuous).isClosed.closure_eq]
  exact hr.dimH_range_le

/-- **The join of two records needs the dimensions of both.** They read different modes, and each reading of one occurs, as nearly as
we like, with each reading of the other. -/
theorem join_needs_both {κ : Type*} [Fintype κ] {K L : ℝ≥0} {f : M → ι → Phase} {g : M → κ → Phase} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (h : Dense (range fun x => Sum.elim (f x) (g x))) :
    (Fintype.card ι + Fintype.card κ : ℝ≥0∞) ≤ dimH (univ : Set M) := by
  have hr : LipschitzWith (max K L) fun x => Sum.elim (f x) (g x) := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (by positivity)).mpr fun i => by
      rcases i with i | i
      · exact (dist_le_pi_dist (f x) (f y) i).trans ((hf.dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K L)) dist_nonneg))
      · exact (dist_le_pi_dist (g x) (g y) i).trans ((hg.dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right K L)) dist_nonneg))
  simpa using modes_le_dimH hr h

/-- **Two records of three modes each are joined by nothing with fewer than six dimensions.** -/
theorem two_records_need_six_dimensions {K L : ℝ≥0} {f g : M → Fin 3 → Phase} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (h : Dense (range fun x => Sum.elim (f x) (g x))) : 6 ≤ dimH (univ : Set M) := by
  have := join_needs_both hf hg h
  norm_num at this
  exact this

/-- **Nothing with finitely many dimensions carries infinitely many modes.** Each mode is read from `M` in its own way, with its own
constant. For any finitely many of them, the readings come near every combination. -/
theorem no_finite_dimension {P : Type*} [Infinite P] {read : M → P → Phase} (hr : ∀ p, ∃ K, LipschitzWith K fun x => read x p)
    (h : ∀ s : Finset P, Dense (range fun x (p : s) => read x p)) : dimH (univ : Set M) = ⊤ := by
  choose K hK using hr
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge r
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq P n
  have hread : LipschitzWith (s.sup K) fun x (p : s) => read x p := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (by positivity)).mpr fun p => ((hK p).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup p.2)) dist_nonneg)
  have := modes_le_dimH hread (h s)
  rw [Fintype.card_coe, hs] at this
  exact (by exact_mod_cast hn : (r : ℝ≥0∞) ≤ n).trans this

/-! ## The whole of the prime modes -/

/-- **`M` carries the modes `p` of the whole.** Each of them can be read from it, and their history runs in it. -/
structure Carries (M : Type*) [MetricSpace M] {κ : Type*} (p : κ → Nat.Primes) where
  read : M → κ → Phase
  lipschitz : ∀ i, ∃ K, LipschitzWith K fun x => read x i
  path : ℝ → M
  runs : ∀ t i, read (path t) i = Whole.flow t (p i)

/-- Different primes come near every combination of phases. -/
theorem dense_modes {κ : Type*} {p : κ → Nat.Primes} (hp : Function.Injective p) :
    Dense (range fun t i => Whole.flow t (p i)) := by
  have hc : Continuous fun (θ : Whole.State) i => θ (p i) := continuous_pi fun i => continuous_apply (p i)
  have hs : Function.Surjective fun (θ : Whole.State) i => θ (p i) := fun y =>
    ⟨Function.extend p y 0, funext fun i => hp.extend_apply y 0 i⟩
  refine (hs.denseRange.dense_image hc (Whole.dense_flow_tail 0)).mono ?_
  rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
  exact ⟨t, rfl⟩

omit [CompactSpace M] in
theorem Carries.dense {κ ν : Type*} {p : κ → Nat.Primes} (C : Carries M p) (hp : Function.Injective p) {e : ν → κ}
    (he : Function.Injective e) : Dense (range fun x i => C.read x (e i)) := by
  refine (dense_modes (hp.comp he)).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨C.path t, funext fun i => C.runs t (e i)⟩

/-- **Nothing compact with finitely many dimensions carries the whole.** -/
theorem whole_has_no_finite_dimension (C : Carries M (id : Nat.Primes → Nat.Primes)) : dimH (univ : Set M) = ⊤ :=
  no_finite_dimension C.lipschitz fun _ => C.dense Function.injective_id Subtype.val_injective

/-- **Two records of the whole read three primes each, all different. What carries those six modes, and no more, has six dimensions at
least.** -/
theorem prime_records_need_six {p q : Fin 3 → Nat.Primes} (h : Function.Injective (Sum.elim p q))
    (C : Carries M (Sum.elim p q)) : 6 ≤ dimH (univ : Set M) := by
  choose K hK using C.lipschitz
  have hr : LipschitzWith (Finset.univ.sup K) C.read := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (by positivity)).mpr fun i => ((hK i).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)
  have := modes_le_dimH hr (C.dense h Function.injective_id)
  norm_num at this
  exact this

/-- **The bare line of time carries the whole**, and has one dimension. It is not compact. -/
def line_carries : Carries ℝ (id : Nat.Primes → Nat.Primes) where
  read := Whole.flow
  lipschitz p := ⟨‖Real.log (p.val : ℝ)‖₊, LipschitzWith.of_dist_le_mul fun s t => (dist_coe_le _ _).trans_eq (by
    rw [Real.dist_eq, ← sub_mul, abs_mul, mul_comm, ← Real.dist_eq, coe_nnNorm, Real.norm_eq_abs])⟩
  path := id
  runs _ _ := rfl

/-- **Such a thing exists for the whole**: the torus of all the prime modes, with a metric in which later modes weigh less. -/
theorem exists_carrier : ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    Nonempty (Carries M (id : Nat.Primes → Nat.Primes)) := by
  let _ := Encodable.ofCountable Nat.Primes
  let _ : MetricSpace Whole.State := PiCountable.metricSpace
  refine ⟨Whole.State, inferInstance, inferInstanceAs (CompactSpace (Nat.Primes → Phase)), ⟨⟨id, fun p => ?_, Whole.flow, fun _ _ => rfl⟩⟩⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := Phase)).isBounded
  set w : ℝ := 2⁻¹ ^ Encodable.encode p
  have hw : 0 < w := by positivity
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD (mem_univ (0 : Phase)) (mem_univ 0))
  refine ⟨Real.toNNReal (1 + D / w), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hmin : min w (dist (x p) (y p)) ≤ dist x y := PiCountable.min_dist_le_dist_pi x y p
  have hd := hD (mem_univ (x p)) (mem_univ (y p))
  change dist (x p) (y p) ≤ (1 + D / w) * dist x y
  have h0 : 0 ≤ dist x y := dist_nonneg
  rcases min_le_iff.mp hmin with h | h
  · have : D ≤ D / w * dist x y := by
      calc D = D / w * w := (div_mul_cancel₀ D hw.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith
  · have : 0 ≤ D / w * dist x y := by positivity
    nlinarith

end

end DimensionalUnification.Dimension

#print axioms DimensionalUnification.Dimension.dimH_torus
#print axioms DimensionalUnification.Dimension.history_is_a_line
#print axioms DimensionalUnification.Dimension.join_needs_both
#print axioms DimensionalUnification.Dimension.two_records_need_six_dimensions
#print axioms DimensionalUnification.Dimension.no_finite_dimension
#print axioms DimensionalUnification.Dimension.whole_has_no_finite_dimension
#print axioms DimensionalUnification.Dimension.prime_records_need_six
#print axioms DimensionalUnification.Dimension.exists_carrier
