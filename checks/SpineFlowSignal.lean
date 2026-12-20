import SpineCompact

/-!
# Reading a finite word from a flow recorder

Build SpineCompact as in SpineCutBudget.lean, then run
`lean ../../checks/SpineFlowSignal.lean` with that same LEAN_PATH.

A uniform choice of word can be realised by preparing selected velocities
inside the recorder's agreement set. Their decoded updates distinguish the
words even along one positive ray. For scalar readings of the update norm,
`robust_supply` finds a positive interval of width L where all words can
be copied under errors strictly below ε > 0 exactly when
2 ε (2^flowChannels − 1) ≤ L. The endpoints are available to the encoder.
This gives no distribution of naturally occurring velocities or independent
variation of the product channels. The bound concerns scalar norm readings.
-/

namespace SpineFlowSignal

open Whole Unification Unification.Spine Unification.Interlock SpineCutBudget
noncomputable section

variable {K m : ℕ} {U : Set (resolvedVelocities K)}

theorem nonzero_update (hK : 2 ≤ K) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, resolvedVertex K u u ≠ 0 := by
  by_contra! h
  let Z : SelfUpdateRecorder K 0 := ⟨0, 0, 0⟩
  have bound := self_update_recorder_lower Z ho hne (by
    intro v hv
    simp [Z, SelfUpdateRecorder.eval, h v hv])
  have lower := retainedCount_ge_cube_div_eight hK
  rw [show retainedCount K = 0 by omega, Nat.cast_zero] at lower
  exact (not_lt_of_ge lower) (by positivity)

def products (R : SelfUpdateRecorder K m) (u : resolvedVelocities K) :=
  channelProduct (Fin m) (R.left u) (R.right u)

theorem ray_code (R : SelfUpdateRecorder K m) (hK : 2 ≤ K)
    (ho : IsOpen U) (hne : U.Nonempty)
    (agree : ∀ v ∈ U, R.eval v = resolvedVertex K v v) :
    ∃ v : ℕ → resolvedVelocities K, (∀ i, v i ∈ U) ∧
      Function.Injective (fun i => R.eval (v i)) ∧
      ∀ i j c, 0 < products R (v i) c ↔ 0 < products R (v j) c := by
  obtain ⟨u, hu, nz⟩ := nonzero_update hK ho hne
  let S := Set.Ioi (0 : ℝ) ∩ (fun t : ℝ => t • u) ⁻¹' U
  have op : IsOpen S := isOpen_Ioi.inter (ho.preimage (continuous_id.smul continuous_const))
  have mem : (1 : ℝ) ∈ S := ⟨by show (0 : ℝ) < 1; norm_num, by simpa using hu⟩
  let f := Set.Infinite.natEmbedding S (infinite_of_mem_nhds 1 (op.mem_nhds mem))
  let t (i : ℕ) : ℝ := (f i).val
  have pos (i) : 0 < t i := (f i).property.1
  have good (i) : t i • u ∈ U := (f i).property.2
  refine ⟨fun i => t i • u, good, ?_, ?_⟩
  · intro i j eq
    change R.eval (t i • u) = R.eval (t j • u) at eq
    rw [agree _ (good i), agree _ (good j), resolvedVertex_smul_left,
      resolvedVertex_smul_right, resolvedVertex_smul_left, resolvedVertex_smul_right,
      smul_smul, smul_smul] at eq
    have same : t i * t i = t j * t j := smul_left_injective ℝ nz eq
    apply f.injective
    apply Subtype.ext
    change t i = t j
    nlinarith [pos i, pos j]
  · intro i j c
    have scale (l : ℕ) : products R (t l • u) c = t l ^ 2 * products R u c := by
      simp only [products, channelProduct, Pi.mul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [scale, scale, mul_pos_iff_of_pos_left (pow_pos (pos i) 2),
      mul_pos_iff_of_pos_left (pow_pos (pos j) 2)]

abbrev cutoff (P : SpinePremises) := ⌊P.cascade.cutoffRatio⌋₊

theorem cutoff_ge (P : SpinePremises) : 2 ≤ cutoff P := by
  obtain ⟨_, hK, _⟩ := gt_horizonInterlockThreshold_implies P.pc P.hM_bh P.hRe_gt
  let L := P.cascade.toCascadeCutoffLedger_of_uniformExcess
    (OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff P.selfSimilar)
  have eq : P.cascade.cutoffRatio = P.cascade.reynolds ^ ((3 : ℝ) / 4) :=
    k41_balance_cutoff_eq L.cutoffRatio_pos L.hK41_rate_derived L.hK41_visc_derived
  unfold cutoff
  rw [eq]
  exact Nat.le_floor hK

/-- Transport the actual recorder along the dimension theorem. -/
def recorded (P : SpinePremises) :
    Σ' (R : SelfUpdateRecorder (cutoff P) P.flowChannels)
      (V : Set (resolvedVelocities (cutoff P))),
        IsOpen V ∧ V.Nonempty ∧ ∀ v ∈ V, R.eval v = resolvedVertex (cutoff P) v v := by
  change DimFlowRecorder 3 (cutoff P) P.flowChannels
  exact (spatialDim_eq_three_of_premises P) ▸ P.flowRec

abbrev Word (P : SpinePremises) := Fin (2 ^ P.flowChannels)

/-- A preparation and an exact amplitude decoder feeding the actual compact
shear. The Boolean test on each product has the same value at every word. -/
theorem supply (P : SpinePremises) :
    let R := (recorded P).1
    ∃ (prepare : Word P → resolvedVelocities (cutoff P))
      (readout : resolvedVelocities (cutoff P) → Word P),
      (∀ w, prepare w ∈ (recorded P).2.1) ∧
      (∀ w, (repack P).marginalStep (readout (R.eval (prepare w)), (0 : Word P)) =
        (w, w)) ∧
      (∀ i j c, 0 < products R (prepare i) c ↔ 0 < products R (prepare j) c) := by
  intro R
  obtain ⟨ho, hn, agree⟩ := (recorded P).2.2
  obtain ⟨v, good, inj, same⟩ := ray_code R (cutoff_ge P) ho hn agree
  let f (w : Word P) := R.eval (v w.val)
  have hf : Function.Injective f := fun _ _ h => Fin.ext (inj h)
  refine ⟨fun w => v w.val, Function.invFun f, fun w => good _, ?_,
    fun i j c => same _ _ c⟩
  intro w
  change (Function.invFun f (f w), Function.invFun f (f w) + 0) = (w, w)
  rw [Function.leftInverse_invFun hf w, add_zero]

/-- On these same preparations, even a joint decoder of all the positive
versus nonpositive tests cannot recover the input word. -/
theorem sign_obstruction (P : SpinePremises) :
    let R := (recorded P).1
    ∃ (prepare : Word P → resolvedVelocities (cutoff P))
      (readout : resolvedVelocities (cutoff P) → Word P),
      (∀ w, prepare w ∈ (recorded P).2.1) ∧
      (∀ w, (repack P).marginalStep (readout (R.eval (prepare w)), (0 : Word P)) =
        (w, w)) ∧
      ¬ ∃ decode : (Fin P.flowChannels → Prop) → Word P,
        ∀ w, decode (fun c => 0 < products R (prepare w) c) = w := by
  intro R
  obtain ⟨prepare, readout, good, copied, same⟩ := supply P
  refine ⟨prepare, readout, good, copied, ?_⟩
  rintro ⟨decode, ok⟩
  have lower := self_update_recorder_lower R (recorded P).2.2.1
    (recorded P).2.2.2.1 (recorded P).2.2.2.2
  have hk := cutoff_ge P
  have hpos : 0 < retainedCount (cutoff P) := by
    unfold retainedCount
    have : 0 < cutoff P / 2 := by omega
    positivity
  have hm : 0 < P.flowChannels := by omega
  have hw : 1 < 2 ^ P.flowChannels := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm.ne'
  let a : Word P := ⟨0, by omega⟩
  let b : Word P := ⟨1, hw⟩
  have eq : a = b := (ok a).symm.trans
    ((congrArg decode (funext fun c => propext (same a b c))).trans (ok b))
  exact Nat.zero_ne_one (congrArg Fin.val eq)

#print axioms sign_obstruction
#print axioms nonzero_update
#print axioms ray_code
#print axioms cutoff_ge
#print axioms recorded
#print axioms supply

/-- Uniform recovery from scalar errors strictly below ε. -/
def Reliable {N : ℕ} (x : Fin N → ℝ) (readout : ℝ → Fin N) (ε : ℝ) : Prop :=
  ∀ i y, |y - x i| < ε → readout y = i

/-- Sharp scalar packing bound. If a smaller interval worked, placing
readings in half-open bins of width 2ε would give an injection into N−1 bins. -/
theorem packing {N : ℕ} [NeZero N] {a L ε : ℝ} (he : 0 < ε)
    {x : Fin N → ℝ} {readout : ℝ → Fin N} (ok : Reliable x readout ε)
    (bounds : ∀ i, x i ∈ Set.Icc a (a + L)) :
    2 * ε * ((N - 1 : ℕ) : ℝ) ≤ L := by
  by_contra! h
  have pos : 0 < 2 * ε := by positivity
  let z (i : Fin N) := (x i - a) / (2 * ε)
  have nonneg (i) : 0 ≤ z i := div_nonneg (sub_nonneg.mpr (bounds i).1) pos.le
  let bin (i : Fin N) : Fin (N - 1) := ⟨⌊z i⌋₊, (Nat.floor_lt (nonneg i)).mpr
    ((div_lt_iff₀ pos).mpr (by linarith [(bounds i).2]))⟩
  have inj : Function.Injective bin := by
    intro i j eq
    have same : ⌊z i⌋₊ = ⌊z j⌋₊ := congrArg Fin.val eq
    have gap (p q : Fin N) (e : ⌊z p⌋₊ = ⌊z q⌋₊) : x p - x q < 2 * ε := by
      have g := Nat.lt_floor_add_one (z p)
      rw [e] at g
      have t : z p - z q < 1 := by linarith [Nat.floor_le (nonneg q)]
      unfold z at t
      rw [← sub_div, div_lt_iff₀ pos] at t
      linarith
    have l := gap i j same
    have r := gap j i same.symm
    exact (ok i ((x i + x j)/2) (abs_lt.mpr (by constructor <;> linarith))).symm.trans
      (ok j _ (abs_lt.mpr (by constructor <;> linarith)))
  have count := Fintype.card_le_of_injective bin inj
  simp only [Fintype.card_fin] at count
  have hn := NeZero.ne N
  omega

theorem grid {N : ℕ} [NeZero N] (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ readout, Reliable (fun i : Fin N => a + 2 * ε * i.val) readout ε := by
  classical
  let near (y : ℝ) (i : Fin N) := |y - (a + 2 * ε * i.val)| < ε
  refine ⟨fun y => if h : ∃ i, near y i then h.choose else 0, ?_⟩
  intro i y hi
  have h : ∃ j, near y j := ⟨i, hi⟩
  simp only [dite_eq_left h]
  have unique (j k : Fin N) (hj : near y j) (hk : near y k) : j ≤ k := by
    by_contra! lt
    have d : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val from lt)
    unfold near at hj hk
    nlinarith [(abs_lt.mp hj).1, (abs_lt.mp hk).2]
  exact le_antisymm (unique _ _ h.choose_spec hi) (unique _ _ hi h.choose_spec)

/-- A nonzero update provides a positive interval of attainable norms. -/
theorem amplitude_interval (R : SelfUpdateRecorder K m) (hK : 2 ≤ K)
    (ho : IsOpen U) (hne : U.Nonempty)
    (agree : ∀ v ∈ U, R.eval v = resolvedVertex K v v) :
    ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∃ prep : ℝ → resolvedVelocities K,
      ∀ x ∈ Set.Icc a (a + L), prep x ∈ U ∧ ‖R.eval (prep x)‖ = x := by
  obtain ⟨u, hu, nz⟩ := nonzero_update hK ho hne
  let a := ‖resolvedVertex K u u‖
  have ha : 0 < a := norm_pos_iff.mpr nz
  let prep (x : ℝ) := Real.sqrt (x / a) • u
  have cont : Continuous prep :=
    (Real.continuous_sqrt.comp (continuous_id.div_const a)).smul continuous_const
  have mem : prep a ∈ U := by simpa [prep, div_self ha.ne'] using hu
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp (ho.preimage cont) a mem
  refine ⟨a, r/2, ha, by positivity, prep, ?_⟩
  intro x hx
  have ok : prep x ∈ U := sub (show x ∈ Metric.ball a r by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨ok, ?_⟩
  rw [agree _ ok]
  unfold prep
  rw [resolvedVertex_smul_left, resolvedVertex_smul_right, smul_smul,
    Real.mul_self_sqrt (div_nonneg (ha.le.trans hx.1) ha.le), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ha.le.trans hx.1) ha.le)]
  exact div_mul_cancel₀ _ ha.ne'

/-- For a fixed attainable interval, exact feasibility of copying every word
under arbitrary scalar errors strictly below ε. The interval is selected once
for the recorder, before the error budget is specified. -/
theorem robust_supply (P : SpinePremises) :
    let R := (recorded P).1
    ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∀ ε : ℝ, 0 < ε →
      ((∃ (prepare : Word P → resolvedVelocities (cutoff P)) (readout : ℝ → Word P),
        (∀ w, prepare w ∈ (recorded P).2.1) ∧
        (∀ w, ‖R.eval (prepare w)‖ ∈ Set.Icc a (a + L)) ∧
        ∀ w y, |y - ‖R.eval (prepare w)‖| < ε →
          (repack P).marginalStep (readout y, (0 : Word P)) = (w, w)) ↔
        2 * ε * ((2 : ℝ) ^ P.flowChannels - 1) ≤ L) := by
  intro R
  obtain ⟨ho, hn, agree⟩ := (recorded P).2.2
  obtain ⟨a, L, ha, hl, prep, good⟩ := amplitude_interval R (cutoff_ge P) ho hn agree
  refine ⟨a, L, ha, hl, ?_⟩
  intro ε he
  have cast : ((2 ^ P.flowChannels - 1 : ℕ) : ℝ) = (2 : ℝ) ^ P.flowChannels - 1 := by
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [← cast]
  constructor
  · rintro ⟨prepare, readout, _, bounds, copy⟩
    exact packing he (readout := readout) (x := fun w => ‖R.eval (prepare w)‖)
      (fun w y h => congrArg Prod.fst (copy w y h)) bounds
  · intro fits
    let x (w : Word P) := a + 2 * ε * w.val
    have bounds (w : Word P) : x w ∈ Set.Icc a (a + L) := by
      refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_sub_one_of_lt w.isLt))
        (by positivity)).trans fits
    obtain ⟨readout, ok⟩ := grid (N := 2 ^ P.flowChannels) a he
    refine ⟨fun w => prep (x w), readout, fun w => (good _ (bounds w)).1, ?_, ?_⟩
    · intro w
      rw [(good _ (bounds w)).2]
      exact bounds w
    · intro w y h
      rw [(good _ (bounds w)).2] at h
      change (readout y, readout y + 0) = (w, w)
      rw [ok w y h, add_zero]

#print axioms packing
#print axioms grid
#print axioms amplitude_interval
#print axioms robust_supply

end
end SpineFlowSignal
