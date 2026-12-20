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

For a prescribed law, `separated_iff` characterises robust scalar decoding
up to a null set. If the observed signal has connected support,
`no_connected_supply` rules out delivering the uniform source law at positive
margin even for a vector observation. For a continuous state step and velocity
map, `history_components` requires at least one initial support component per
word, even with joint access to any fixed finite history of update vectors.
This counts components of the source distribution's support. It does not
count sectors or fix the number of internal degrees of freedom.

`depth_separation` compares the two receivers with identical vector error
models. For a chosen uniform word and independent uniform radius on (0,1],
a first certified pair succeeds almost surely with positive tolerance.
Every fixed finite window fails this guarantee. The source encodes its
word in a slope before observation begins.

`finite_latch` rounds the input and stores one symbol while waiting. The
first certified pair freezes the memory at the word. The internal state
count is 3 · 2^m + 10 for m bits. This is a sufficient size. The source
dilation is reversible and the receiver update merges distinct states.
`durable_merge` extends the necessity of a merge to every finite stationary
receiver meeting the same permanent memory display guarantee. This argument
uses constant admissible observations near the tips of the constructed rays.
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

theorem word_count (P : SpinePremises) : 1 < 2 ^ P.flowChannels := by
  let R := (recorded P).1
  have lower := self_update_recorder_lower R (recorded P).2.2.1
    (recorded P).2.2.2.1 (recorded P).2.2.2.2
  have hk := cutoff_ge P
  have hpos : 0 < retainedCount (cutoff P) := by
    unfold retainedCount
    have : 0 < cutoff P / 2 := by omega
    positivity
  have hm : 0 < P.flowChannels := by omega
  exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm.ne'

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
  have hw := word_count P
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
    ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∃ prep : ℝ → resolvedVelocities K, Continuous prep ∧
      ∀ x ∈ Set.Icc a (a + L), prep x ∈ U ∧ ‖R.eval (prep x)‖ = x := by
  obtain ⟨u, hu, nz⟩ := nonzero_update hK ho hne
  let a := ‖resolvedVertex K u u‖
  have ha : 0 < a := norm_pos_iff.mpr nz
  let prep (x : ℝ) := Real.sqrt (x / a) • u
  have cont : Continuous prep :=
    (Real.continuous_sqrt.comp (continuous_id.div_const a)).smul continuous_const
  have mem : prep a ∈ U := by simpa [prep, div_self ha.ne'] using hu
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp (ho.preimage cont) a mem
  refine ⟨a, r/2, ha, by positivity, prep, cont, ?_⟩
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
  obtain ⟨a, L, ha, hl, prep, _, good⟩ := amplitude_interval R (cutoff_ge P) ho hn agree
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

/-! ## Sources with a prescribed law

A single decoder must tolerate every error of size strictly below ε for
almost every source state. The null exceptional set is chosen before the
error. No distribution or independence assumption is imposed on the errors.
-/

open MeasureTheory Filter Topology
variable {X W : Type} [MeasurableSpace X] {μ : Measure X}

/-- The exact separation condition on a full-measure set. A set-theoretic
decoder suffices. No regularity is assumed of the labelling function. -/
theorem separated_iff [Nonempty W] (x : X → ℝ) (label : X → W) (ε : ℝ) :
    (∃ readout : ℝ → W, ∀ᵐ i ∂μ, ∀ y, |y - x i| < ε → readout y = label i) ↔
      ∃ S : Set X, (∀ᵐ i ∂μ, i ∈ S) ∧
        ∀ i ∈ S, ∀ j ∈ S, label i ≠ label j → 2 * ε ≤ |x i - x j| := by
  classical
  constructor
  · rintro ⟨readout, ok⟩
    refine ⟨{i | ∀ y, |y - x i| < ε → readout y = label i}, ok, ?_⟩
    intro i hi j hj ne
    by_contra! h
    obtain ⟨l,r⟩ := abs_lt.mp h
    exact ne ((hi ((x i + x j)/2) (abs_lt.mpr (by constructor <;> linarith))).symm.trans
      (hj _ (abs_lt.mpr (by constructor <;> linarith))))
  · rintro ⟨S, full, gap⟩
    let near (y : ℝ) := ∃ i ∈ S, |y - x i| < ε
    refine ⟨fun y => if h : near y then label h.choose else Classical.arbitrary W, ?_⟩
    filter_upwards [full] with i hi
    intro y hy
    have h : near y := ⟨i, hi, hy⟩
    simp only [dite_eq_left h]
    by_contra ne
    have bad := gap _ h.choose_spec.1 i hi ne
    have d := abs_sub_le (x h.choose) y (x i)
    rw [abs_sub_comm (x h.choose) y] at d
    linarith [h.choose_spec.2]

/-- Every neighbourhood of every point in S receives positive source mass,
and the observed signal lies in S almost surely. -/
def FullOn {Y : Type} [PseudoMetricSpace Y] (law : Measure X)
    (signal : X → Y) (S : Set Y) : Prop :=
  (∀ᵐ i ∂law, signal i ∈ S) ∧
    ∀ z ∈ S, ∀ r : ℝ, 0 < r → 0 < law {i | dist (signal i) z < r}

/-- Even an arbitrary decoder becomes locally constant on a fully supported
signal range when its guarantee holds almost surely with positive margin. -/
theorem support_continuous {Y : Type} [PseudoMetricSpace Y] [TopologicalSpace W]
    [DiscreteTopology W] {signal : X → Y} {S : Set Y}
    (full : FullOn μ signal S)
    {label : X → W} {readout : Y → W} {ε : ℝ} (he : 0 < ε)
    (ok : ∀ᵐ i ∂μ, ∀ y, dist y (signal i) < ε → readout y = label i) :
    ContinuousOn readout S := by
  intro z hz
  obtain ⟨i, hi, good⟩ : ∃ i, dist (signal i) z < ε/2 ∧
      ∀ y, dist y (signal i) < ε → readout y = label i := by
    by_contra bad
    apply (full.2 z hz (ε/2) (by positivity)).ne'
    refine measure_mono_null ?_ (ae_iff.mp ok)
    exact fun i h yes => bad ⟨i, h, yes⟩
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := label i)).congr_of_eventuallyEq
  refine Metric.eventually_nhds_iff.mpr ⟨ε/2, by positivity, ?_⟩
  intro y hy
  exact good y ((dist_triangle_right y (signal i) z).trans_lt (by linarith))

theorem connected_constant {Y : Type} [PseudoMetricSpace Y] [TopologicalSpace W]
    [DiscreteTopology W] {signal : X → Y} {S : Set Y}
    (full : FullOn μ signal S) (conn : IsPreconnected S)
    {label : X → W} {readout : Y → W} {ε : ℝ} (he : 0 < ε)
    (ok : ∀ᵐ i ∂μ, ∀ y, dist y (signal i) < ε → readout y = label i) :
    ∀ z ∈ S, ∀ᵐ i ∂μ, label i = readout z := by
  have cont := support_continuous full he ok
  intro z hz
  filter_upwards [full.1, ok] with i hi good
  exact (good _ (by simpa using he : dist (signal i) (signal i) < ε)).symm.trans
    (conn.constant cont hi hz)

/-- Connected support in the observed metric rules out robust delivery of
the compact spine's uniform source law. The observation can be the identity
on the entire update vector, or its scalar norm. -/
theorem no_connected_supply (P : SpinePremises) {Y : Type} [PseudoMetricSpace Y]
    (prepare : X → resolvedVelocities (cutoff P))
    (observe : resolvedVelocities (cutoff P) → Y)
    {S : Set Y} (conn : IsConnected S)
    (full : FullOn μ (fun i => observe ((recorded P).1.eval (prepare i))) S)
    {ε : ℝ} (he : 0 < ε) (label : X → Word P)
    (law : ∀ w : Word P, (μ {i | label i = w}).toReal = (repack P).pA.prob w) :
    ¬ ∃ readout : Y → Word P, ∀ᵐ i ∂μ, ∀ y,
      dist y (observe ((recorded P).1.eval (prepare i))) < ε →
        (repack P).marginalStep (readout y, (0 : Word P)) = (label i, label i) := by
  rintro ⟨readout, copy⟩
  obtain ⟨z, hz⟩ := conn.nonempty
  have fixed : ∀ᵐ i ∂μ, label i = readout z := by
    refine connected_constant full conn.isPreconnected he ?_ z hz
    filter_upwards [copy] with i hi
    exact fun y h => congrArg Prod.fst (hi y h)
  have every (w : Word P) : w = readout z := by
    by_contra ne
    have zero : μ {i | label i = w} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp fixed)
      intro i eq
      exact fun h => ne (Eq.trans (Eq.symm eq) h)
    have pos : 0 < (repack P).pA.prob w := by
      change 0 < (Fintype.card (Word P) : ℝ)⁻¹
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [← law w, zero] at pos
    simp at pos
  have hw := word_count P
  have eq := (every ⟨0, by omega⟩).trans (every ⟨1, hw⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val eq)

#print axioms word_count
#print axioms separated_iff
#print axioms connected_constant
#print axioms no_connected_supply

/-- The actual product recorder is continuous on all resolved velocities.
The agreement set only enters when interpreting its output as the vertex. -/
theorem recorder_continuous (R : SelfUpdateRecorder K m) : Continuous R.eval := by
  exact R.decode.continuous_of_finiteDimensional.comp
    (R.left.continuous_of_finiteDimensional.mul R.right.continuous_of_finiteDimensional)

variable {Z Y : Type} [PseudoMetricSpace Z] [PseudoMetricSpace Y]

theorem FullOn.image {initial : X → Z} {S : Set Z} (full : FullOn μ initial S)
    {f : Z → Y} (hf : Continuous f) : FullOn μ (fun i => f (initial i)) (f '' S) := by
  constructor
  · filter_upwards [full.1] with i hi using Set.mem_image_of_mem f hi
  · rintro _ ⟨z, hz, rfl⟩ r hr
    obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) r hr
    exact (full.2 z hz δ hd).trans_le (measure_mono fun i hi => near hi)

/-- A finite history of the actual recorder. The continuous state step is
supplied separately from the quadratic update that the recorder reports. -/
def history (P : SpinePremises) (n : ℕ) (step : Z → Z)
    (velocity : Z → resolvedVelocities (cutoff P)) (z : Z)
    (t : Fin n) := (recorded P).1.eval (velocity (step^[t.val] z))

theorem history_continuous (P : SpinePremises) (n : ℕ) {step : Z → Z}
    {velocity : Z → resolvedVelocities (cutoff P)}
    (hs : Continuous step) (hv : Continuous velocity) :
    Continuous (history P n step velocity) :=
  continuous_pi fun t =>
    (recorder_continuous _).comp (hv.comp (hs.iterate t.val))

/-- If every word has positive mass, robust recovery from a continuous
observation needs a different connected component of initial support for
each word. Multiple components may still carry the same word. -/
theorem component_bound [TopologicalSpace W] [DiscreteTopology W]
    {initial : X → Z} {S : Set Z} (full : FullOn μ initial S)
    {f : Z → Y} (hf : Continuous f)
    {label : X → W} (mass : ∀ w, 0 < μ {i | label i = w})
    {readout : Y → W} {ε : ℝ} (he : 0 < ε)
    (ok : ∀ᵐ i ∂μ, ∀ y, dist y (f (initial i)) < ε → readout y = label i) :
    ∃ z : W → Z, (∀ w, z w ∈ S) ∧ Function.Injective (fun w => connectedComponentIn S (z w)) := by
  have cont : ContinuousOn (readout ∘ f) S :=
    (support_continuous (full.image hf) he ok).comp hf.continuousOn (Set.mapsTo_image f S)
  have pick (w : W) : ∃ z ∈ S, readout (f z) = w := by
    by_contra bad
    apply (mass w).ne'
    refine measure_mono_null ?_ (ae_iff.mp (full.1.and ok))
    intro i eq
    rintro ⟨hi, good⟩
    exact bad ⟨initial i, hi, (good _ (by simpa using he : dist (f (initial i))
      (f (initial i)) < ε)).trans eq⟩
  choose z hz read using pick
  refine ⟨z, hz, ?_⟩
  intro i j eq
  change connectedComponentIn S (z i) = connectedComponentIn S (z j) at eq
  have hj : z j ∈ connectedComponentIn S (z i) := eq.symm ▸ mem_connectedComponentIn (hz j)
  exact (read i).symm.trans ((isPreconnected_connectedComponentIn.constant
    (cont.mono (connectedComponentIn_subset _ _)) (mem_connectedComponentIn (hz i)) hj).trans
    (read j))

/-- The compact uniform law requires at least 2^flowChannels components in
the initial support, for every fixed finite observation horizon. The receiver
may use all samples jointly and need not be continuous. -/
theorem history_components (P : SpinePremises) (n : ℕ)
    {step : Z → Z} {velocity : Z → resolvedVelocities (cutoff P)}
    (hs : Continuous step) (hv : Continuous velocity)
    {initial : X → Z} {S : Set Z} (full : FullOn μ initial S)
    {label : X → Word P}
    (law : ∀ w : Word P, (μ {i | label i = w}).toReal = (repack P).pA.prob w)
    {readout : (Fin n → resolvedVelocities (cutoff P)) → Word P}
    {ε : ℝ} (he : 0 < ε)
    (copy : ∀ᵐ i ∂μ, ∀ y, (∀ t, dist (y t) (history P n step velocity (initial i) t) < ε) →
      (repack P).marginalStep (readout y, (0 : Word P)) = (label i, label i)) :
    ∃ z : Word P → Z, (∀ w, z w ∈ S) ∧
      Function.Injective (fun w => connectedComponentIn S (z w)) := by
  refine component_bound full (history_continuous P n hs hv) (label := label)
    ?_ (readout := readout) he ?_
  · intro w
    have pos : 0 < (μ {i | label i = w}).toReal := by
      rw [law w]
      change 0 < (Fintype.card (Word P) : ℝ)⁻¹
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    exact ENNReal.toReal_pos_iff.mp pos |>.1
  · filter_upwards [copy] with i hi
    exact fun y h => congrArg Prod.fst (hi y ((dist_pi_lt_iff he).mp h))

#print axioms support_continuous
#print axioms recorder_continuous
#print axioms FullOn.image
#print axioms history_continuous
#print axioms component_bound
#print axioms history_components

/-- A source fully supported on the closure of a single continuous orbit
cannot meet the robust finite-history contract. This does not assume that
the orbit advances by the supplied discrete step. -/
theorem orbit_obstruction (P : SpinePremises) (n : ℕ)
    {step : Z → Z} {velocity : Z → resolvedVelocities (cutoff P)}
    (hs : Continuous step) (hv : Continuous velocity)
    {initial : X → Z} {orbit : ℝ → Z} (hc : Continuous orbit)
    (full : FullOn μ initial (closure (Set.range orbit)))
    {label : X → Word P}
    (law : ∀ w : Word P, (μ {i | label i = w}).toReal = (repack P).pA.prob w)
    {ε : ℝ} (he : 0 < ε) :
    ¬ ∃ readout : (Fin n → resolvedVelocities (cutoff P)) → Word P,
      ∀ᵐ i ∂μ, ∀ y, (∀ t, dist (y t) (history P n step velocity (initial i) t) < ε) →
        (repack P).marginalStep (readout y, (0 : Word P)) = (label i, label i) := by
  rintro ⟨readout, ok⟩
  obtain ⟨z, hz, inj⟩ := history_components P n hs hv full law (readout := readout) he ok
  have conn := (isPreconnected_range hc).closure
  have same (w : Word P) : connectedComponentIn (closure (Set.range orbit)) (z w) =
      closure (Set.range orbit) :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (conn.subset_connectedComponentIn (hz w) (Set.Subset.rfl))
  have hw := word_count P
  have eq := inj ((same ⟨0, by omega⟩).trans (same ⟨1, hw⟩).symm)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

#print axioms orbit_obstruction

/-! ## A reversible source with variable decision depth

Encode the word in the slope of a ray. All rays meet at the origin.
Dilation doubles both coordinates. The observed displacement from baseline
grows linearly until the first coordinate reaches one, then stays at the
slope. The receiver can certify saturation from two noisy samples.
The slope is supplied initially. This example does not produce a word
from an unlabelled initial state.
-/

def dilation : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (2 * p.1, 2 * p.2)
  invFun p := (p.1 / 2, p.2 / 2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def ray (b r : ℝ) : ℝ × ℝ := (r, r * b)

theorem advance (b r : ℝ) (t : ℕ) :
    dilation^[t] (ray b r) = ray b (2 ^ t * r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    change (2 * (2 ^ t * r), 2 * (2 ^ t * r * b)) = _
    unfold ray
    ext <;> simp only [pow_succ] <;> ring

def level (p : ℝ × ℝ) := p.2 / max 1 p.1

theorem level_ray (b r : ℝ) : level (ray b r) = min r 1 * b := by
  change r * b / max 1 r = _
  rcases le_total r 1 with h | h
  · rw [max_eq_left h, min_eq_left h, div_one]
  · rw [max_eq_right h, min_eq_right h, one_mul]
    exact mul_div_cancel_left₀ b (by linarith : r ≠ 0)

def fires (a ε : ℝ) (y : ℕ → ℝ) (t : ℕ) :=
  3 * ε < 2 * (y t - a) - (y (t+1) - a)

/-- Pair index t consumes t + 2 samples, starting at sample zero. -/
def Deadline (r : ℝ) (t : ℕ) : Prop :=
  1 ≤ 2 ^ (t+1) * r ∧ ∀ n < t, 2 ^ n * r < 7/8

/-- The first certified pair is finite. Every certified pair ends on the
plateau, even with arbitrary error strictly below ε at each sample. -/
theorem plateau {a ε b r : ℝ} (he : 0 < ε) (hb : 8 * ε ≤ b) (hr : 0 < r)
    {y : ℕ → ℝ}
    (noise : ∀ t, |y t - (a + min (2 ^ t * r) 1 * b)| < ε) :
    ∃ t, fires a ε y t ∧ (∀ s < t, ¬ fires a ε y s) ∧
      Deadline r t ∧ |y (t+1) - (a + b)| < ε := by
  classical
  have stop : ∃ t, fires a ε y t := by
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
    have h := (div_lt_iff₀ hr).mp ht
    have h' : 1 ≤ 2 ^ (t+1) * r := by rw [pow_succ]; linarith
    have l := noise t
    have u := noise (t+1)
    rw [min_eq_right h.le, one_mul] at l
    rw [min_eq_right h', one_mul] at u
    exact ⟨t, by unfold fires; linarith [(abs_lt.mp l).1, (abs_lt.mp u).2]⟩
  let t := Nat.find stop
  have hit : fires a ε y t := Nat.find_spec stop
  refine ⟨t, hit, fun s hs => Nat.find_min stop hs, ?_⟩
  have l := noise t
  have u := noise (t+1)
  have sat : 1 ≤ 2 ^ (t+1) * r := by
    by_contra! h
    rw [pow_succ] at h
    rw [min_eq_left (by linarith : 2 ^ t * r ≤ 1)] at l
    rw [pow_succ, min_eq_left h.le] at u
    unfold fires at hit
    linarith [(abs_lt.mp l).2, (abs_lt.mp u).1]
  rw [min_eq_right sat, one_mul] at u
  refine ⟨⟨sat, ?_⟩,u⟩
  intro n hn
  by_contra! h
  apply Nat.find_min stop hn
  have lo := (abs_lt.mp (noise n)).1
  have hi := (abs_lt.mp (noise (n+1))).2
  rw [min_eq_right (by rw [pow_succ]; linarith : 1 ≤ 2 ^ (n+1) * r), one_mul] at hi
  have hmin : (7:ℝ)/8 ≤ min (2 ^ n * r) 1 := le_min h (by norm_num)
  unfold fires
  nlinarith [mul_le_mul_of_nonneg_right hmin (by linarith : 0 ≤ b)]

def fan {I : Type} (b : I → ℝ) := ⋃ i, ray (b i) '' Set.Icc (0 : ℝ) 1

theorem fan_connected {I : Type} [Nonempty I] (b : I → ℝ) : IsConnected (fan b) := by
  have zero (i : I) : (0 : ℝ × ℝ) ∈ ray (b i) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, by simp, by simp [ray]⟩
  refine ⟨⟨0, Set.mem_iUnion.mpr ⟨Classical.arbitrary I, zero _⟩⟩,
    isPreconnected_iUnion ⟨0, Set.mem_iInter.mpr zero⟩ ?_⟩
  exact fun i => isPreconnected_Icc.image _ (by unfold ray; fun_prop)

theorem delay (n : ℕ) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℕ, 1 ≤ 2 ^ (t+1) * r → n < t := by
  refine ⟨1 / 2 ^ (n + 2), ⟨by positivity, one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)⟩, ?_⟩
  intro t h
  by_contra! ht
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul] at h
  exact (not_lt_of_ge h) (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- At each slope the supplied velocity stays fixed past unit radius. -/
def FlatTips {I V : Type} (b : I → ℝ) (v : ℝ × ℝ → V) :=
  ∀ w r, 1 ≤ r → v (ray (b w) r) = v (ray (b w) 1)

theorem adaptive_supply (P : SpinePremises) :
    ∃ (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (readout : ℝ → Word P), 0 < ε ∧ Continuous v ∧ IsConnected (fan b) ∧ FlatTips b v ∧
      ∀ w r, 0 < r →
        (∀ t : ℕ, v (dilation^[t] (ray (b w) r)) ∈ (recorded P).2.1 ∧
          ‖(recorded P).1.eval (v (dilation^[t] (ray (b w) r)))‖ ∈
            Set.Icc a (a + ε * ((8 + 2 * 2 ^ P.flowChannels : ℕ) : ℝ))) ∧
        ∀ y : ℕ → ℝ, (∀ t, |y t - ‖(recorded P).1.eval
          (v (dilation^[t] (ray (b w) r)))‖| < ε) →
        ∃ t, fires a ε y t ∧ (∀ s < t, ¬ fires a ε y s) ∧
          Deadline r t ∧
          (repack P).marginalStep (readout (y (t+1)), (0 : Word P)) = (w,w) := by
  obtain ⟨ho, hn, agree⟩ := (recorded P).2.2
  obtain ⟨a,L,_,hl,prep,cont,good⟩ :=
    amplitude_interval (recorded P).1 (cutoff_ge P) ho hn agree
  let N := 2 ^ P.flowChannels
  let ε := L / (8 + 2 * (N : ℝ))
  have he : 0 < ε := by unfold ε; positivity
  let b (w : Word P) := 8 * ε + 2 * ε * w.val
  have lower (w) : 8 * ε ≤ b w := le_add_of_nonneg_right (by positivity)
  have upper (w) : b w ≤ L := by
    have d : ε * (8 + 2 * (N : ℝ)) = L := div_mul_cancel₀ _ (by positivity)
    have h : (w.val : ℝ) < N := by exact_mod_cast w.isLt
    unfold b
    nlinarith
  let v (p : ℝ × ℝ) := prep (a + level p)
  have cv : Continuous v := by
    have cl : Continuous level := continuous_snd.div ((continuous_const (y := (1:ℝ))).max continuous_fst)
      (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact cont.comp (continuous_const.add cl)
  obtain ⟨readout, ok⟩ := grid (N := 2 ^ P.flowChannels) (a + 8 * ε) he
  refine ⟨a, ε, b, v, readout, he, cv, fan_connected b, ?_, ?_⟩
  · intro w r h
    unfold v
    rw [level_ray, level_ray, min_eq_right h, min_self]
  intro w r hr
  have valid (t : ℕ) : a + min (2 ^ t * r) 1 * b w ∈ Set.Icc a (a + L) := by
    have bp := (by positivity : 0 < 8 * ε).le.trans (lower w)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) bp),
      add_le_add_right ((mul_le_of_le_one_left bp (min_le_right _ _)).trans (upper w)) a⟩
  constructor
  · intro t
    unfold v
    rw [advance, level_ray]
    refine ⟨(good _ (valid t)).1, ?_⟩
    have d : ε * ((8 + 2 * 2 ^ P.flowChannels : ℕ) : ℝ) = L := by
      push_cast
      unfold ε N
      push_cast
      exact div_mul_cancel₀ _ (by positivity)
    rw [d, (good _ (valid t)).2]
    exact valid t
  intro y noise
  have measure (t : ℕ) : |y t - (a + min (2 ^ t * r) 1 * b w)| < ε := by
    have h := noise t
    unfold v at h
    rw [advance, level_ray, (good _ (valid t)).2] at h
    exact h
  obtain ⟨t,hit,first,sat,close⟩ := plateau he (lower w) hr measure
  refine ⟨t,hit,first,sat,?_⟩
  change (readout (y (t+1)), readout (y (t+1)) + 0) = (w,w)
  unfold b at close
  rw [← add_assoc] at close
  rw [ok w _ close, add_zero]

#print axioms dilation
#print axioms advance
#print axioms level_ray
#print axioms fires
#print axioms plateau
#print axioms fan_connected
#print axioms delay
#print axioms adaptive_supply

/-! ## The same probability law for both receivers

Choose the word uniformly, independently of a radius uniform on (0,1].
The common origin is a support point of zero probability.
-/

open scoped ENNReal

def source (P : SpinePremises) : Measure (Word P × ℝ) :=
  (Fintype.card (Word P) : ℝ≥0∞)⁻¹ •
    Measure.count.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))

theorem rectangle (P : SpinePremises) (s : Set (Word P)) (t : Set ℝ) :
    source P (s ×ˢ t) = (Fintype.card (Word P) : ℝ≥0∞)⁻¹ *
      (Measure.count s * (volume.restrict (Set.Ioc (0 : ℝ) 1)) t) := by
  rw [source, smul_apply, Measure.prod_prod, smul_eq_mul]

instance source_probability (P : SpinePremises) : IsProbabilityMeasure (source P) where
  measure_univ := by
    rw [← Set.univ_prod_univ, rectangle, Measure.restrict_apply_univ, Real.volume_Ioc,
      Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel
      (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Word P) : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)

theorem radius_ae (P : SpinePremises) :
    ∀ᵐ i ∂source P, i.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff]
  rw [show {a : Word P × ℝ | a.2 ∉ Set.Ioc (0 : ℝ) 1} = Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ by ext; simp]
  rw [rectangle, Measure.restrict_apply measurableSet_Ioc.compl]
  simp

theorem word_law (P : SpinePremises) (w : Word P) :
    (source P {i | i.1 = w}).toReal = (repack P).pA.prob w := by
  have eq : {i : Word P × ℝ | i.1 = w} = {w} ×ˢ Set.univ := by ext; simp
  rw [eq, rectangle, Measure.count_singleton, Measure.restrict_apply_univ, Real.volume_Ioc]
  change _ = (Fintype.card (Word P) : ℝ)⁻¹
  simp

def initialRay {P : SpinePremises} (b : Word P → ℝ) (i : Word P × ℝ) :=
  ray (b i.1) i.2

theorem fan_full (P : SpinePremises) (b : Word P → ℝ) :
    FullOn (source P) (initialRay (P := P) b) (fan b) := by
  constructor
  · filter_upwards [radius_ae P] with i hi
    exact Set.mem_iUnion.mpr ⟨i.1, i.2, ⟨hi.1.le,hi.2⟩, rfl⟩
  intro z hz ε he
  obtain ⟨w,r,hr,rfl⟩ := Set.mem_iUnion.mp hz
  have cont : Continuous (ray (b w)) := by unfold ray; fun_prop
  obtain ⟨δ,hd,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := r)) ε he
  let l := max 0 (r - δ/2)
  let u := min 1 (r + δ/2)
  have span : l < u := by
    unfold l u
    exact max_lt (lt_min zero_lt_one (by linarith [hr.1]))
      (lt_min (by linarith [hr.2]) (by linarith))
  have sub : Set.Ioc l u ⊆ Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
  refine lt_of_lt_of_le ?_ (measure_mono (s := {w} ×ˢ Set.Ioc l u) ?_)
  · rw [rectangle, Measure.count_singleton, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left sub, Real.volume_Ioc, one_mul]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr span)).ne'
  · rintro ⟨j,x⟩ ⟨hj,hx⟩
    change j = w at hj
    subst j
    apply near (x := x)
    rw [Real.dist_eq, abs_lt]
    have h1 := (le_max_right 0 (r - δ/2)).trans_lt hx.1
    have h2 := hx.2.trans (min_le_right 1 (r + δ/2))
    constructor <;> linarith

/-- A fixed window fails even with all vector components and an arbitrary
joint decoder. The finite window length and the positive tolerance can
both be chosen after seeing the source and velocity map. -/
theorem fixed_fails (P : SpinePremises) (b : Word P → ℝ)
    {v : ℝ × ℝ → resolvedVelocities (cutoff P)} (cv : Continuous v)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ¬ ∃ decode : (Fin n → resolvedVelocities (cutoff P)) → Word P,
      ∀ᵐ i ∂source P, ∀ y, (∀ t, dist (y t)
        (history P n dilation v (initialRay (P := P) b i) t) < δ) →
        (repack P).marginalStep (decode y, (0 : Word P)) = (i.1,i.1) := by
  rintro ⟨decode, ok⟩
  obtain ⟨z,hz,inj⟩ := history_components P n dilation.continuous cv (fan_full P b)
    (label := Prod.fst) (word_law P) (readout := decode) hd ok
  have same (w : Word P) : connectedComponentIn (fan b) (z w) = fan b :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      ((fan_connected b).isPreconnected.subset_connectedComponentIn (hz w) Set.Subset.rfl)
  have hw := word_count P
  have eq := inj ((same ⟨0, by omega⟩).trans (same ⟨1, hw⟩).symm)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

/-- Same initial law, dynamics, velocity map, recorder and target words.
The first certified pair works almost surely under all allowed vector errors
by taking norms. No fixed window works almost surely under all vector errors
of any positive radius. -/
theorem depth_separation (P : SpinePremises) :
    ∃ (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (readout : ℝ → Word P), 0 < ε ∧ Continuous v ∧
      (∀ᵐ i ∂source P, ∀ y : ℕ → resolvedVelocities (cutoff P),
        (∀ t, dist (y t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < ε) →
        ∃ t, fires a ε (fun s => ‖y s‖) t ∧
          (∀ s < t, ¬ fires a ε (fun j => ‖y j‖) s) ∧
          Deadline i.2 t ∧
          (repack P).marginalStep (readout ‖y (t+1)‖, (0 : Word P)) = (i.1,i.1)) ∧
      ∀ (n : ℕ) (δ : ℝ), 0 < δ →
        ¬ ∃ decode : (Fin n → resolvedVelocities (cutoff P)) → Word P,
          ∀ᵐ i ∂source P, ∀ y, (∀ t, dist (y t)
            (history P n dilation v (initialRay (P := P) b i) t) < δ) →
            (repack P).marginalStep (decode y, (0 : Word P)) = (i.1,i.1) := by
  obtain ⟨a,ε,b,v,readout,he,cv,_,_,ok⟩ := adaptive_supply P
  refine ⟨a,ε,b,v,readout,he,cv,?_,fun n _ hd => fixed_fails P b cv n hd⟩
  filter_upwards [radius_ae P] with i hi
  intro y noise
  obtain ⟨t,hit,first,time,copied⟩ := (ok i.1 i.2 hi.1).2 (fun s => ‖y s‖)
    (fun s => (abs_norm_sub_norm_le _ _).trans_lt (by rw [← dist_eq_norm]; exact noise s))
  exact ⟨t,hit,first,time,copied⟩

#print axioms rectangle
#print axioms source_probability
#print axioms radius_ae
#print axioms word_law
#print axioms fan_full
#print axioms fixed_fails
#print axioms depth_separation
theorem radius_mass (P : SpinePremises) {x : ℝ} (hx : x ≤ 1) :
    source P (Set.univ ×ˢ Set.Ioo 0 x) = ENNReal.ofReal x := by
  have sub : Set.Ioo 0 x ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h => ⟨h.1,h.2.le.trans hx⟩
  rw [rectangle, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left sub,
    Real.volume_Ioo, sub_zero, Measure.count_univ, ENat.card_eq_coe_fintype_card, ← mul_assoc]
  have cancel := ENNReal.inv_mul_cancel
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Word P) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)
  simpa using congrArg (fun q : ℝ≥0∞ => q * ENNReal.ofReal x) cancel

theorem deadline_tail (P : SpinePremises) {T : Word P × ℝ → ℕ}
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) (n : ℕ) :
    ENNReal.ofReal (1/2 * (1/2)^n) ≤ source P {i | n < T i} ∧
    source P {i | n < T i} ≤ ENNReal.ofReal (7/8 * (1/2)^n) := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← radius_mass P (show (1:ℝ)/2 * (1/2)^n ≤ 1 by linarith),
      ← radius_mass P (show (7:ℝ)/8 * (1/2)^n ≤ 1 by linarith)]
  constructor
  · apply measure_mono_ae
    filter_upwards [time] with i hi
    intro mem
    have r := mem.2.2
    rw [one_div_pow, ← div_eq_mul_one_div, lt_div_iff₀ (by positivity)] at r
    change n < T i
    by_contra! late
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ late)
    have g := hi.1.trans (mul_le_mul_of_nonneg_right pow mem.2.1.le)
    rw [pow_succ] at g
    linarith
  · apply measure_mono_ae
    filter_upwards [time, radius_ae P] with i hi hr
    intro late
    refine ⟨Set.mem_univ _, hr.1, ?_⟩
    rw [one_div_pow, ← div_eq_mul_one_div, lt_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact hi.2 n late

theorem sample_mean (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T) :
    (∫⁻ i, ((T i + 2 : ℕ) : ℝ≥0∞) ∂source P) =
      (∑' n : ℕ, source P {i | n < T i}) + 2 := by
  let f (n : ℕ) := {i | n < T i}.indicator (1 : Word P × ℝ → ℝ≥0∞)
  have sets (n : ℕ) : MeasurableSet {i | n < T i} :=
    measurableSet_lt measurable_const hm
  have count (i) : (T i : ℝ≥0∞) = ∑' n, f n i := by
    rw [tsum_eq_sum (s := Finset.range (T i)) (fun n hn => by
      exact Set.indicator_of_notMem (show i ∉ {i | n < T i} from
        fun h => hn (Finset.mem_range.mpr h)) _)]
    calc
      _ = ∑ _n ∈ Finset.range (T i), (1 : ℝ≥0∞) := by simp
      _ = _ := Finset.sum_congr rfl fun n hn =>
        (Set.indicator_of_mem (show i ∈ {i | n < T i} from Finset.mem_range.mp hn) (1 : Word P × ℝ → ℝ≥0∞)).symm
  simp only [Nat.cast_add, Nat.cast_ofNat, count]
  rw [lintegral_add_right _ measurable_const, lintegral_tsum (f := f)
    (fun n => (measurable_const.indicator (sets n)).aemeasurable)]
  have integral (n) : (∫⁻ i, f n i ∂source P) = source P {i | n < T i} := lintegral_indicator_one (sets n)
  simp [integral]

theorem geometric_mass {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, ENNReal.ofReal (c * (1/2)^n)) = ENNReal.ofReal (2*c) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hc (by positivity)) (h.mul_left c),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  ring

/-- Uniform in the word count, for any measurable first firing index
satisfying the bounds proved in depth_separation. The first pair costs two
samples and each additional pair reuses its predecessor's last sample. -/
theorem expected_samples (P : SpinePremises) {T : Word P × ℝ → ℕ} (hm : Measurable T)
    (time : ∀ᵐ i ∂source P, Deadline i.2 (T i)) :
    (∫⁻ i, ((T i + 2 : ℕ) : ℝ≥0∞) ∂source P) ∈
      Set.Icc (ENNReal.ofReal 3) (ENNReal.ofReal (15/4)) := by
  rw [sample_mean P hm]
  have low := tsum_le_tsum (fun n => (deadline_tail P time n).1)
  have high := tsum_le_tsum (fun n => (deadline_tail P time n).2)
  rw [geometric_mass (by norm_num)] at low high
  constructor
  · refine le_trans ?_ (add_le_add_left low 2)
    norm_num
  · refine le_trans (add_le_add_left high 2) ?_
    rw [show (15:ℝ)/4 = 2 * (7/8) + 2 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- For any admissible observation stream with measurable sample norms, the
actual first trigger is measurable up to a null set. Assign zero on the
exceptional streams that never trigger. No noise independence is needed. -/
theorem adaptive_mean (P : SpinePremises) :
    ∃ (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (readout : ℝ → Word P), 0 < ε ∧ Continuous v ∧
      ∀ y : Word P × ℝ → ℕ → resolvedVelocities (cutoff P),
        (∀ t, Measurable fun i => ‖y i t‖) →
        (∀ᵐ i ∂source P, ∀ t, dist (y i t) ((recorded P).1.eval
          (v (dilation^[t] (initialRay (P := P) b i)))) < ε) →
        ∃ T : Word P × ℝ → ℕ, Measurable T ∧
          (∀ᵐ i ∂source P, fires a ε (fun s => ‖y i s‖) (T i) ∧
            (∀ s < T i, ¬ fires a ε (fun j => ‖y i j‖) s) ∧
            Deadline i.2 (T i) ∧
            (repack P).marginalStep (readout ‖y i (T i + 1)‖, (0 : Word P)) = (i.1,i.1)) ∧
          (∫⁻ i, ((T i + 2 : ℕ) : ℝ≥0∞) ∂source P) ∈
            Set.Icc (ENNReal.ofReal 3) (ENNReal.ofReal (15/4)) := by
  classical
  obtain ⟨a,ε,b,v,readout,he,cv,works,_⟩ := depth_separation P
  refine ⟨a,ε,b,v,readout,he,cv,?_⟩
  intro y hm noise
  let hit (i : Word P × ℝ) := fires a ε (fun s => ‖y i s‖)
  have measurableHit (n) : MeasurableSet {i | hit i n} :=
    measurableSet_lt measurable_const
      ((measurable_const.mul ((hm n).sub measurable_const)).sub ((hm (n+1)).sub measurable_const))
  let p (i : Word P × ℝ) (n : ℕ) := hit i n ∨ ¬ ∃ k, hit i k
  have total (i) : ∃ n, p i n := by
    by_cases h : ∃ k, hit i k
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr h⟩
  let T (i) := Nat.find (total i)
  have mt : Measurable T := by
    apply measurable_find total
    intro k
    rw [show {x | p x k} = {i | hit i k} ∪ (⋃ n, {i | hit i n})ᶜ by ext; simp [p]]
    exact (measurableHit k).union (MeasurableSet.iUnion measurableHit).compl
  have result : ∀ᵐ i ∂source P, hit i (T i) ∧ (∀ s < T i, ¬ hit i s) ∧
      Deadline i.2 (T i) ∧
      (repack P).marginalStep (readout ‖y i (T i + 1)‖, (0 : Word P)) = (i.1,i.1) := by
    filter_upwards [works,noise] with i ok hi
    obtain ⟨t,h,first,rest⟩ := ok (y i) hi
    have eq : T i = t := by
      refine le_antisymm (Nat.find_min' (total i) (Or.inl h)) (le_of_not_gt ?_)
      intro lt
      rcases Nat.find_spec (total i) with yes | no
      · exact first _ lt yes
      · exact no ⟨t,h⟩
    rw [eq]
    exact ⟨h,first,rest⟩
  exact ⟨T,mt,result,expected_samples P mt (result.mono fun _ h => h.2.2.1)⟩

#print axioms radius_mass
#print axioms deadline_tail
#print axioms sample_mean
#print axioms geometric_mass
#print axioms expected_samples
#print axioms adaptive_mean
/-! ## Finite memory and a stable terminal record

Round one measurement to a finite alphabet. While waiting, store only the
last symbol. On certification replace it with the decoded word and freeze.
This specifies a logical update. It does not implement a reversible latch.
-/

def symbol (N : ℕ) (a ε y : ℝ) : Fin (N+1) :=
  ⟨min ⌊(y-a)/ε + 1/2⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def value {N : ℕ} (a ε : ℝ) (i : Fin (N+1)) := a + ε * i.val

theorem rounding {N : ℕ} {a ε x y : ℝ} (he : 0 < ε)
    (hx : x ∈ Set.Icc a (a + ε * N)) (hy : |y-x| < ε/2) :
    |value a ε (symbol N a ε y) - x| < ε := by
  obtain ⟨l,u⟩ := abs_lt.mp hy
  let z := (y-a)/ε + 1/2
  have pos : 0 ≤ z := by
    have h : -(1/2 : ℝ) < (y-a)/ε := (lt_div_iff₀ he).mpr (by linarith [hx.1])
    unfold z
    linarith
  have bound : z < (N : ℝ) + 1 := by
    have h : (y-a)/ε < (N : ℝ) + 1/2 := (div_lt_iff₀ he).mpr (by linarith [hx.2])
    unfold z
    linarith
  have le : ⌊z⌋₊ ≤ N := Nat.le_of_lt_succ ((Nat.floor_lt pos).mpr (by push_cast; exact bound))
  have hi := Nat.floor_le pos
  have lo := Nat.lt_floor_add_one z
  have low : (⌊z⌋₊ : ℝ) - 1/2 ≤ (y-a)/ε := by change _ ≤ (y-a)/ε + 1/2 at hi; linarith
  have high : (y-a)/ε < (⌊z⌋₊ : ℝ) + 1/2 := by change (y-a)/ε + 1/2 < _ at lo; linarith
  change |a + ε * ((min ⌊z⌋₊ N : ℕ) : ℝ) - x| < ε
  rw [min_eq_left le, abs_lt]
  constructor <;> linarith [(le_div_iff₀ he).mp low, (div_lt_iff₀ he).mp high]

abbrev Memory (N : ℕ) (W : Type) := Option (Fin (N+1)) ⊕ W

def latch {N : ℕ} (a ε : ℝ) (decode : ℝ → W) (s : Memory N W)
    (j : Fin (N+1)) : Memory N W :=
  match s with
  | .inl none => .inl (some j)
  | .inl (some i) =>
    if 3 * ε < 2 * (value a ε i - a) - (value a ε j - a)
    then .inr (decode (value a ε j)) else .inl (some j)
  | .inr w => .inr w

def runLatch {N : ℕ} (a ε : ℝ) (decode : ℝ → W) (stream : ℕ → Fin (N+1)) :
    ℕ → Memory N W
  | 0 => .inl none
  | n+1 => latch a ε decode (runLatch a ε decode stream n) (stream n)

theorem latch_stable {N : ℕ} (a ε : ℝ) (decode : ℝ → W) (stream : ℕ → Fin (N+1))
    (t : ℕ) (hit : fires a ε (value a ε ∘ stream) t)
    (first : ∀ s < t, ¬ fires a ε (value a ε ∘ stream) s) :
    (∀ n ≤ t, runLatch a ε decode stream (n+1) = .inl (some (stream n))) ∧
    ∀ k, runLatch a ε decode stream (t+2+k) = .inr (decode (value a ε (stream (t+1)))) := by
  have wait (n : ℕ) (h : n ≤ t) :
      runLatch a ε decode stream (n+1) = .inl (some (stream n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runLatch, ih (by omega)]
      exact ite_eq_right (first n h)
  refine ⟨wait, ?_⟩
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero, runLatch, wait t le_rfl]
    exact ite_eq_left hit
  | succ k ih => rw [Nat.add_succ, runLatch, ih]; rfl

/-- For any incoming symbol the empty memory and previous symbol zero
merge. This tests the whole state map, with no reachability assumption. -/
theorem latch_merges {N : ℕ} (a : ℝ) {ε : ℝ} (he : 0 < ε) (decode : ℝ → W)
    (j : Fin (N+1)) : ¬ Function.Injective (fun s => latch a ε decode s j) := by
  intro inj
  have no : ¬ 3 * ε < 2 * (value a ε (0 : Fin (N+1)) - a) - (value a ε j - a) := by
    simp only [value, Fin.val_zero, Nat.cast_zero]
    have h : 0 ≤ ε * (j.val : ℝ) := by positivity
    linarith
  have eq : latch a ε decode (.inl (some 0)) j = latch a ε decode (.inl none) j :=
    ite_eq_right no
  have := inj eq
  cases this

/-- The state just before a successful write and the absorbing state both
occur along the run. The triggering symbol sends both to the same word. -/
theorem latch_write_merge {N : ℕ} (a ε : ℝ) (decode : ℝ → W)
    (stream : ℕ → Fin (N+1)) (t : ℕ) (w : W)
    (wait : runLatch a ε decode stream (t+1) = .inl (some (stream t)))
    (done : runLatch a ε decode stream (t+2) = .inr w) :
    let before := runLatch a ε decode stream (t+1)
    let after := runLatch a ε decode stream (t+2)
    before ≠ after ∧ ∀ j, latch a ε decode after j =
      latch a ε decode before (stream (t+1)) := by
  constructor
  · rw [wait, done]
    simp
  · intro j
    change latch a ε decode (runLatch a ε decode stream (t+2)) j =
      runLatch a ε decode stream (t+2)
    rw [done]
    rfl

abbrev levels (P : SpinePremises) := 8 + 2 * 2 ^ P.flowChannels

theorem latch_size (P : SpinePremises) :
    Fintype.card (Memory (levels P) (Word P)) = 3 * 2 ^ P.flowChannels + 10 := by
  simp [Memory, Word, levels]
  omega

/-- Twice the rounding allowance covers both the input error and rounding.
Every positive-radius trajectory reaches the same terminal word for all
allowed perturbations, with no counter or time field in memory. -/
theorem finite_latch (P : SpinePremises) :
    ∃ (a ε : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (decode : ℝ → Word P), 0 < ε ∧ Continuous v ∧
      FullOn (source P) (initialRay (P := P) b) (fan b) ∧ IsConnected (fan b) ∧ FlatTips b v ∧
      ∀ w r, 0 < r → ∀ y : ℕ → resolvedVelocities (cutoff P),
        (∀ t, dist (y t) ((recorded P).1.eval (v (dilation^[t] (ray (b w) r)))) < ε/2) →
        let stream := fun t => symbol (levels P) a ε ‖y t‖
        ∃ t, Deadline r t ∧
          (∀ n ≤ t, runLatch a ε decode stream (n+1) = .inl (some (stream n))) ∧
          ∀ k, runLatch a ε decode stream (t+2+k) = .inr w := by
  obtain ⟨a,ε,b,v,decode,he,cv,conn,flat,works⟩ := adaptive_supply P
  refine ⟨a,ε,b,v,decode,he,cv,fan_full P b,conn,flat,?_⟩
  intro w r hr y noise stream
  obtain ⟨bounds,certify⟩ := works w r hr
  have rounded (t : ℕ) :
      |(value a ε ∘ stream) t - ‖(recorded P).1.eval (v (dilation^[t] (ray (b w) r)))‖| < ε :=
    rounding he (bounds t).2 ((abs_norm_sub_norm_le _ _).trans_lt
      (by rw [← dist_eq_norm]; exact noise t))
  obtain ⟨t,hit,first,time,written⟩ := certify _ rounded
  obtain ⟨waiting,stable⟩ := latch_stable a ε decode stream t hit first
  have eq : decode (value a ε (stream (t+1))) = w := congrArg Prod.fst written
  rw [eq] at stable
  exact ⟨t,time,waiting,stable⟩

#print axioms rounding
#print axioms latch_stable
#print axioms latch_merges
#print axioms latch_write_merge
#print axioms latch_size
#print axioms finite_latch
/-! ## Necessity of a merge for permanent display

A finite receiver uses a fixed update rule and a display of memory alone.
Repeatedly feeding the tip reading of one ray is admissible on a set of
positive probability, at every strictly positive tolerance. Even injectivity
restricted to states reached from the seed on this constant stream forces
the initial display to recur arbitrarily late.
-/

theorem returns_late {M : Type} [Finite M] (f : M → M) (seed : M)
    (inj : Set.InjOn f (Set.range fun n : ℕ => f^[n] seed)) (N : ℕ) :
    ∃ n ≥ N, f^[n] seed = seed := by
  have cancel (k d : ℕ) (h : f^[k+d] seed = f^[k] seed) : f^[d] seed = seed := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih (inj ⟨k+d,rfl⟩ ⟨k,rfl⟩ h)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => f^[n * (N+1)] seed)
  have later (a b : ℕ) (lt : a < b)
      (same : f^[a*(N+1)] seed = f^[b*(N+1)] seed) :
      ∃ n ≥ N, f^[n] seed = seed := by
    have le := Nat.mul_le_mul_right (N+1) lt
    rw [Nat.succ_mul] at le
    refine ⟨b*(N+1) - a*(N+1), by omega, cancel (a*(N+1)) _ ?_⟩
    rw [Nat.add_sub_of_le (by omega)]
    exact same.symm
  exact (lt_or_gt_of_ne ne).elim (fun h => later i j h eq) (fun h => later j i h eq.symm)

def states {M A : Type} (step : A → M → M) (seed : M) (input : ℕ → A) : ℕ → M
  | 0 => seed
  | n+1 => step (input n) (states step seed input n)

theorem constant_states {M A : Type} (step : A → M → M) (seed : M) (x : A) (n : ℕ) :
    states step seed (fun _ => x) n = (step x)^[n] seed := by
  induction n with
  | zero => rfl
  | succ n ih => rw [states, ih, Function.iterate_succ_apply']

theorem near_tip (P : SpinePremises) {b : Word P → ℝ}
    {v : ℝ × ℝ → resolvedVelocities (cutoff P)} (cv : Continuous v) (flat : FlatTips b v)
    {δ : ℝ} (hd : 0 < δ) (w : Word P) :
    0 < source P {i | i.1 = w ∧ ∀ t : ℕ,
      dist ((recorded P).1.eval (v (ray (b w) 1)))
        ((recorded P).1.eval (v (dilation^[t] (initialRay (P := P) b i)))) < δ} := by
  have cont := (recorder_continuous (recorded P).1).comp
    (cv.comp (show Continuous (ray (b w)) by unfold ray; fun_prop))
  obtain ⟨e,he,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 1)) δ hd
  let l := max (1/2 : ℝ) (1-e)
  have lt : l < 1 := max_lt (by norm_num) (by linarith)
  have sub : Set.Ioc l 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_subset_Ioc (le_trans (by norm_num) (le_max_left _ _)) le_rfl
  refine lt_of_lt_of_le ?_ (measure_mono (s := {w} ×ˢ Set.Ioc l 1) ?_)
  · rw [rectangle, Measure.count_singleton, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left sub, Real.volume_Ioc, one_mul]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne'
  · rintro ⟨j,r⟩ ⟨hj,hr⟩
    change j = w at hj
    subst j
    refine ⟨rfl, ?_⟩
    intro t
    simp only [initialRay, advance]
    rcases t with _ | t
    · rw [pow_zero, one_mul, dist_comm]
      apply near (x := r)
      rw [Real.dist_eq, abs_lt]
      have h := (le_max_right _ _).trans_lt hr.1
      constructor <;> linarith [hr.2]
    · have h := (le_max_left _ _).trans_lt hr.1
      have pow := one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 2)
      have sat : 1 ≤ 2 ^ (t+1) * r := by rw [pow_succ]; nlinarith
      rw [flat w _ sat, dist_self]
      exact hd

/-- For every word other than the seed display, two distinct reachable
states must merge under that word's tip reading. This conclusion requires
permanent display, a shared seed and a finite time-independent receiver.
It permits arbitrary processing of the full incoming update vector. -/
theorem durable_merge (P : SpinePremises) {b : Word P → ℝ}
    {v : ℝ × ℝ → resolvedVelocities (cutoff P)} (cv : Continuous v) (flat : FlatTips b v)
    {δ : ℝ} (hd : 0 < δ) {M : Type} [Finite M]
    (step : resolvedVelocities (cutoff P) → M → M) (seed : M) (display : M → Option (Word P))
    (durable : ∀ᵐ i ∂source P, ∀ y : ℕ → resolvedVelocities (cutoff P),
      (∀ t, dist (y t) ((recorded P).1.eval (v (dilation^[t] (initialRay (P := P) b i)))) < δ) →
      ∃ N, ∀ n ≥ N, display (states step seed y n) = some i.1)
    (w : Word P) (different : display seed ≠ some w) :
    let f := step ((recorded P).1.eval (v (ray (b w) 1)))
    ∃ j k : ℕ, f^[j] seed ≠ f^[k] seed ∧ f (f^[j] seed) = f (f^[k] seed) := by
  intro f
  let x := (recorded P).1.eval (v (ray (b w) 1))
  have stable : ∃ N, ∀ n ≥ N, display (states step seed (fun _ => x) n) = some w := by
    by_contra never
    apply (near_tip P cv flat hd w).ne'
    refine measure_mono_null ?_ (ae_iff.mp durable)
    intro i hi good
    have result := good (fun _ => x) hi.2
    rw [hi.1] at result
    exact never result
  obtain ⟨N,hn⟩ := stable
  by_contra! no
  have inj : Set.InjOn f (Set.range fun n : ℕ => f^[n] seed) := by
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ eq
    exact by_contra fun ne => no j k ne eq
  obtain ⟨n,late,back⟩ := returns_late f seed inj N
  have shown := hn n late
  rw [constant_states] at shown
  change display (f^[n] seed) = some w at shown
  rw [back] at shown
  exact different shown

/-- The finite latch meets the permanent-display premise of durable_merge,
including a blank initial display. -/
theorem durable_witness (P : SpinePremises) :
    ∃ (δ : ℝ) (b : Word P → ℝ) (v : ℝ × ℝ → resolvedVelocities (cutoff P))
      (step : resolvedVelocities (cutoff P) → Memory (levels P) (Word P) →
        Memory (levels P) (Word P)) (display : Memory (levels P) (Word P) → Option (Word P)),
      0 < δ ∧ Continuous v ∧ FlatTips b v ∧ display (.inl none) = none ∧
      ∀ᵐ i ∂source P, ∀ y : ℕ → resolvedVelocities (cutoff P),
        (∀ t, dist (y t) ((recorded P).1.eval (v (dilation^[t] (initialRay (P := P) b i)))) < δ) →
        ∃ N, ∀ n ≥ N, display (states step (.inl none) y n) = some i.1 := by
  obtain ⟨a,ε,b,v,decode,he,cv,_,_,flat,works⟩ := finite_latch P
  let step := fun (x : resolvedVelocities (cutoff P)) s =>
    latch a ε decode s (symbol (levels P) a ε ‖x‖)
  let display : Memory (levels P) (Word P) → Option (Word P) := Sum.elim (fun _ => none) some
  refine ⟨ε/2,b,v,step,display,by positivity,cv,flat,rfl,?_⟩
  filter_upwards [radius_ae P] with i hi
  intro y noise
  obtain ⟨t,_,_,locked⟩ := works i.1 i.2 hi.1 y noise
  let stream := fun n => symbol (levels P) a ε ‖y n‖
  have eq (n) : states step (.inl none) y n = runLatch a ε decode stream n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [states, runLatch, ih]
  refine ⟨t+2, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [eq, locked k]
  rfl

#print axioms durable_witness
#print axioms returns_late
#print axioms constant_states
#print axioms near_tip
#print axioms durable_merge

end
end SpineFlowSignal
