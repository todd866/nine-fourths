import SpineCompact

/-!
# Reading a finite word from a flow recorder

Build SpineCompact as in SpineCutBudget.lean, then run
`lean ../../checks/SpineFlowSignal.lean` with that same LEAN_PATH.

A uniform choice of word can be realised by preparing selected velocities
inside the recorder's agreement set. Their decoded updates distinguish the
words even along one positive ray. This assumes exact amplitude readout.
It supplies neither a distribution of naturally occurring velocities nor
one independently varying bit per product channel.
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

end
end SpineFlowSignal
