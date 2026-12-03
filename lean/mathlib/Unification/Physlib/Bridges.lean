import Unification.Physlib.Lorentz
import Unification.Physlib.QuantumInfo
import Unification.Physlib.Channels
import Unification.Simultaneity
import Unification.Jacobson
import Unification.Quantum.Effects
import Unification.Quantum.Dynamics
import Unification.Landauer

/-!
# Bridges between this library and Physlib (PhysLean/HepLean + Lean-QuantumInfo)

Each theorem relates one of our definitions to the corresponding Physlib definition, as ported
(minimally, with provenance) in `Unification/Physlib/{Lorentz,QuantumInfo,Channels}.lean` from
Physlib commit `1b49d81f276190985bdbfa272af364e2db43965d`.

* **Relativity.** Our 1+1 and 1+3 boosts (`Simultaneity.boost`, `Simultaneity.boostX`) are given by
  Physlib boost matrices (`LorentzGroup.boostMatrix`), which lie in Physlib's `LorentzGroup`.
  Our intervals are minus Physlib's Minkowski product (signature `(-,+,+,+)` against `(+,-,-,-)`).
  Our Jacobson metric is minus Physlib's `minkowskiMatrix` after reindexing `Fin 1 ⊕ Fin d ≃ Fin (d+1)`,
  and Physlib's Lorentz group is exactly the isometry group of our Jacobson metric. Our
  no-central-clock theorem holds for Physlib's whole Lorentz group in every dimension `d ≥ 1`.
* **States.** Our density matrices and Busch record functionals are in bijection with QuantumInfo's
  `MState`, preserving trace and every expectation. Busch's Born rule holds for QuantumInfo states,
  and on every QuantumInfo `POVM` it gives QuantumInfo's `POVM.measure`.
* **Dynamics.** The orbit of a quantum state under a QuantumInfo unitary channel
  `CPTPMap.ofUnitary` solves our von Neumann equation. Every solution with that initial state
  agrees with the orbit, and the channel is completely positive and trace preserving.
* **Entropy.** Our Landauer `ProbDist` is in bijection with QuantumInfo's `ProbDistribution`; our
  Shannon (registration) entropy is QuantumInfo's `Hₛ`, and equals the von Neumann entropy `Sᵥₙ` of
  the classical state `MState.ofClassical`. The registration-cycle heat bound therefore also
  holds with QuantumInfo's entropy of that classical state.
* **Geometry.** Physlib has no Christoffel symbols, Riemann or Ricci tensor, or Bianchi identity, so
  `Unification.Geometry` has no counterpart to bridge to (see `Bridges/PHYSLIB.md`).
-/

namespace Unification.Physlib.Bridges

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

/-! ## 1. Relativity -/

section Relativity

open LorentzGroup

/-- Explicit action of a Physlib boost matrix on a vector. -/
theorem boostMatrix_mulVec {d : ℕ} (i : Fin d) (β : ℝ) (v : Fin 1 ⊕ Fin d → ℝ) :
    boostMatrix i β *ᵥ v = Sum.elim
      (fun _ => γ β * v (Sum.inl 0) - γ β * β * v (Sum.inr i))
      (fun k => if k = i then -(γ β * β) * v (Sum.inl 0) + γ β * v (Sum.inr i)
        else v (Sum.inr k)) := by
  funext j
  rcases j with j | k
  · fin_cases j
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, boostMatrix, Sum.elim_inl]
    rw [Finset.sum_eq_single i (by intro b _ hb; simp [hb]) (by simp)]
    simp
    ring
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, boostMatrix, Sum.elim_inr]
    by_cases hk : k = i
    · subst hk
      rw [Finset.sum_eq_single k (by intro b _ hb; simp [hb, Ne.symm hb]) (by simp)]
      simp
    · rw [Finset.sum_eq_single k (by intro b _ hb; simp [Ne.symm hb, hk]) (by simp)]
      simp [hk]

/-- Our Lorentz factor is Physlib's. -/
theorem gamma_eq_γ (v : Simultaneity.Velocity) : Simultaneity.gamma v = γ v.val := rfl

/-- A 1+1 event `(t, x)` as a Physlib vector indexed by `Fin 1 ⊕ Fin 1`. -/
def toVec2 (e : Simultaneity.Event) : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => e.1) (fun _ => e.2)

/-- Our 1+1 boost acts by the Physlib boost matrix along the unique spatial axis. -/
theorem boost_eq_boostMatrix_mulVec (v : Simultaneity.Velocity) (e : Simultaneity.Event) :
    toVec2 (Simultaneity.boost v e) = boostMatrix 0 v.val *ᵥ toVec2 e := by
  rw [boostMatrix_mulVec]
  funext j
  rcases j with j | k
  · simp [toVec2, Simultaneity.boost, gamma_eq_γ]; ring
  · fin_cases k; simp [toVec2, Simultaneity.boost, gamma_eq_γ]; ring

/-- Every one of our 1+1 boosts is (the action of) an element of Physlib's Lorentz group. -/
theorem boost_mem_lorentzGroup (v : Simultaneity.Velocity) :
    ∃ Λ ∈ LorentzGroup 1, ∀ e, toVec2 (Simultaneity.boost v e) = Λ *ᵥ toVec2 e :=
  ⟨boostMatrix 0 v.val, boost_mem 0 v.abs_lt_one, boost_eq_boostMatrix_mulVec v⟩

/-- Our 1+1 interval is minus Physlib's Minkowski product (opposite signature conventions). -/
theorem interval_eq_neg_minkowskiProduct (e : Simultaneity.Event) :
    Simultaneity.interval e = -minkowskiProduct (toVec2 e) (toVec2 e) := by
  rw [minkowskiProduct_toCoord]
  simp [toVec2, Simultaneity.interval]
  ring

/-- A 1+3 event as a Physlib vector indexed by `Fin 1 ⊕ Fin 3`. -/
def toVec4 (e : Simultaneity.Event4) : Fin 1 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => e 0) (fun i => e i.succ)

/-- Our 1+3 interval is minus Physlib's Minkowski product. -/
theorem interval4_eq_neg_minkowskiProduct (e : Simultaneity.Event4) :
    Simultaneity.interval4 e = -minkowskiProduct (toVec4 e) (toVec4 e) := by
  rw [minkowskiProduct_toCoord]
  simp [toVec4, Simultaneity.interval4, Fin.sum_univ_three]
  ring

/-- Our 1+3 boost along `x` is Physlib's boost along spatial axis `0`, an element of its
Lorentz group. -/
theorem boostX_eq_boostMatrix_mulVec (v : Simultaneity.Velocity) (e : Simultaneity.Event4) :
    toVec4 (Simultaneity.boostX v e) = boostMatrix 0 v.val *ᵥ toVec4 e ∧
      boostMatrix 0 v.val ∈ LorentzGroup 3 := by
  refine ⟨?_, boost_mem 0 v.abs_lt_one⟩
  rw [boostMatrix_mulVec]
  funext j
  rcases j with j | k
  · simp [toVec4, Simultaneity.boostX, gamma_eq_γ]; ring
  · fin_cases k <;> simp [toVec4, Simultaneity.boostX, gamma_eq_γ]
    ring

/-- The reindexing `Fin 1 ⊕ Fin d ≃ Fin (d + 1)` between Physlib's and our coordinates. -/
def finEquiv (d : ℕ) : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))

theorem finEquiv_val_eq_zero_iff {d : ℕ} (a : Fin 1 ⊕ Fin d) :
    (finEquiv d a).val = 0 ↔ a = Sum.inl 0 := by
  rcases a with a | a
  · fin_cases a; simp [finEquiv]
  · simp [finEquiv]

/-- Our Jacobson metric `diag(-1, 1, …, 1)` is minus Physlib's `diag(1, -1, …, -1)`. -/
theorem jacobson_minkowskiMatrix_eq_neg (d : ℕ) :
    Jacobson.minkowskiMatrix (d + 1) =
      -(Matrix.reindex (finEquiv d) (finEquiv d) (minkowskiMatrix : Matrix _ _ ℝ)) := by
  ext i j
  obtain ⟨a, rfl⟩ := (finEquiv d).surjective i
  obtain ⟨b, rfl⟩ := (finEquiv d).surjective j
  simp only [Jacobson.minkowskiMatrix, reindex_apply, diagonal_apply,
    (finEquiv d).injective.eq_iff, finEquiv_val_eq_zero_iff,
    minkowskiMatrix.as_diagonal]
  by_cases hab : a = b
  · subst hab
    rcases a with a | a
    · fin_cases a; simp
    · simp
  · simp [hab]

/-- Physlib's Minkowski product is minus our Jacobson Minkowski form. -/
theorem jacobson_minkowskiForm_eq_neg {d : ℕ} (p q : Fin 1 ⊕ Fin d → ℝ) :
    Jacobson.minkowskiForm (p ∘ (finEquiv d).symm) (q ∘ (finEquiv d).symm) =
      -minkowskiProduct p q := by
  have hq : (q ∘ (finEquiv d).symm) ∘ (finEquiv d) = q := by funext a; simp
  rw [Jacobson.minkowskiForm, jacobson_minkowskiMatrix_eq_neg, minkowskiProduct, neg_mulVec,
    dotProduct_neg, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hq,
    dotProduct_comp_equiv_symm]
  congr 2
  funext a
  simp

/-- Physlib's Lorentz group is exactly the isometry group of our Jacobson Minkowski metric. -/
theorem mem_lorentzGroup_iff_jacobson_isometry {d : ℕ}
    (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    Λ ∈ LorentzGroup d ↔
      (reindex (finEquiv d) (finEquiv d) Λ)ᵀ * Jacobson.minkowskiMatrix (d + 1) *
          reindex (finEquiv d) (finEquiv d) Λ = Jacobson.minkowskiMatrix (d + 1) := by
  rw [mem_iff_transpose_mul_minkowskiMatrix_mul_self, jacobson_minkowskiMatrix_eq_neg,
    transpose_reindex]
  let r := reindexAlgEquiv ℝ ℝ (finEquiv d)
  have hr (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
      reindex (finEquiv d) (finEquiv d) A = r A := rfl
  rw [hr, hr, hr, Matrix.mul_neg, Matrix.neg_mul, neg_inj, ← map_mul, ← map_mul,
    r.injective.eq_iff]

/-- Our no-central-clock theorem, for Physlib's Lorentz group in any dimension `d ≥ 1`: no
function of events is invariant under all of `LorentzGroup d` and strictly increasing in time at
fixed spatial position. -/
theorem no_lorentzGroup_invariant_clock (d : ℕ) [NeZero d] :
    ¬ ∃ τ : (Fin 1 ⊕ Fin d → ℝ) → ℝ,
        (∀ Λ ∈ LorentzGroup d, ∀ v, τ (Λ *ᵥ v) = τ v) ∧
        (∀ (x : Fin d → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ →
          τ (Sum.elim (fun _ => t₁) x) < τ (Sum.elim (fun _ => t₂) x)) := by
  rintro ⟨τ, hinv, hmono⟩
  let embed : Simultaneity.Event → (Fin 1 ⊕ Fin d → ℝ) := fun e =>
    Sum.elim (fun _ => e.1) (fun k => if k = 0 then e.2 else 0)
  have hembed (v : Simultaneity.Velocity) (e : Simultaneity.Event) :
      embed (Simultaneity.boost v e) = boostMatrix 0 v.val *ᵥ embed e := by
    rw [boostMatrix_mulVec]
    funext j
    rcases j with j | k
    · simp [embed, Simultaneity.boost, gamma_eq_γ]; ring
    · by_cases hk : k = 0
      · subst hk; simp [embed, Simultaneity.boost, gamma_eq_γ]; ring
      · simp [embed, hk]
  refine Simultaneity.not_exists_central_clock ⟨fun e => τ (embed e), ?_, ?_⟩
  · intro v e
    change τ (embed (Simultaneity.boost v e)) = τ (embed e)
    rw [hembed]
    exact hinv _ (boost_mem 0 v.abs_lt_one) _
  · intro x t₁ t₂ h
    exact hmono (fun k => if k = 0 then x else 0) t₁ t₂ h

end Relativity

/-! ## 2. States, expectations and the Born rule -/

section States

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Our density matrices (positive semidefinite, trace one) are QuantumInfo's mixed states. -/
noncomputable def densityEquiv :
    {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1} ≃ MState ι where
  toFun ρ :=
    { M := ⟨ρ.1, ρ.2.1.isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr ρ.2.1
      tr := by
        change (ρ.1.trace).re = 1
        rw [ρ.2.2, Complex.one_re] }
  invFun σ := ⟨σ.m, σ.psd, σ.tr'⟩
  left_inv ρ := rfl
  right_inv σ := rfl

@[simp] theorem densityEquiv_m (ρ : {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1}) :
    (densityEquiv ρ).m = ρ.1 := rfl

/-- The bijection preserves the trace: QuantumInfo's real trace is our complex trace. -/
theorem densityEquiv_trace (ρ : {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1}) :
    ((densityEquiv ρ).M.trace : ℂ) = ρ.1.trace := by
  rw [(densityEquiv ρ).tr, ρ.2.2, Complex.ofReal_one]

/-- The bijection preserves every expectation: QuantumInfo's `exp_val_ℂ` is our trace pairing. -/
theorem densityEquiv_exp_val_ℂ (ρ : {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1})
    (A : Matrix ι ι ℂ) : (densityEquiv ρ).exp_val_ℂ A = (ρ.1 * A).trace := by
  rw [MState.exp_val_ℂ, densityEquiv_m, trace_mul_comm]

open scoped RealInnerProductSpace in
/-- On observables, QuantumInfo's real expectation `exp_val` is the real part of our trace
pairing, which is already real. -/
theorem densityEquiv_exp_val (ρ : {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1})
    (T : HermitianMat ι ℂ) :
    ((densityEquiv ρ).exp_val T : ℂ) = (ρ.1 * T.mat).trace := by
  have him : ((ρ.1 * T.mat).trace).im = 0 := by
    have h : star ((ρ.1 * T.mat).trace) = (ρ.1 * T.mat).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, T.H.eq, ρ.2.1.isHermitian.eq, trace_mul_comm]
    have := congrArg Complex.im h
    simp at this
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  · simp [him]

/-- Two Busch record functionals with the same expectation are equal. -/
theorem recordFunctional_ext {ω ω' : Quantum.RecordFunctional ι}
    (h : ω.expectation = ω'.expectation) : ω = ω' := by
  cases ω; cases ω'; cases h; rfl

/-- The QuantumInfo state of a Busch record functional: its unique density matrix. -/
noncomputable def recordToMState (ω : Quantum.RecordFunctional ι) : MState ι :=
  densityEquiv ⟨(Quantum.record_density_unique ω).exists.choose,
    (Quantum.record_density_unique ω).exists.choose_spec.1,
    (Quantum.record_density_unique ω).exists.choose_spec.2.1⟩

theorem recordToMState_spec (ω : Quantum.RecordFunctional ι) (A : Matrix ι ι ℂ) :
    ω.expectation A = ((recordToMState ω).m * A).trace :=
  (Quantum.record_density_unique ω).exists.choose_spec.2.2 A

/-- Busch record functionals (our operational states) are in bijection with QuantumInfo mixed
states. -/
noncomputable def recordEquiv : Quantum.RecordFunctional ι ≃ MState ι where
  toFun := recordToMState
  invFun σ := (Quantum.density_defines_record σ.psd σ.tr').choose
  left_inv ω := by
    apply recordFunctional_ext
    apply LinearMap.ext
    intro A
    exact ((Quantum.density_defines_record (recordToMState ω).psd
      (recordToMState ω).tr').choose_spec A).trans (recordToMState_spec ω A).symm
  right_inv σ := by
    apply MState.m_inj
    have hω := Quantum.density_defines_record σ.psd σ.tr'
    have hu := Quantum.record_density_unique hω.choose
    exact hu.unique hu.exists.choose_spec ⟨σ.psd, σ.tr', hω.choose_spec⟩

/-- The bijection preserves every expectation. -/
theorem recordEquiv_expectation (ω : Quantum.RecordFunctional ι) (A : Matrix ι ι ℂ) :
    ω.expectation A = (recordEquiv ω).exp_val_ℂ A := by
  rw [recordToMState_spec]
  exact (densityEquiv_exp_val_ℂ ⟨(recordToMState ω).m, (recordToMState ω).psd,
    (recordToMState ω).tr'⟩ A).symm

/-- An effect of our library as a QuantumInfo Hermitian matrix. -/
def effectToHerm (E : Quantum.Effect ι) : HermitianMat ι ℂ :=
  ⟨E.val, IsSelfAdjoint.of_nonneg E.2.1⟩

/-- Busch's Born rule for QuantumInfo states: every effect probability is the QuantumInfo
expectation of the effect in some `MState`. -/
theorem busch_mstate (μ : Quantum.EffectProbability ι) :
    ∃ ρ : MState ι, ∀ E : Quantum.Effect ι, (μ.prob E : ℝ) = ρ.exp_val (effectToHerm E) := by
  obtain ⟨ρ, hp, ht, hR⟩ := μ.born_rule
  refine ⟨densityEquiv ⟨ρ, hp, ht⟩, fun E => ?_⟩
  have h := densityEquiv_exp_val ⟨ρ, hp, ht⟩ (effectToHerm E)
  have h2 : ((⟨ρ, hp, ht⟩ : {ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ ρ.trace = 1}).1 *
      (effectToHerm E).mat).trace = (ρ * E.val).trace := rfl
  rw [h2, ← hR E] at h
  exact_mod_cast h.symm

open scoped Matrix.Norms.L2Operator in
/-- Effects separate density matrices: two matrices with the same trace pairing against every
effect are equal (scale positive matrices into the effect interval, split Hermitian matrices into
positive and negative parts, and arbitrary matrices into real and imaginary parts). -/
theorem eq_of_trace_effect_eq {ρ σ : Matrix ι ι ℂ}
    (h : ∀ E : Quantum.Effect ι, (ρ * E.val).trace = (σ * E.val).trace) : ρ = σ := by
  have hpsd : ∀ P : Matrix ι ι ℂ, 0 ≤ P → (ρ * P).trace = (σ * P).trace := by
    intro P hP
    set c : ℝ := (‖P‖ + 1)⁻¹ with hcdef
    have hc : 0 < c := by positivity
    have hcP : 0 ≤ c • P := smul_nonneg hc.le hP
    have hn : ‖c • P‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, hcdef, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hle : c • P ≤ 1 :=
      (IsSelfAdjoint.le_algebraMap_norm_self _ (.of_nonneg hcP)).trans
        (by simpa using (show algebraMap ℝ (Matrix ι ι ℂ) ‖c • P‖ ≤
          algebraMap ℝ (Matrix ι ι ℂ) 1 by gcongr))
    have hE := h ⟨c • P, hcP, hle⟩
    simp only [Matrix.mul_smul, trace_smul] at hE
    exact smul_right_injective ℂ hc.ne' hE
  have hherm : ∀ H : Matrix ι ι ℂ, IsSelfAdjoint H → (ρ * H).trace = (σ * H).trace := by
    intro H hH
    rw [← CFC.posPart_sub_negPart H hH, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      hpsd _ (CFC.posPart_nonneg H), hpsd _ (CFC.negPart_nonneg H)]
  apply ext_iff_trace_mul_right.mpr
  intro X
  rw [← realPart_add_I_smul_imaginaryPart X, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hherm _ (realPart X).2,
    hherm _ (imaginaryPart X).2]

/-- QuantumInfo's real expectation of an observable is our complex trace pairing. -/
theorem exp_val_eq_trace (ρ : MState ι) (T : HermitianMat ι ℂ) :
    (ρ.exp_val T : ℂ) = (ρ.m * T.mat).trace :=
  densityEquiv_exp_val ⟨ρ.m, ρ.psd, ρ.tr'⟩ T

/-- Busch's theorem for QuantumInfo states, with uniqueness: every effect probability is the
expectation of the effects in exactly one `MState`. -/
theorem busch_mstate_unique (μ : Quantum.EffectProbability ι) :
    ∃! ρ : MState ι, ∀ E : Quantum.Effect ι, (μ.prob E : ℝ) = ρ.exp_val (effectToHerm E) := by
  obtain ⟨ρ, hρ⟩ := busch_mstate μ
  refine ⟨ρ, hρ, fun σ hσ => MState.m_inj (eq_of_trace_effect_eq fun E => ?_)⟩
  have h1 := exp_val_eq_trace σ (effectToHerm E)
  have h2 := exp_val_eq_trace ρ (effectToHerm E)
  rw [← hσ E] at h1
  rw [← hρ E] at h2
  exact h1.symm.trans h2

/-- Each outcome of a QuantumInfo POVM is one of our effects. -/
def povmEffect {X : Type*} [Fintype X] (Λ : POVM X ι) (x : X) : Quantum.Effect ι :=
  ⟨(Λ.mats x).mat, HermitianMat.zero_le_iff.mp (Λ.nonneg x) |>.nonneg, by
    have hle : (Λ.mats x).mat ≤ ∑ y, (Λ.mats y).mat :=
      Finset.single_le_sum (f := fun y => (Λ.mats y).mat)
        (fun y _ => (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).nonneg) (Finset.mem_univ x)
    rwa [← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one] at hle⟩

/-- Busch's Born rule on QuantumInfo POVMs: an effect probability assigns to every outcome of every
QuantumInfo POVM exactly the probability `POVM.measure` gives in one `MState`. -/
theorem busch_povm (μ : Quantum.EffectProbability ι) :
    ∃ ρ : MState ι, ∀ (X : Type) [Fintype X] (Λ : POVM X ι) (x : X),
      (μ.prob (povmEffect Λ x) : ℝ) = ((Λ.measure ρ x : Prob) : ℝ) := by
  obtain ⟨ρ, hρ⟩ := busch_mstate μ
  refine ⟨ρ, fun X _ Λ x => ?_⟩
  rw [hρ, POVM.measure, ProbDistribution.mk'_apply, MState.exp_val, HermitianMat.inner_def,
    HermitianMat.inner_def, trace_mul_comm]
  rfl

end States

/-! ## 3. Unitary dynamics and channels -/

section Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Our propagator `exp(-itH/ℏ)` as a QuantumInfo unitary. -/
noncomputable def propagatorU {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ℏ t : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Quantum.propagator H ℏ t, Quantum.propagator_unitary hH ℏ t⟩

/-- The orbit of a QuantumInfo mixed state under the propagator channel satisfies the
von Neumann equation. -/
theorem unitary_channel_orbit_deriv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ℏ : ℝ)
    (ρ : MState ι) (t : ℝ) :
    let R := fun s => ((CPTPMap.ofUnitary (propagatorU hH ℏ s)).apply ρ).m
    HasDerivAt R ((-Complex.I / (ℏ : ℂ)) • (H * R t - R t * H)) t :=
  Quantum.unitary_orbit_deriv hH ρ.m ℏ t

/-- Every solution of our von Neumann equation is the orbit of the initial state under
QuantumInfo's unitary channel `CPTPMap.ofUnitary`. -/
theorem von_neumann_eq_unitary_channel {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ℏ : ℝ)
    (ρ : ℝ → Matrix ι ι ℂ)
    (hρ : ∀ t, HasDerivAt ρ ((-Complex.I / (ℏ : ℂ)) • (H * ρ t - ρ t * H)) t) (t : ℝ) :
    ρ t = (CPTPMap.ofUnitary (propagatorU hH ℏ t)).map (ρ 0) := by
  rw [Quantum.von_neumann_solution hH ℏ ρ hρ t]
  rfl

/-- For a density-matrix initial condition the von Neumann solution is, at every time, the
QuantumInfo mixed state obtained by applying the unitary channel; the channel is CPTP
(its fields `TP` and `cp`), and unitary. -/
theorem von_neumann_mstate {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ℏ : ℝ)
    (ρ : ℝ → Matrix ι ι ℂ)
    (hρ : ∀ t, HasDerivAt ρ ((-Complex.I / (ℏ : ℂ)) • (H * ρ t - ρ t * H)) t)
    (h0 : (ρ 0).PosSemidef ∧ (ρ 0).trace = 1) (t : ℝ) :
    ((CPTPMap.ofUnitary (propagatorU hH ℏ t)).apply (densityEquiv ⟨ρ 0, h0⟩)).m = ρ t ∧
      MatrixMap.IsTracePreserving (CPTPMap.ofUnitary (propagatorU hH ℏ t)).map ∧
      MatrixMap.IsCompletelyPositive (CPTPMap.ofUnitary (propagatorU hH ℏ t)).map ∧
      CPTPMap.IsUnitary (CPTPMap.ofUnitary (propagatorU hH ℏ t)) := by
  refine ⟨?_, (CPTPMap.ofUnitary _).TP, (CPTPMap.ofUnitary _).cp, ⟨_, rfl⟩⟩
  rw [CPTPMap.apply_m, densityEquiv_m, ← von_neumann_eq_unitary_channel hH ℏ ρ hρ t]

end Dynamics

/-! ## 4. Entropy -/

section Entropy

variable {Ω : Type*} [Fintype Ω]

/-- Our Landauer distributions are QuantumInfo distributions. -/
noncomputable def probEquiv : Landauer.ProbDist Ω ≃ ProbDistribution Ω where
  toFun p := ProbDistribution.mk' p.prob p.nonneg p.sum_eq_one
  invFun q := ⟨fun ω => ((q ω : Prob) : ℝ), fun ω => (q ω).2.1, q.sum_eq_one⟩
  left_inv p := by ext ω; rfl
  right_inv q := by
    apply DFunLike.coe_injective
    funext ω
    exact Subtype.ext rfl

@[simp] theorem probEquiv_apply (p : Landauer.ProbDist Ω) (ω : Ω) :
    ((probEquiv p ω : Prob) : ℝ) = p.prob ω := rfl

/-- Our Shannon (registration) entropy is QuantumInfo's Shannon entropy `Hₛ`. -/
theorem shannonEntropy_eq_Hₛ (p : Landauer.ProbDist Ω) :
    Landauer.shannonEntropy p = Hₛ (probEquiv p) := by
  simp [Landauer.shannonEntropy, Hₛ, H₁]

/-- Upstream `Sᵥₙ_ofClassical` (`QuantumInfo/States/Entanglement.lean`) for the ported
types. A diagonal state's spectrum is its diagonal with multiplicities, by its characteristic
polynomial, so the sum defining entropy agrees with the Shannon sum. -/
theorem Sᵥₙ_ofClassical [DecidableEq Ω] (q : ProbDistribution Ω) :
    Sᵥₙ (MState.ofClassical q) = Hₛ q := by
  set ρ := MState.ofClassical q
  have hA := ρ.M.H
  have hroots := hA.roots_charpoly_eq_eigenvalues
  have hdiag : ρ.M.mat = Matrix.diagonal (fun i => (((q i : Prob) : ℝ) : ℂ)) := rfl
  have hc : ρ.M.mat.charpoly =
      ∏ i : Ω, (Polynomial.X - Polynomial.C (((q i : Prob) : ℝ) : ℂ)) := by
    rw [hdiag, charpoly_diagonal]
  rw [hc] at hroots
  have hprod : (∏ i : Ω, (Polynomial.X - Polynomial.C (((q i : Prob) : ℝ) : ℂ))) =
      ((Finset.univ.val.map (fun i => (((q i : Prob) : ℝ) : ℂ))).map
        (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hsum := congrArg (fun s => (s.map Real.negMulLog).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hsum
  simp only [Sᵥₙ, Hₛ, H₁, MState.spectrum, Finset.sum_eq_multiset_sum]
  exact hsum.symm

/-- Our registration entropy is QuantumInfo's von Neumann entropy of the classical state. -/
theorem shannonEntropy_eq_Sᵥₙ [DecidableEq Ω] (p : Landauer.ProbDist Ω) :
    Landauer.shannonEntropy p = Sᵥₙ (MState.ofClassical (probEquiv p)) := by
  rw [shannonEntropy_eq_Hₛ, Sᵥₙ_ofClassical]

/-- Our Gibbs entropy `k_B S` is `k_B` times QuantumInfo's von Neumann entropy of the classical
state. -/
theorem gibbsEntropy_eq_Sᵥₙ [DecidableEq Ω] (k : ℝ) (p : Landauer.ProbDist Ω) :
    Landauer.gibbsEntropy k p = k * Sᵥₙ (MState.ofClassical (probEquiv p)) := by
  rw [Landauer.gibbsEntropy, shannonEntropy_eq_Sᵥₙ]

/-- The heat bound for a classical write-and-reset cycle (Landauer 1961, Bennett 1982)
in terms of the von Neumann entropy of the recorded distribution's diagonal state. -/
theorem registration_heat_ge_Sᵥₙ [DecidableEq Ω] {bath : Landauer.ThermalBath}
    {p : Landauer.ProbDist Ω} (cycle : Landauer.RegistrationCycle bath p) :
    bath.kT * Sᵥₙ (MState.ofClassical (probEquiv p)) ≤ cycle.totalHeat := by
  rw [← shannonEntropy_eq_Sᵥₙ]
  exact cycle.totalHeat_ge

end Entropy

end Unification.Physlib.Bridges

#print axioms Unification.Physlib.Bridges.boostMatrix_mulVec
#print axioms Unification.Physlib.Bridges.gamma_eq_γ
#print axioms Unification.Physlib.Bridges.boost_eq_boostMatrix_mulVec
#print axioms Unification.Physlib.Bridges.boost_mem_lorentzGroup
#print axioms Unification.Physlib.Bridges.interval_eq_neg_minkowskiProduct
#print axioms Unification.Physlib.Bridges.interval4_eq_neg_minkowskiProduct
#print axioms Unification.Physlib.Bridges.boostX_eq_boostMatrix_mulVec
#print axioms Unification.Physlib.Bridges.finEquiv_val_eq_zero_iff
#print axioms Unification.Physlib.Bridges.jacobson_minkowskiMatrix_eq_neg
#print axioms Unification.Physlib.Bridges.jacobson_minkowskiForm_eq_neg
#print axioms Unification.Physlib.Bridges.mem_lorentzGroup_iff_jacobson_isometry
#print axioms Unification.Physlib.Bridges.no_lorentzGroup_invariant_clock
#print axioms Unification.Physlib.Bridges.densityEquiv_m
#print axioms Unification.Physlib.Bridges.densityEquiv_trace
#print axioms Unification.Physlib.Bridges.densityEquiv_exp_val_ℂ
#print axioms Unification.Physlib.Bridges.densityEquiv_exp_val
#print axioms Unification.Physlib.Bridges.recordFunctional_ext
#print axioms Unification.Physlib.Bridges.recordToMState_spec
#print axioms Unification.Physlib.Bridges.recordEquiv_expectation
#print axioms Unification.Physlib.Bridges.busch_mstate
#print axioms Unification.Physlib.Bridges.eq_of_trace_effect_eq
#print axioms Unification.Physlib.Bridges.exp_val_eq_trace
#print axioms Unification.Physlib.Bridges.busch_mstate_unique
#print axioms Unification.Physlib.Bridges.busch_povm
#print axioms Unification.Physlib.Bridges.unitary_channel_orbit_deriv
#print axioms Unification.Physlib.Bridges.von_neumann_eq_unitary_channel
#print axioms Unification.Physlib.Bridges.von_neumann_mstate
#print axioms Unification.Physlib.Bridges.probEquiv_apply
#print axioms Unification.Physlib.Bridges.shannonEntropy_eq_Hₛ
#print axioms Unification.Physlib.Bridges.Sᵥₙ_ofClassical
#print axioms Unification.Physlib.Bridges.shannonEntropy_eq_Sᵥₙ
#print axioms Unification.Physlib.Bridges.gibbsEntropy_eq_Sᵥₙ
#print axioms Unification.Physlib.Bridges.registration_heat_ge_Sᵥₙ
