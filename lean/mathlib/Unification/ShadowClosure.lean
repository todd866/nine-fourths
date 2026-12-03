import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Unification.Hinge

/-!
# Shadow closure

A linear readout predicts its next value exactly when its unseen differences stay unseen.
Finite histories stabilize by the dimension of a finite-dimensional state space. For bounded
operators with no proper nonzero closed invariant subspace, finite histories fail to predict
the next value, while the complete record distinguishes states.
-/

namespace Unification.ShadowClosure

section Linear

variable {K V W A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]

private theorem linear_factor_iff (C : V →ₗ[K] A) (D : V →ₗ[K] W) :
    (∃ F : A → W, ∀ x, D x = F (C x)) ↔ C.ker ≤ D.ker := by
  constructor
  · rintro ⟨F, hF⟩ d hd
    have hCd : C d = C 0 := by simpa using hd
    exact LinearMap.mem_ker.mpr (by rw [hF d, hCd, ← hF 0, map_zero])
  · intro h
    have hf : Function.FactorsThrough D C := fun _ _ hxy =>
      LinearMap.sub_mem_ker_iff.mp (h (LinearMap.sub_mem_ker_iff.mpr hxy))
    exact ⟨Function.extend C D 0, fun x => (hf.extend_apply 0 x).symm⟩

/-- The next readout factors through the current one precisely when the kernel is invariant.
The factor can choose a representative on the range and take value zero elsewhere. -/
theorem exact_shadow_iff_ker_invariant (C : V →ₗ[K] W) (T : V →ₗ[K] V) :
    (∃ F : W → W, ∀ x, C (T x) = F (C x)) ↔ ∀ d ∈ C.ker, T d ∈ C.ker :=
  linear_factor_iff C (C.comp T)

/-- Differences unseen by the readings at times `0` through `m - 1`. -/
def historyKernel (C : V →ₗ[K] W) (T : V →ₗ[K] V) (m : ℕ) : Submodule K V :=
  ⨅ j : Fin m, (C.comp (T ^ (j : ℕ))).ker

private theorem mem_historyKernel {C : V →ₗ[K] W} {T : V →ₗ[K] V} {m : ℕ} {x : V} :
    x ∈ historyKernel C T m ↔ ∀ j < m, C ((T ^ j) x) = 0 := by
  simp only [historyKernel, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.isLt⟩

private theorem historyKernel_succ (C : V →ₗ[K] W) (T : V →ₗ[K] V) (m : ℕ) :
    historyKernel C T (m + 1) = historyKernel C T m ⊓ (C.comp (T ^ m)).ker := by
  ext x
  simp only [Submodule.mem_inf, mem_historyKernel, LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩,
    fun ⟨h, hm⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (h j)
      (fun e => e ▸ hm)⟩

private theorem historyKernel_succ_shift (C : V →ₗ[K] W) (T : V →ₗ[K] V) (m : ℕ) :
    historyKernel C T (m + 1) = C.ker ⊓ (historyKernel C T m).comap T := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_historyKernel, LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (Nat.zero_lt_succ m),
      fun j hj => by simpa only [pow_succ, Module.End.mul_apply] using h (j + 1) (by omega)⟩
  · rintro ⟨h₀, h⟩ (_ | j) hj
    · simpa using h₀
    · simpa only [pow_succ, Module.End.mul_apply] using h j (by omega)

/-- A predictor exists exactly when equal histories force equal next readings. -/
theorem history_predictor_iff (C : V →ₗ[K] W) (T : V →ₗ[K] V) (m : ℕ) :
    (∃ F : (Fin m → W) → W, ∀ x, C ((T ^ m) x) = F (fun j => C ((T ^ (j : ℕ)) x))) ↔
      historyKernel C T m ≤ (C.comp (T ^ m)).ker := by
  rw [historyKernel, ← LinearMap.ker_pi]
  exact linear_factor_iff (LinearMap.pi (fun j : Fin m => C.comp (T ^ (j : ℕ)))) (C.comp (T ^ m))

/-- For a nonempty history the inclusion in `C.ker` is automatic. For the empty history it
requires `C = 0`, since its history kernel is the entire state space. -/
theorem historyKernel_invariant_iff (C : V →ₗ[K] W) (T : V →ₗ[K] V) (m : ℕ) :
    historyKernel C T m ≤ (C.comp (T ^ m)).ker ↔
      historyKernel C T m ≤ C.ker ∧
        ∀ d ∈ historyKernel C T m, T d ∈ historyKernel C T m := by
  have hle : historyKernel C T (m + 1) ≤ historyKernel C T m := by
    rw [historyKernel_succ]
    exact inf_le_left
  calc
    _ ↔ historyKernel C T (m + 1) = historyKernel C T m := by
      rw [historyKernel_succ, inf_eq_left]
    _ ↔ historyKernel C T m ≤ historyKernel C T (m + 1) :=
      ⟨fun h => h.ge, fun h => le_antisymm hle h⟩
    _ ↔ _ := by simp only [historyKernel_succ_shift, le_inf_iff]; rfl

/-- In dimension `n`, the first `n` readings give an invariant history kernel and an exact
next-reading predictor. A repeated kernel stays fixed, and each strict drop costs a dimension. -/
theorem finite_history_closes [FiniteDimensional K V] (C : V →ₗ[K] W) (T : V →ₗ[K] V) :
    let n := Module.finrank K V
    (∀ d ∈ historyKernel C T n, T d ∈ historyKernel C T n) ∧
      ∃ F : (Fin n → W) → W, ∀ x, C ((T ^ n) x) = F (fun j => C ((T ^ (j : ℕ)) x)) := by
  let H := historyKernel C T
  have bound (m : ℕ) (hne : H (m + 1) ≠ H m) : Module.finrank K (H m) + m ≤ Module.finrank K V := by
    induction m with
    | zero => simpa using (Submodule.finrank_le (H 0))
    | succ m ih =>
      have hne' : H (m + 1) ≠ H m := by
        intro heq
        apply hne
        calc
          H (m + 2) = C.ker ⊓ (H (m + 1)).comap T := historyKernel_succ_shift C T (m + 1)
          _ = C.ker ⊓ (H m).comap T := by rw [heq]
          _ = H (m + 1) := (historyKernel_succ_shift C T m).symm
      have hle : H (m + 1) ≤ H m := by
        change historyKernel C T (m + 1) ≤ H m
        rw [historyKernel_succ]
        exact inf_le_left
      have hdrop := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')
      have hbound := ih hne'
      omega
  let n := Module.finrank K V
  have hle : H n ≤ (C.comp (T ^ n)).ker := by
    by_contra h
    have hne : H (n + 1) ≠ H n := by
      intro heq
      apply h
      change historyKernel C T (n + 1) = H n at heq
      rw [historyKernel_succ] at heq
      exact inf_eq_left.mp heq
    have hrank : Module.finrank K (H n) = 0 := by
      have := bound n hne
      change Module.finrank K (H n) + n ≤ n at this
      omega
    have hbot := Submodule.finrank_eq_zero.mp hrank
    exact h (hbot ▸ bot_le)
  exact ⟨((historyKernel_invariant_iff C T n).mp hle).2, (history_predictor_iff C T n).mpr hle⟩

end Linear

section Continuous

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The only closed invariant submodules are the zero submodule and the entire space. -/
def NoProperClosedInvariant (T : V →L[𝕜] V) : Prop :=
  ∀ S : Submodule 𝕜 V, IsClosed (S : Set V) → (∀ x ∈ S, T x ∈ S) → S = ⊥ ∨ S = ⊤

private theorem ker_ne_bot_of_infinite (f : V →ₗ[𝕜] W) [FiniteDimensional 𝕜 W]
    (hV : ¬ FiniteDimensional 𝕜 V) : f.ker ≠ ⊥ :=
  fun h => hV (FiniteDimensional.of_injective f (LinearMap.ker_eq_bot.mp h))

/-- A nonzero finite-dimensional readout of an infinite-dimensional space cannot have a
closed shadow law under the no-proper-closed-invariant-subspace hypothesis. -/
theorem no_exact_finite_shadow (C : V →L[𝕜] W) (T : V →L[𝕜] V) [FiniteDimensional 𝕜 W]
    (hV : ¬ FiniteDimensional 𝕜 V) (hT : NoProperClosedInvariant T) (hC : C ≠ 0) :
    ¬ ∃ F : W → W, ∀ x, C (T x) = F (C x) := by
  intro hF
  rcases hT C.ker C.isClosed_ker ((exact_shadow_iff_ker_invariant
    C.toLinearMap T.toLinearMap).mp hF) with hbot | htop
  · exact ker_ne_bot_of_infinite C.toLinearMap hV hbot
  · exact hC (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp htop))

/-- Every finite history, including the empty one, can agree for two states whose next
readings differ. -/
theorem no_finite_window_predictor (C : V →L[𝕜] W) (T : V →L[𝕜] V) [FiniteDimensional 𝕜 W]
    (hV : ¬ FiniteDimensional 𝕜 V) (hT : NoProperClosedInvariant T) (hC : C ≠ 0) (m : ℕ) :
    ∃ x y, (∀ j < m, C ((T ^ j) x) = C ((T ^ j) y)) ∧ C ((T ^ m) x) ≠ C ((T ^ m) y) := by
  let H := historyKernel C.toLinearMap T.toLinearMap m
  let R := ContinuousLinearMap.pi (fun j : Fin m => C.comp (T ^ (j : ℕ)))
  have hR : R.ker = H := by
    simp [R, H, historyKernel, LinearMap.ker_pi]
  have hfail : ¬ H ≤ (C.toLinearMap.comp (T.toLinearMap ^ m)).ker := by
    intro hnext
    obtain ⟨hker, hinv⟩ := (historyKernel_invariant_iff C.toLinearMap T.toLinearMap m).mp hnext
    rcases hT H (hR ▸ R.isClosed_ker) hinv with hbot | htop
    · exact ker_ne_bot_of_infinite R.toLinearMap hV (hR.trans hbot)
    · exact hC (ContinuousLinearMap.coe_injective
        (LinearMap.ker_eq_top.mp (top_le_iff.mp (htop ▸ hker))))
  change ¬ ∀ d ∈ H, d ∈ (C.toLinearMap.comp (T.toLinearMap ^ m)).ker at hfail
  push Not at hfail
  obtain ⟨d, hd, hnext⟩ := hfail
  have hread (j : ℕ) : C ((T ^ j) d) = C.toLinearMap ((T.toLinearMap ^ j) d) := by
    change C.toLinearMap ((T ^ j).toLinearMap d) = _
    rw [ContinuousLinearMap.toLinearMap_pow]
  refine ⟨d, 0, fun j hj => ?_, ?_⟩
  · simpa only [hread j, map_zero] using mem_historyKernel.mp hd j hj
  · simpa only [hread m, LinearMap.mem_ker, LinearMap.comp_apply, map_zero] using hnext

/-- The complete record distinguishes states under the invariant-subspace hypothesis.
The codomain of the readout may have any dimension. -/
theorem infinite_record_injective (C : V →L[𝕜] W) (T : V →L[𝕜] V)
    (hT : NoProperClosedInvariant T) (hC : C ≠ 0) :
    Function.Injective (fun x (j : ℕ) => C ((T ^ j) x)) := by
  let R := ContinuousLinearMap.pi (fun j : ℕ => C.comp (T ^ j))
  have hR (x : V) : x ∈ R.ker ↔ ∀ j : ℕ, C ((T ^ j) x) = 0 := by
    simp only [R, ContinuousLinearMap.coe_pi, LinearMap.ker_pi, Submodule.mem_iInf,
      LinearMap.mem_ker]
    rfl
  have hinv : ∀ x ∈ R.ker, T x ∈ R.ker := by
    intro x hx
    exact (hR _).mpr fun j => by
      simpa only [pow_succ, mul_apply_eq_comp] using ((hR x).mp hx (j + 1))
  change Function.Injective R.toLinearMap
  apply (LinearMap.ker_eq_bot (f := R.toLinearMap)).mp
  refine (hT R.ker R.isClosed_ker hinv).resolve_right ?_
  intro htop
  apply hC
  ext x
  simpa using (hR x).mp (htop.symm ▸ Submodule.mem_top) 0

end Continuous

/-- In complex dimension at least two, an eigenvector spans a proper nonzero closed
invariant line. -/
theorem finiteDim_has_invariant_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (T : V →L[ℂ] V) (hdim : 2 ≤ Module.finrank ℂ V) :
    ∃ S : Submodule ℂ V, Module.finrank ℂ S = 1 ∧ IsClosed (S : Set V) ∧
      S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∀ x ∈ S, T x ∈ S := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let S := Submodule.span ℂ {v}
  have hr : Module.finrank ℂ S = 1 := finrank_span_singleton hv.2
  refine ⟨S, hr, S.closed_of_finiteDimensional, ?_, ?_, ?_⟩
  · intro h
    have : Module.finrank ℂ (⊥ : Submodule ℂ V) = 1 := h ▸ hr
    simp at this
  · intro h
    have : Module.finrank ℂ (⊤ : Submodule ℂ V) = 1 := h ▸ hr
    simp at this
    omega
  · have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
    exact (Submodule.span_singleton_le_iff_mem v (S.comap T.toLinearMap)).mpr
      (show T v ∈ S from hv.apply_eq_smul.symm ▸ S.smul_mem μ hvS)

/-- The H2 code `system.code` has an exact shadow law for an explicitly supplied linear
state update precisely when the update preserves differences hidden by the code. -/
theorem h2_code_exact_shadow_iff {Cell State Shadow : Type*} [PseudoMetricSpace State]
    [AddCommGroup State] [Module ℝ State] [AddCommGroup Shadow] [Module ℝ Shadow]
    [Module.Finite ℝ Shadow] (system : Hinge.IntelligentSystem Cell State Shadow)
    (T : State →ₗ[ℝ] State) :
    (∃ F : Shadow → Shadow, ∀ x, system.code (T x) = F (system.code x)) ↔
      ∀ d ∈ system.code.ker, T d ∈ system.code.ker :=
  exact_shadow_iff_ker_invariant system.code T

#print axioms linear_factor_iff
#print axioms exact_shadow_iff_ker_invariant
#print axioms mem_historyKernel
#print axioms historyKernel_succ
#print axioms historyKernel_succ_shift
#print axioms history_predictor_iff
#print axioms historyKernel_invariant_iff
#print axioms finite_history_closes
#print axioms ker_ne_bot_of_infinite
#print axioms no_exact_finite_shadow
#print axioms no_finite_window_predictor
#print axioms infinite_record_injective
#print axioms finiteDim_has_invariant_line
#print axioms h2_code_exact_shadow_iff

end Unification.ShadowClosure
