import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite whole vs infinite bath: what a shadow can lose

The *whole* here is the Hamiltonian system; the *shadow* (the record) is an orthogonal
projection `P` of it. For a finite-dimensional conservative whole the shadow cannot lose energy
for good: if `U` is a unitary or orthogonal operator (`‖U y‖ = ‖y‖`), then for every state `x`
and every `ε > 0` the shadow energy `‖P (U ^ n x)‖²` returns within `ε` of `‖P x‖²` for
arbitrarily large `n` (`finite_whole_shadow_recurrence`), so no amount `δ` of shadow energy can
be gone from some time on (`finite_whole_no_permanent_leak`).

The return is in principle only. The theorem gives no bound on *when* `n` occurs, and the return
time grows with the depth of the hidden part (on the `2π/Δω` recurrence scale for an equally
spaced bath). Being returnable is not the same as returning before any given physical time. The
time bound is the target of `BathLeak.return_time_grows_with_depth`.

* What is proved is the finite-dimensional (proper-space) statement for a single linear isometry
  and a single linear readout. It is the discrete Poincaré-recurrence mechanism: the orbit has
  compact closure, so `U ^ (φ k) x` has a convergent subsequence and the gaps
  `φ (k + 1) - φ k` give return times `n` with `U ^ n x` near `x`.
* The bridge to almost periodicity (Bohr 1947; Poincaré 1890) is that a finite conservative
  whole returns near its initial state. Almost periodicity of the orbit is a stronger statement:
  every finite block of the orbit recurs, simultaneously for every continuous readout. That is
  not proved here; only the single-state, single-readout recurrence is.
* For an infinite whole the compactness fails and permanent leak is possible. The bridges for
  the infinite case are the coupled-oscillator bath of Ford, Kac and Mazur, J. Math. Phys. 6,
  504 (1965), doi 10.1063/1.1704304, and Lamb's string, Proc. London Math. Soc. 32, 208 (1900),
  doi 10.1112/plms/s1-32.1.208. Neither is formalised in this module.
-/

namespace Unification.ShadowLeak

open Filter Metric Set
open scoped Topology

section Recurrence

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Every power of a linear isometry is a linear isometry. -/
private theorem isometry_pow (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖) (m : ℕ) (y : V) :
    ‖(U ^ m) y‖ = ‖y‖ := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, hU, ih]

/-- Iterating a return `U ^ n x ≈ x` `m` times costs at most `m` times the error. -/
private theorem iterated_return (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖) (x : V) (m n : ℕ) :
    ‖(U ^ (m * n)) x - x‖ ≤ m * ‖(U ^ n) x - x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (U ^ ((m + 1) * n)) x - x =
        (U ^ (m * n)) ((U ^ n) x - x) + ((U ^ (m * n)) x - x) := by
      have hpow : U ^ ((m + 1) * n) = (U ^ (m * n)) * (U ^ n) := by
        rw [add_mul, one_mul, pow_add]
      rw [hpow, mul_apply_eq_comp, map_sub]
      -- `f (Uⁿ x) - x = (f (Uⁿ x) - f x) + (f x - x)`
      generalize (U ^ (m * n)) ((U ^ n) x) = a at *
      generalize (U ^ (m * n)) x = b at *
      change a - x = a - b + (b - x)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b),
        neg_add_cancel, zero_add]
    calc ‖(U ^ ((m + 1) * n)) x - x‖
        = ‖(U ^ (m * n)) ((U ^ n) x - x) + ((U ^ (m * n)) x - x)‖ := by rw [hsplit]
      _ ≤ ‖(U ^ (m * n)) ((U ^ n) x - x)‖ + ‖(U ^ (m * n)) x - x‖ := norm_add_le _ _
      _ = ‖(U ^ n) x - x‖ + ‖(U ^ (m * n)) x - x‖ := by
          rw [isometry_pow U hU (m * n) ((U ^ n) x - x)]
      _ ≤ ‖(U ^ n) x - x‖ + (m : ℝ) * ‖(U ^ n) x - x‖ := add_le_add le_rfl ih
      _ = (↑(m + 1) : ℝ) * ‖(U ^ n) x - x‖ := by rw [Nat.cast_succ]; ring

/-- A linear isometry whose orbit stays in a compact set returns to its start at arbitrarily
late times. Only the compactness of an invariant set matters, not the linearity of `U` beyond
`‖U y‖ = ‖y‖`; `s` may be a closed ball or a compact energy shell. -/
theorem returns_frequently_of_isCompact {s : Set V} (hs : IsCompact s) (U : V →L[𝕜] V)
    (hU : ∀ y, ‖U y‖ = ‖y‖) (x : V) (hx : ∀ n, (U ^ n) x ∈ s) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n, N ≤ n ∧ ‖(U ^ n) x - x‖ < ε := by
  -- A tolerance for one gap, to be iterated `N` times.
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (N : ℝ) * δ < ε := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact ⟨1, one_pos, by simpa [h] using hε⟩
    · refine ⟨ε / (2 * N), by positivity, ?_⟩
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      have : (N : ℝ) * (ε / (2 * N)) = ε / 2 := by field_simp
      linarith
  -- The orbit lies in `s`, so a subsequence `φ` of it converges.
  obtain ⟨a, -, φ, hφ, hlim⟩ := hs.tendsto_subseq (fun n => hx n)
  have hsucc : Tendsto (fun k => (U ^ (φ (k + 1))) x) atTop (𝓝 a) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hgap : Tendsto (fun k => ‖(U ^ (φ (k + 1))) x - (U ^ (φ k)) x‖) atTop (𝓝 0) := by
    simpa using (hsucc.sub hlim).norm
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hgap) δ hδ0
  -- The gap between two consecutive subsequence times is a return time.
  set n : ℕ := φ (K + 1) - φ K
  have hφlt : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
  have hadd : φ K + n = φ (K + 1) := Nat.add_sub_of_le hφlt.le
  have hgapn : ‖(U ^ n) x - x‖ < δ := by
    have hconv : (U ^ (φ K)) ((U ^ n) x - x) =
        (U ^ (φ (K + 1))) x - (U ^ (φ K)) x := by
      rw [map_sub, ← mul_apply_eq_comp, ← pow_add, hadd]
    have hclose : ‖(U ^ (φ (K + 1))) x - (U ^ (φ K)) x‖ < δ := by
      have hdist := hK K le_rfl
      simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hdist
    rw [← isometry_pow U hU, hconv]
    exact hclose
  refine ⟨N * n, Nat.le_mul_of_pos_right N (Nat.sub_pos_of_lt hφlt), ?_⟩
  have hiter := iterated_return U hU x N n
  have hmul : (N : ℝ) * ‖(U ^ n) x - x‖ < ε := by
    have hle : ‖(U ^ n) x - x‖ ≤ δ := le_of_lt hgapn
    have hN : (N : ℝ) * ‖(U ^ n) x - x‖ ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    exact lt_of_le_of_lt hN hδ
  exact lt_of_le_of_lt hiter hmul

/-- A linear isometry of a proper space returns every state to itself at arbitrarily late times:
the orbit is confined to a compact ball. In particular this holds in a finite-dimensional space
(`FiniteDimensional.proper_real`). -/
theorem orbit_returns_frequently [ProperSpace V] (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖) (x : V)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ n, N ≤ n ∧ ‖(U ^ n) x - x‖ < ε :=
  returns_frequently_of_isCompact (isCompact_closedBall 0 ‖x‖) U hU x (fun n => by
    rw [mem_closedBall']
    calc
      dist (0 : V) ((U ^ n) x) = ‖(U ^ n) x‖ := by rw [dist_eq_norm, zero_sub, norm_neg]
      _ = ‖x‖ := isometry_pow U hU n x
      _ ≤ ‖x‖ := le_rfl) hε N

/-- The same with a compact ambient space, which needs no norm on `V` beyond the isometry. -/
theorem orbit_returns_frequently_of_compactSpace [CompactSpace V] (U : V →L[𝕜] V)
    (hU : ∀ y, ‖U y‖ = ‖y‖) (x : V) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n, N ≤ n ∧ ‖(U ^ n) x - x‖ < ε :=
  returns_frequently_of_isCompact isCompact_univ U hU x (fun _ => mem_univ _) hε N

/-- The return times of a linear isometry on a proper space form an infinite set. -/
theorem orbit_returns_infinitely [ProperSpace V] (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖) (x : V)
    {ε : ℝ} (hε : 0 < ε) : {n : ℕ | ‖(U ^ n) x - x‖ < ε}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨n, hn, hmem⟩ := orbit_returns_frequently U hU x hε (M + 1)
  have : n ≤ M := hM hmem
  omega

/-- **A finite conservative whole cannot leak permanently.** For a unitary or orthogonal
operator `U` on a proper (in particular finite-dimensional) inner-product space, any continuous
linear readout `P` (an orthogonal projection is one) and any state `x`, the shadow energy
`‖P (U ^ n x)‖²` returns within `ε` of its initial value `‖P x‖²` at arbitrarily late times `n`. -/
theorem finite_whole_shadow_recurrence [ProperSpace V] (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖)
    (P : V →L[𝕜] W) (x : V) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n, N ≤ n ∧ |‖P ((U ^ n) x)‖ ^ 2 - ‖P x‖ ^ 2| < ε := by
  have hcont : Continuous fun y : V => ‖P y‖ ^ 2 := (P.continuous.norm).pow 2
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))) ε hε
  obtain ⟨n, hn, hret⟩ := orbit_returns_frequently U hU x hδ0 N
  refine ⟨n, hn, ?_⟩
  rw [← Real.dist_eq]
  exact hδ (by rwa [← dist_eq_norm] at hret)

/-- Infinitely many return times: for every `N` there is `n ≥ N` with the shadow energy within
`ε` of its initial value. -/
theorem finite_whole_shadow_recurrence_infinitely [ProperSpace V] (U : V →L[𝕜] V)
    (hU : ∀ y, ‖U y‖ = ‖y‖) (P : V →L[𝕜] W) (x : V) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | |‖P ((U ^ n) x)‖ ^ 2 - ‖P x‖ ^ 2| < ε}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨n, hn, hmem⟩ := finite_whole_shadow_recurrence U hU P x hε (M + 1)
  have : n ≤ M := hM hmem
  omega

/-- **No permanent leak.** There is no amount `δ > 0` of shadow energy that is gone from some
time on: no `δ > 0` and `N` with `‖P (U ^ n x)‖² ≤ ‖P x‖² - δ` for all `n ≥ N`. -/
theorem finite_whole_no_permanent_leak [ProperSpace V] (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖)
    (P : V →L[𝕜] W) (x : V) :
    ¬ ∃ δ, 0 < δ ∧ ∃ N, ∀ n ≥ N, ‖P ((U ^ n) x)‖ ^ 2 ≤ ‖P x‖ ^ 2 - δ := by
  rintro ⟨δ, hδ0, N, hN⟩
  obtain ⟨n, hn, hn'⟩ := finite_whole_shadow_recurrence U hU P x hδ0 N
  rw [abs_lt] at hn'
  linarith [hN n hn]

#print axioms isometry_pow
#print axioms iterated_return
#print axioms returns_frequently_of_isCompact
#print axioms orbit_returns_frequently
#print axioms orbit_returns_frequently_of_compactSpace
#print axioms orbit_returns_infinitely
#print axioms finite_whole_shadow_recurrence
#print axioms finite_whole_shadow_recurrence_infinitely
#print axioms finite_whole_no_permanent_leak

end Recurrence

section Orthogonal

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Orthogonal projection onto a subspace of a finite-dimensional inner-product space, as an
operator on the whole space. Finite dimensionality makes `K` complete, so this is
`K.starProjection`, that is `K.subtypeL ∘L K.orthogonalProjectionOnto`. -/
noncomputable def finiteShadow [FiniteDimensional 𝕜 V] (K : Submodule 𝕜 V) : V →L[𝕜] V := by
  haveI : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  exact K.starProjection

theorem finiteShadow_mem [FiniteDimensional 𝕜 V] (K : Submodule 𝕜 V) (y : V) :
    finiteShadow K y ∈ K := by
  have : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  simp [finiteShadow, K.starProjection_apply_mem y]

theorem finiteShadow_sub_mem_orthogonal [FiniteDimensional 𝕜 V] (K : Submodule 𝕜 V) (y : V) :
    y - finiteShadow K y ∈ Kᗮ := by
  have : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  simp [finiteShadow, K.sub_starProjection_mem_orthogonal y]

/-- The shadow as an orthogonal projection onto a submodule `K`. The readout is `finiteShadow K`,
the orthogonal projection of `V` onto `K`. -/
theorem finite_whole_shadow_recurrence_orthogonal [ProperSpace V] [FiniteDimensional 𝕜 V]
    (U : V →L[𝕜] V) (hU : ∀ y, ‖U y‖ = ‖y‖) (K : Submodule 𝕜 V) (x : V)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n, N ≤ n ∧ |‖finiteShadow K ((U ^ n) x)‖ ^ 2 - ‖finiteShadow K x‖ ^ 2| < ε :=
  finite_whole_shadow_recurrence U hU (finiteShadow K) x hε N

#print axioms finiteShadow_mem
#print axioms finiteShadow_sub_mem_orthogonal
#print axioms finite_whole_shadow_recurrence_orthogonal

end Orthogonal

end Unification.ShadowLeak
