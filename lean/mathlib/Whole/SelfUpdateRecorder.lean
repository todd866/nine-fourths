import Whole.RecordMatch

/-!
# Self-Update Recorder Lower Bound on a Reachable Open Neighborhood

This module proves a lower bound on any quadratic self-update recorder that matches
the finite-cut Navier–Stokes self-interaction `u ↦ resolvedVertex K u u` on a
nonempty open set of resolved states.

## Epistemic Scope
Every theorem in this module is a statement about finite Fourier cuts
(`resolvedVelocities K`, `resolvedVertex K`) and exact quadratic recorders
(`SelfUpdateRecorder K m`). State reachability enters explicitly as the hypothesis
that the recorder agrees with `u ↦ resolvedVertex K u u` on a nonempty open set
`U ⊆ resolvedVelocities K`, and the Kolmogorov `Re^(9/4)` corollary enters explicitly
through the K41 cutoff `k41Cutoff c₀ Re`. No physical postulate about continuum
Navier–Stokes dynamics or real-world trajectory reachability is assumed globally.

## Proof Mechanism
Working over `ℝ`, the mixed second difference
`Δ₂(F; u, h, k) = F (u + h + k) - F (u + h) - F (u + k) + F u`
at a point `u ∈ U` with small scaled perturbations `t • h, t • k` stays inside `U`
for some `t ≠ 0` by continuity of addition and scalar multiplication.
By bilinearity and symmetry of `resolvedVertex K`, the left-hand side recovers
`(2 : ℝ) • resolvedVertex K (t • h) (t • k)`. Each of the `m` recorded scalar
products `(left i u) * (right i u)` contributes two separated bilinear terms
`(left i h) * (right i k) + (left i k) * (right i h)`. Cancelling `t * t ≠ 0`
yields a division-free `2 • resolvedVertex K h k` identity for all `h, k`, which
embeds `resolvedVertex K` into `channelProduct (Fin (2 * m))`. Applying
`vertex_separated_lower` gives `retainedCount K ≤ 2 * m`.
-/

namespace Whole
open scoped BigOperators
open Filter Topology

/-- A self-update recorder on the resolved velocity cut `resolvedVelocities K` using
`m` products of pairs of real linear forms followed by a real linear decoder. -/
structure SelfUpdateRecorder (K m : ℕ) where
  /-- Left linear forms feeding the `m` scalar product channels. -/
  left : resolvedVelocities K →ₗ[ℝ] (Fin m → ℝ)
  /-- Right linear forms feeding the `m` scalar product channels. -/
  right : resolvedVelocities K →ₗ[ℝ] (Fin m → ℝ)
  /-- Linear decoder from the `m` product channel outputs back to `resolvedVelocities K`. -/
  decode : (Fin m → ℝ) →ₗ[ℝ] resolvedVelocities K

/-- Evaluate a self-update recorder on a single resolved velocity state `u`. -/
def SelfUpdateRecorder.eval {K m : ℕ} (R : SelfUpdateRecorder K m)
    (u : resolvedVelocities K) : resolvedVelocities K :=
  R.decode (channelProduct (Fin m) (R.left u) (R.right u))

/-- Mixed second difference `F (u + h + k) - F (u + h) - F (u + k) + F u` on
`resolvedVelocities K`. -/
noncomputable def mixedSecondDiff {K : ℕ} (F : resolvedVelocities K → resolvedVelocities K)
    (u h k : resolvedVelocities K) : resolvedVelocities K :=
  F (u + h + k) - F (u + h) - F (u + k) + F u

/-! ### Symmetry and real bilinearity of `resolvedVertex` -/

theorem cubeFlux_swap {K : ℕ} (u v : FourierTable K) (k : CubeMode K) (i j : Fin 3) :
    cubeFlux v u k i j = cubeFlux u v k j i := by
  unfold cubeFlux
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [add_comm q.val p.val, mul_comm (v q i) (u p j)]

theorem equalTimeVertex_symm {K : ℕ} (u v : FourierTable K) :
    equalTimeVertex u v = equalTimeVertex v u := by
  funext k
  unfold equalTimeVertex
  refine congrArg (lerayMode k.val) ?_
  funext j
  refine congrArg (fun t => Complex.I * t) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cubeFlux_swap u v k i j, cubeFlux_swap u v k j i, add_comm]

theorem equalTimeVertex_smul_left {K : ℕ} (r : ℝ) (u v : FourierTable K) :
    equalTimeVertex (r • u) v = r • equalTimeVertex u v := by
  have hflux (k : CubeMode K) (i j : Fin 3) :
      cubeFlux (r • u) v k i j = (r : ℂ) * cubeFlux u v k i j := by
    unfold cubeFlux
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp [Complex.real_smul, mul_assoc]
    · simp
  funext k j
  simp only [equalTimeVertex, lerayMode, hflux, Pi.smul_apply, Complex.real_smul]
  have hsum :
      ∀ a : Fin 3,
        (∑ i : Fin 3, (k.val i : ℂ) *
          ((r : ℂ) * cubeFlux u v k i a + (r : ℂ) * cubeFlux u v k a i)) =
          (r : ℂ) * ∑ i : Fin 3, (k.val i : ℂ) * (cubeFlux u v k i a + cubeFlux u v k a i) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [hsum]
  have hpull : ∀ F : Fin 3 → ℂ,
      (∑ i : Fin 3, (k.val i : ℂ) * (Complex.I * ((r : ℂ) * F i))) =
        (r : ℂ) * ∑ i : Fin 3, (k.val i : ℂ) * (Complex.I * F i) := by
    intro F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hpull]
  ring

theorem resolvedVertex_symm {K : ℕ} (u v : resolvedVelocities K) :
    resolvedVertex K u v = resolvedVertex K v u :=
  Subtype.ext (equalTimeVertex_symm u.val v.val)

theorem resolvedVertex_add_left {K : ℕ} (u u' v : resolvedVelocities K) :
    resolvedVertex K (u + u') v = resolvedVertex K u v + resolvedVertex K u' v :=
  Subtype.ext (equalTime_add_left u.val u'.val v.val)

theorem resolvedVertex_add_right {K : ℕ} (u v v' : resolvedVelocities K) :
    resolvedVertex K u (v + v') = resolvedVertex K u v + resolvedVertex K u v' :=
  Subtype.ext (equalTime_add_right u.val v.val v'.val)

theorem resolvedVertex_smul_left {K : ℕ} (r : ℝ) (u v : resolvedVelocities K) :
    resolvedVertex K (r • u) v = r • resolvedVertex K u v :=
  Subtype.ext (equalTimeVertex_smul_left r u.val v.val)

theorem resolvedVertex_smul_right {K : ℕ} (r : ℝ) (u v : resolvedVelocities K) :
    resolvedVertex K u (r • v) = r • resolvedVertex K u v := by
  rw [resolvedVertex_symm, resolvedVertex_smul_left, resolvedVertex_symm]

/-! ### Mixed second differences of the self-update and of a recorder -/

/-- The mixed second difference of `u ↦ resolvedVertex K u u` recovers
`2 • resolvedVertex K h k` without dividing by `2`. -/
theorem mixedSecondDiff_resolvedVertex {K : ℕ} (u h k : resolvedVelocities K) :
    mixedSecondDiff (fun v => resolvedVertex K v v) u h k =
      (2 : ℝ) • resolvedVertex K h k := by
  unfold mixedSecondDiff
  simp only [resolvedVertex_add_left, resolvedVertex_add_right]
  rw [resolvedVertex_symm k h, two_smul ℝ]
  abel

/-- The mixed second difference of a self-update recorder with `m` bilinear product
channels yields the linear decoding of `left h * right k + left k * right h`. -/
theorem mixedSecondDiff_recorder {K m : ℕ} (R : SelfUpdateRecorder K m)
    (u h k : resolvedVelocities K) :
    mixedSecondDiff R.eval u h k =
      R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
        channelProduct (Fin m) (R.left k) (R.right h)) := by
  unfold mixedSecondDiff SelfUpdateRecorder.eval
  rw [← map_sub, ← map_sub, ← map_add]
  congr 1
  funext i
  simp only [channelProduct, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, map_add]
  ring

/-- Open-set reachability scaling lemma: for any open neighborhood `U` of `u` and any
directions `h, k`, there exists `t ≠ 0` such that `u + t • h`, `u + t • k`, and
`u + t • h + t • k` all remain in `U`. -/
theorem exists_nonzero_scale_mem_open {K : ℕ} {U : Set (resolvedVelocities K)}
    (hU : IsOpen U) {u : resolvedVelocities K} (hu : u ∈ U)
    (h k : resolvedVelocities K) :
    ∃ t : ℝ, t ≠ 0 ∧ u + t • h ∈ U ∧ u + t • k ∈ U ∧ u + t • h + t • k ∈ U := by
  have hc1 : Continuous (fun t : ℝ => u + t • h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc2 : Continuous (fun t : ℝ => u + t • k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc3 : Continuous (fun t : ℝ => u + t • h + t • k) :=
    hc1.add (continuous_id.smul continuous_const)
  have hmem1 : (fun t : ℝ => u + t • h) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hc1).mem_nhds (by simpa using hu)
  have hmem2 : (fun t : ℝ => u + t • k) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hc2).mem_nhds (by simpa using hu)
  have hmem3 : (fun t : ℝ => u + t • h + t • k) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hc3).mem_nhds (by simpa using hu)
  have hinter :
      ((fun t : ℝ => u + t • h) ⁻¹' U ∩
        ((fun t : ℝ => u + t • k) ⁻¹' U ∩
          (fun t : ℝ => u + t • h + t • k) ⁻¹' U)) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hmem1 (Filter.inter_mem hmem2 hmem3)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hinter
  refine ⟨ε / 2, by linarith, ?_⟩
  have hdist : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨h1, h2, h3⟩ := hball hdist
  exact ⟨h1, h2, h3⟩

/-- If a self-update recorder agrees with `u ↦ resolvedVertex K u u` on a nonempty open
set of resolved states, then the division-free polarized identity
`(2 : ℝ) • resolvedVertex K h k = R.decode (left h * right k + left k * right h)`
holds globally for all `h, k : resolvedVelocities K`. -/
theorem self_update_recorder_polarized_eq {K m : ℕ} (R : SelfUpdateRecorder K m)
    {U : Set (resolvedVelocities K)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R.eval v = resolvedVertex K v v)
    (h k : resolvedVelocities K) :
    (2 : ℝ) • resolvedVertex K h k =
      R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
        channelProduct (Fin m) (R.left k) (R.right h)) := by
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_nonzero_scale_mem_open hUopen hu h k
  have hdiff :
      mixedSecondDiff (fun v => resolvedVertex K v v) u (t • h) (t • k) =
        mixedSecondDiff R.eval u (t • h) (t • k) := by
    unfold mixedSecondDiff
    rw [hagree _ h3, hagree _ h1, hagree _ h2, hagree _ hu]
  rw [mixedSecondDiff_resolvedVertex, mixedSecondDiff_recorder] at hdiff
  have hlhs :
      (2 : ℝ) • resolvedVertex K (t • h) (t • k) =
        (t * t) • ((2 : ℝ) • resolvedVertex K h k) := by
    rw [resolvedVertex_smul_left, resolvedVertex_smul_right, smul_smul, smul_smul, smul_smul]
    exact congrArg (· • resolvedVertex K h k) (by ring)
  have hrhs :
      R.decode (channelProduct (Fin m) (R.left (t • h)) (R.right (t • k)) +
          channelProduct (Fin m) (R.left (t • k)) (R.right (t • h))) =
        (t * t) • R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
          channelProduct (Fin m) (R.left k) (R.right h)) := by
    rw [← map_smul]
    refine congrArg R.decode ?_
    funext i
    simp only [channelProduct, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_smul]
    ring
  calc
    (2 : ℝ) • resolvedVertex K h k
        = ((t * t)⁻¹ * (t * t)) • ((2 : ℝ) • resolvedVertex K h k) := by
            rw [inv_mul_cancel₀ (mul_ne_zero ht ht), one_smul]
    _ = (t * t)⁻¹ • ((t * t) • ((2 : ℝ) • resolvedVertex K h k)) := by
            rw [← smul_smul]
    _ = (t * t)⁻¹ • ((t * t) • R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
          channelProduct (Fin m) (R.left k) (R.right h))) := by
            rw [← hlhs, ← hrhs, hdiff]
    _ = ((t * t)⁻¹ * (t * t)) • R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
          channelProduct (Fin m) (R.left k) (R.right h)) := by
            rw [smul_smul]
    _ = R.decode (channelProduct (Fin m) (R.left h) (R.right k) +
          channelProduct (Fin m) (R.left k) (R.right h)) := by
            rw [inv_mul_cancel₀ (mul_ne_zero ht ht), one_smul]

/-- Every self-update recorder agreeing with `u ↦ resolvedVertex K u u` on a nonempty
open set induces an exact separated-product restriction of `resolvedVertex K` into
`2 * m` scalar product channels. -/
theorem self_update_recorder_restriction {K m : ℕ} (R : SelfUpdateRecorder K m)
    {U : Set (resolvedVelocities K)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R.eval v = resolvedVertex K v v) :
    RecordRestriction (resolvedVertex K) (channelProduct (Fin (2 * m))) := by
  have hsum : RecordRestriction (resolvedVertex K) (channelProduct (Fin m ⊕ Fin m)) := by
    let P : resolvedVelocities K →ₗ[ℝ] (Fin m ⊕ Fin m → ℝ) :=
      { toFun := fun h x => Sum.elim (R.left h) (R.right h) x
        map_add' := fun a b => by
          funext x
          cases x <;> simp
        map_smul' := fun r a => by
          funext x
          cases x <;> simp }
    let Q : resolvedVelocities K →ₗ[ℝ] (Fin m ⊕ Fin m → ℝ) :=
      { toFun := fun k x => Sum.elim (R.right k) (R.left k) x
        map_add' := fun a b => by
          funext x
          cases x <;> simp
        map_smul' := fun r a => by
          funext x
          cases x <;> simp }
    let merge : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun z i => z (Sum.inl i) + z (Sum.inr i)
        map_add' := fun a b => by
          funext i
          simp only [Pi.add_apply]
          ring
        map_smul' := fun r a => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let D : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] resolvedVelocities K :=
      ((2 : ℝ)⁻¹ • R.decode).comp merge
    refine ⟨P, Q, D, fun h k => ?_⟩
    have hmerge :
        merge (channelProduct (Fin m ⊕ Fin m) (P h) (Q k)) =
          channelProduct (Fin m) (R.left h) (R.right k) +
            channelProduct (Fin m) (R.left k) (R.right h) := by
      funext i
      simp only [merge, LinearMap.coe_mk, AddHom.coe_mk, channelProduct, Pi.mul_apply,
        Pi.add_apply, P, Q, Sum.elim_inl, Sum.elim_inr]
      ring
    have hpol := self_update_recorder_polarized_eq R hUopen hUne hagree h k
    change resolvedVertex K h k = (2 : ℝ)⁻¹ • R.decode (merge (channelProduct _ (P h) (Q k)))
    rw [hmerge, ← hpol, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    simp [two_mul]
  exact record_restriction_trans hsum (record_reindex (Fintype.equivFinOfCardEq hcard))

/-- **Self-update recorder lower bound:** If a quadratic recorder using `m` products of
pairs of linear forms with linear decoding agrees with `u ↦ resolvedVertex K u u` on a
nonempty open set of resolved states (explicit state reachability hypothesis), then
`retainedCount K ≤ 2 * m`. -/
theorem self_update_recorder_lower {K m : ℕ} (R : SelfUpdateRecorder K m)
    {U : Set (resolvedVelocities K)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R.eval v = resolvedVertex K v v) :
    retainedCount K ≤ 2 * m :=
  vertex_separated_lower (self_update_recorder_restriction R hUopen hUne hagree)

/-! ### Corollary at the K41 cutoff: `m ≥ c Re^(9/4) / 2` -/

/-- Exact cubic lower bound on `retainedCount K`: for `2 ≤ K`, `K ^ 3 / 8 ≤ retainedCount K`. -/
theorem retainedCount_ge_cube_div_eight {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) ^ 3 / 8 ≤ (retainedCount K : ℝ) := by
  have h1 : K ≤ 4 * (2 * ((K - 1) / 4) + 1) := by omega
  have h2 : K ≤ 2 * (K / 2) + 1 := by omega
  have h3 : K ≤ 2 * (2 * (K / 2)) := by omega
  have h12 : K * K ≤ (4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1) :=
    Nat.mul_le_mul h1 h2
  have h123 : K * K * K ≤
      ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) :=
    Nat.mul_le_mul h12 h3
  have hnat : K ^ 3 ≤ 8 * retainedCount K := by
    have hpow : K ^ 3 = K * K * K := by ring
    have hrhs :
        ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) =
          8 * retainedCount K := by
      unfold retainedCount
      ring
    linarith
  have hreal : (K : ℝ) ^ 3 ≤ 8 * (retainedCount K : ℝ) := by exact_mod_cast hnat
  linarith

/-- Explicit lower bound at the K41 cutoff `K = k41Cutoff c₀ Re = ⌊c₀ Re^(3/4)⌋₊`:
whenever `2 ≤ c₀ Re^(3/4)`, any `m`-product self-update recorder matching
`u ↦ resolvedVertex K u u` on a nonempty open set satisfies
`m ≥ (c₀ ^ 3 / 64) * Re ^ (9 / 4) / 2`. -/
theorem self_update_recorder_k41_lower {c₀ Re : ℝ} (_hc₀ : 0 < c₀) (hRe : 0 < Re)
    (hK2 : 2 ≤ c₀ * Re ^ (3 / 4 : ℝ)) {m : ℕ}
    (R : SelfUpdateRecorder (k41Cutoff c₀ Re) m)
    {U : Set (resolvedVelocities (k41Cutoff c₀ Re))} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hagree : ∀ v ∈ U, R.eval v = resolvedVertex (k41Cutoff c₀ Re) v v) :
    (c₀ ^ 3 / 64) * Re ^ (9 / 4 : ℝ) / 2 ≤ (m : ℝ) := by
  let K : ℕ := k41Cutoff c₀ Re
  have hK_ge2 : 2 ≤ K := Nat.le_floor hK2
  have hK_gt : c₀ * Re ^ (3 / 4 : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_real_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  have hhalf : c₀ * Re ^ (3 / 4 : ℝ) / 2 ≤ (K : ℝ) := by linarith
  have hhalf_nonneg : 0 ≤ c₀ * Re ^ (3 / 4 : ℝ) / 2 := by linarith
  have hcube_pow : (c₀ * Re ^ (3 / 4 : ℝ) / 2) ^ 3 ≤ (K : ℝ) ^ 3 :=
    pow_le_pow_left₀ hhalf_nonneg hhalf 3
  have hrpow94 : (Re ^ (3 / 4 : ℝ)) ^ 3 = Re ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRe.le]
    norm_num
  have hcube_eq : (c₀ * Re ^ (3 / 4 : ℝ) / 2) ^ 3 = (c₀ ^ 3 / 8) * Re ^ (9 / 4 : ℝ) := by
    calc
      (c₀ * Re ^ (3 / 4 : ℝ) / 2) ^ 3 = (c₀ ^ 3 / 8) * (Re ^ (3 / 4 : ℝ)) ^ 3 := by ring
      _ = (c₀ ^ 3 / 8) * Re ^ (9 / 4 : ℝ) := by rw [hrpow94]
  have hdiv8 : (c₀ ^ 3 / 64) * Re ^ (9 / 4 : ℝ) ≤ (K : ℝ) ^ 3 / 8 := by
    rw [hcube_eq] at hcube_pow
    linarith
  have hret : (c₀ ^ 3 / 64) * Re ^ (9 / 4 : ℝ) ≤ (retainedCount K : ℝ) :=
    hdiv8.trans (retainedCount_ge_cube_div_eight hK_ge2)
  have h2m : (retainedCount K : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast self_update_recorder_lower R hUopen hUne hagree
  linarith

/-- Existential K41 corollary: for every `c₀ > 0`, there is an explicit constant `c > 0`
(namely `c₀ ^ 3 / 64`) such that at `K = k41Cutoff c₀ Re` with `2 ≤ c₀ Re^(3/4)`,
every `m`-product self-update recorder agreeing with `resolvedVertex K` on a nonempty
open set satisfies `c * Re ^ (9 / 4) / 2 ≤ m`. -/
theorem self_update_recorder_k41_exists_const {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Re : ℝ}, 0 < Re → 2 ≤ c₀ * Re ^ (3 / 4 : ℝ) →
        ∀ {m : ℕ} (R : SelfUpdateRecorder (k41Cutoff c₀ Re) m)
          {U : Set (resolvedVelocities (k41Cutoff c₀ Re))},
          IsOpen U → U.Nonempty →
          (∀ v ∈ U, R.eval v = resolvedVertex (k41Cutoff c₀ Re) v v) →
          c * Re ^ (9 / 4 : ℝ) / 2 ≤ (m : ℝ) :=
  ⟨c₀ ^ 3 / 64, by positivity, fun {_Re} hRe hK2 {_m} R {_U} hUopen hUne hagree =>
    self_update_recorder_k41_lower hc₀ hRe hK2 R hUopen hUne hagree⟩

end Whole
