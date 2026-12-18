import Unification.OscillatorNavierStokes.DenseBath
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The solenoidal real sector is invariant

`GalerkinWhole.PhysicalPath` asks that the resolved field stay solenoidal (`k · ûₖ = 0`) and real
(`û₋ₖ = conj ûₖ`). Here both are proved from the initial data, for baths with the symmetry of a real
field.

## What is proved

* `contDiff_galerkinF`, `galerkinF_lipschitzOnWith`: the triad nonlinearity of the Galerkin whole is
  smooth, so Lipschitz on every closed ball.
* `ode_unique`: on a proper (for example finite-dimensional) space, two global solutions of `ẋ = V(x)` with a `C¹` field
  `V` that agree at one time agree at all times (`ODE_solution_unique_of_mem_Icc` on a ball holding
  both).
* `isWholeSolution_iff`, `contDiff_wholeField`: a solution of the Galerkin whole is a solution of one
  autonomous `C¹` ODE on the product of resolved and bath amplitudes.
* `navierQuad_reflField`: the triad term commutes with the conjugate reflection
  `û ↦ (k ↦ conj û₋ₖ)`.
* `IsWholeSolution.reflect`: under `SymmetricBath` (`ω₋ₖ = -ωₖ`, `Ω₋ₖ,σⱼ = -Ωₖⱼ`,
  `c₋ₖ,σⱼ = conj cₖⱼ` for an involution `σ` of the bath), the conjugate reflection of a solution,
  with bath `b̃ₖⱼ = -conj b₋ₖ,σⱼ`, is again a solution.
* `real_of_symmetric`: so a solution whose initial resolved field is real and whose initial bath is
  fixed by that reflection stays real (uniqueness).
* `incomp_of_initial`: the divergences `k · ûₖ` and `k · bₖⱼ` obey a linear conservative whole
  with no nonlinearity, so they keep their initial energy; from solenoidal initial data they stay
  zero. No symmetry is needed for this part.
* `physicalPath_of_symmetric`, `physicalPath_of_empty_bath`: **solenoidal real initial data and an
  empty bath give a `PhysicalPath`, for every symmetric bath.**
* `viscousLattice_symmetric`: the concrete lattice baths of `DenseBath` are symmetric, with
  `σ = Fin.rev` (`j ↦ -j`).
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Set Unification.Triads
open scoped Topology ComplexConjugate NNReal

/-! ## Uniqueness for `C¹` autonomous fields -/

/-- **Uniqueness of global solutions of a `C¹` autonomous ODE** on a proper space (for example a
finite-dimensional one). -/
theorem ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {V : E → E} (hV : ContDiff ℝ 1 V) {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) {t₀ : ℝ} (h0 : f t₀ = g t₀) : f = g := by
  funext t
  set A := min t t₀ - 1 with hA
  set B := max t t₀ + 1 with hB
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  obtain ⟨Rf, hRf⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    hfc.continuousOn
  obtain ⟨Rg, hRg⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    hgc.continuousOn
  set R := max Rf Rg
  obtain ⟨K, hK⟩ := hV.contDiffOn.exists_lipschitzOnWith (s := Metric.closedBall 0 R)
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have hmem : ∀ s ∈ Ioo A B, f s ∈ Metric.closedBall 0 R ∧ g s ∈ Metric.closedBall 0 R :=
    fun s hs => ⟨mem_closedBall_zero_iff.mpr ((hRf s (Ioo_subset_Icc_self hs)).trans
      (le_max_left _ _)), mem_closedBall_zero_iff.mpr ((hRg s (Ioo_subset_Icc_self hs)).trans
      (le_max_right _ _))⟩
  have ht₀ : t₀ ∈ Ioo A B := ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have ht : t ∈ Icc A B := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => Metric.closedBall 0 R)
    (fun _ _ => hK) ht₀ hfc.continuousOn (fun s _ => hf s) (fun s hs => (hmem s hs).1)
    hgc.continuousOn (fun s _ => hg s) (fun s hs => (hmem s hs).2) h0 ht

/-! ## Smoothness of the triad term -/

variable {T : Truncation}

/-- The triad term as a continuous bilinear map. -/
def navierCLM (T : Truncation) : ModeField T →L[ℝ] ModeField T →L[ℝ] ModeField T :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (ModeField T →ₗ[ℝ] ModeField T) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      navierBilin T)

theorem navierCLM_apply (a b : ModeField T) : navierCLM T a b = navierQuad T a b := rfl

theorem contDiff_navierQuad_diag :
    ContDiff ℝ 1 fun m : ModeField T => navierQuad T m m :=
  (navierCLM T).contDiff.clm_apply contDiff_id

theorem contDiff_toField : ContDiff ℝ 1 (toField T) :=
  contDiff_pi.2 fun k => contDiff_pi.2 fun a => by
    unfold toField; exact contDiff_apply ℝ (fun _ => ℂ) (k, a)

theorem contDiff_ofField : ContDiff ℝ 1 (ofField T) :=
  contDiff_pi.2 fun p => by
    unfold ofField
    exact (contDiff_apply ℝ (fun _ => ℂ) p.2).comp (contDiff_apply ℝ (fun _ => Fin 3 → ℂ) p.1)

/-- The nonlinearity `x ↦ navierQuad(x, x)` of the Galerkin whole on resolved coordinates. -/
def galerkinF (T : Truncation) (x : Coord T → ℂ) : Coord T → ℂ :=
  ofField T (navierQuad T (toField T x) (toField T x))

theorem galerkinWhole_F {J : Type*} (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ) :
    (galerkinWhole T ω Ω c).F = galerkinF T := rfl

/-- The triad nonlinearity of the Galerkin whole is smooth. -/
theorem contDiff_galerkinF : ContDiff ℝ 1 (galerkinF T) := by
  unfold galerkinF
  exact contDiff_ofField.comp (contDiff_navierQuad_diag.comp contDiff_toField)

/-- The triad nonlinearity is Lipschitz on every closed ball. -/
theorem galerkinF_lipschitzOnWith (R : ℝ) :
    ∃ K, LipschitzOnWith K (galerkinF T) (Metric.closedBall 0 R) :=
  contDiff_galerkinF.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)

/-! ## The whole as one autonomous ODE -/

variable {J : Type*} [Fintype J]

/-- The vector field of a whole on (resolved, bath) amplitudes. -/
def wholeField {ι : Type*} (W : Whole ι J) (z : (ι → ℂ) × (ι → J → ℂ)) :
    (ι → ℂ) × (ι → J → ℂ) :=
  (fun k => -I * (W.ω k : ℂ) * z.1 k + W.F z.1 k - I * ∑ j, W.c k j * z.2 k j,
    fun k j => -I * (W.Ω k j : ℂ) * z.2 k j - I * conj (W.c k j) * z.1 k)

theorem isWholeSolution_iff {ι : Type*} [Fintype ι] (W : Whole ι J) (u : ℝ → ι → ℂ) (b : ℝ → ι → J → ℂ) :
    IsWholeSolution W u b ↔ ∀ t, HasDerivAt (fun s => (u s, b s)) (wholeField W (u t, b t)) t := by
  constructor
  · intro h t
    refine (hasDerivAt_pi.2 fun k => h.shadow t k).prodMk
      (hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun j => h.bath t k j)
  · intro h
    refine ⟨fun t k => ?_, fun t k j => ?_⟩
    · exact hasDerivAt_pi.1 (h t).fst k
    · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (h t).snd k) j

/-- The vector field of the Galerkin whole is smooth. -/
theorem contDiff_wholeField (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ) :
    ContDiff ℝ 1 (wholeField (galerkinWhole T ω Ω c)) := by
  have hF : ContDiff ℝ 1 fun z : (Coord T → ℂ) × (Coord T → J → ℂ) => galerkinF T z.1 :=
    contDiff_galerkinF.comp contDiff_fst
  unfold wholeField
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.2 fun k => ?_
    rw [galerkinWhole_F]
    have h1 : ContDiff ℝ 1 fun z : (Coord T → ℂ) × (Coord T → J → ℂ) => galerkinF T z.1 k :=
      (contDiff_apply ℝ (fun _ => ℂ) k).comp hF
    fun_prop
  · fun_prop

/-- Galerkin wholes solve the autonomous ODE uniquely. -/
theorem galerkinWhole_unique {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u u' : ℝ → Coord T → ℂ} {b b' : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b)
    (h' : IsWholeSolution (galerkinWhole T ω Ω c) u' b') {t₀ : ℝ} (hu : u t₀ = u' t₀)
    (hb : b t₀ = b' t₀) : u = u' ∧ b = b' := by
  have := ode_unique (contDiff_wholeField ω Ω c) ((isWholeSolution_iff _ _ _).1 h)
    ((isWholeSolution_iff _ _ _).1 h') (t₀ := t₀) (by rw [hu, hb])
  exact ⟨funext fun t => congrArg Prod.fst (congrFun this t),
    funext fun t => congrArg Prod.snd (congrFun this t)⟩

/-! ## Conjugate reflection -/

/-- The conjugate reflection `û ↦ (k ↦ conj û₋ₖ)` of a truncated field. -/
def reflField (u : ModeField T) : ModeField T := fun k => vecConj (u (T.neg k))

theorem isReal_iff_reflField (u : ModeField T) : IsReal T u ↔ reflField u = u := by
  constructor
  · intro h
    funext k
    rw [reflField, h k, vecConj_vecConj]
  · intro h k
    have := congrFun h (T.neg k)
    simp only [reflField, Truncation.neg_neg] at this
    exact this.symm

/-- **The triad term commutes with the conjugate reflection.** -/
theorem navierQuad_reflField (a b : ModeField T) (k : T.K) :
    navierQuad T (reflField a) (reflField b) k = vecConj (navierQuad T a b (T.neg k)) := by
  unfold navierQuad
  rw [Truncation.neg_val, leray_neg, vecConj_leray]
  congr 1
  unfold advectRaw
  conv_rhs => rw [vecConj_sum, ← Equiv.sum_comp T.negEquiv]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [vecConj_sum, ← Equiv.sum_comp T.negEquiv]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (vecConj (a (T.neg p)))) •
      vecConj (b (T.neg q)) else 0) =
    vecConj (if -p.1 + -q.1 = -k.1 then (Complex.I * kDot (-q.1) (a (T.neg p))) •
      b (T.neg q) else 0)
  have hiff : (-p.1 + -q.1 = -k.1) ↔ (p.1 + q.1 = k.1) := by
    constructor <;> intro h
    · ext j
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.neg_apply] at hj
      simp only [Pi.add_apply]
      omega
    · rw [← h, neg_add_rev, add_comm]
  by_cases hpq : p.1 + q.1 = k.1
  · simp only [hiff.mpr hpq, hpq, ↓reduceIte, kDot_neg, vecConj_smul, map_mul, Complex.conj_I,
      conj_kDot, map_neg]
    congr 1
    ring
  · simp only [mt hiff.mp hpq, hpq, ↓reduceIte, vecConj_zero]

/-- The conjugate reflection of resolved coordinates. -/
def reflState (x : Coord T → ℂ) : Coord T → ℂ := fun p => conj (x (T.neg p.1, p.2))

/-- The reflection of the bath: `b̃ₖⱼ = -conj b₋ₖ,σⱼ`. -/
def reflBath (σ : J → J) (y : Coord T → J → ℂ) : Coord T → J → ℂ :=
  fun p j => -conj (y (T.neg p.1, p.2) (σ j))

theorem toField_reflState (x : Coord T → ℂ) : toField T (reflState x) = reflField (toField T x) :=
  rfl

theorem isReal_iff_reflState (x : Coord T → ℂ) :
    IsReal T (toField T x) ↔ reflState x = x := by
  rw [isReal_iff_reflField, ← toField_reflState]
  exact ⟨fun h => by rw [← ofField_toField T (reflState x), h, ofField_toField],
    fun h => by rw [h]⟩

theorem galerkinF_reflState (x : Coord T → ℂ) (p : Coord T) :
    galerkinF T (reflState x) p = conj (galerkinF T x (T.neg p.1, p.2)) := by
  change navierQuad T (toField T (reflState x)) (toField T (reflState x)) p.1 p.2 = _
  rw [toField_reflState, navierQuad_reflField]
  rfl

/-- Bath data with the symmetry of a real field: an involution `σ` of the oscillators with
`ω₋ₖ = -ωₖ`, `Ω₋ₖ,σⱼ = -Ωₖⱼ` and `c₋ₖ,σⱼ = conj cₖⱼ`. -/
structure SymmetricBath (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ) (σ : J → J) :
    Prop where
  /-- `σ` is an involution. -/
  invol : Function.Involutive σ
  /-- Resolved frequencies are odd. -/
  freq_neg : ∀ k, ω (T.neg k) = -ω k
  /-- Bath frequencies are odd under `(k, j) ↦ (-k, σ j)`. -/
  bath_neg : ∀ k j, Ω (T.neg k) (σ j) = -Ω k j
  /-- Couplings are conjugated under `(k, j) ↦ (-k, σ j)`. -/
  coupling_neg : ∀ k j, c (T.neg k) (σ j) = conj (c k j)

theorem hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => conj (f s)) (conj f') t :=
  h.star

/-- **The conjugate reflection of a solution is a solution**, for symmetric bath data. -/
theorem IsWholeSolution.reflect {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ} {σ : J → J}
    (hS : SymmetricBath ω Ω c σ) {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) :
    IsWholeSolution (galerkinWhole T ω Ω c) (fun t => reflState (u t))
      (fun t => reflBath σ (b t)) := by
  refine ⟨fun t p => ?_, fun t p j => ?_⟩
  · have hd := hasDerivAt_conj (h.shadow t (T.neg p.1, p.2))
    refine hd.congr_deriv ?_
    change conj (-I * ((ω (T.neg p.1) : ℝ) : ℂ) * u t (T.neg p.1, p.2) +
        galerkinF T (u t) (T.neg p.1, p.2) -
        I * ∑ j, c (T.neg p.1) j * b t (T.neg p.1, p.2) j) =
      -I * ((ω p.1 : ℝ) : ℂ) * conj (u t (T.neg p.1, p.2)) + galerkinF T (reflState (u t)) p -
        I * ∑ j, c p.1 j * -conj (b t (T.neg p.1, p.2) (σ j))
    rw [galerkinF_reflState, hS.freq_neg]
    have hsum : ∑ j, c (T.neg p.1) j * b t (T.neg p.1, p.2) j =
        ∑ j, c (T.neg p.1) (σ j) * b t (T.neg p.1, p.2) (σ j) :=
      (Equiv.sum_comp (Function.Involutive.toPerm σ hS.invol) _).symm
    rw [hsum]
    simp only [hS.coupling_neg, map_sub, map_add, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_sum, Complex.conj_conj, ofReal_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  · have hd := (hasDerivAt_conj (h.bath t (T.neg p.1, p.2) (σ j))).neg
    refine hd.congr_deriv ?_
    change -conj (-I * ((Ω (T.neg p.1) (σ j) : ℝ) : ℂ) * b t (T.neg p.1, p.2) (σ j) -
        I * conj (c (T.neg p.1) (σ j)) * u t (T.neg p.1, p.2)) =
      -I * ((Ω p.1 j : ℝ) : ℂ) * -conj (b t (T.neg p.1, p.2) (σ j)) -
        I * conj (c p.1 j) * conj (u t (T.neg p.1, p.2))
    rw [hS.bath_neg, hS.coupling_neg]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
      ofReal_neg]
    ring

/-- **Reality is preserved.** For symmetric bath data, a solution whose initial resolved field is
real and whose initial bath is fixed by the reflection (for example an empty bath) stays real. -/
theorem real_of_symmetric {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ} {σ : J → J}
    (hS : SymmetricBath ω Ω c σ) {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hu0 : IsReal T (toField T (u 0)))
    (hb0 : reflBath σ (b 0) = b 0) (t : ℝ) : IsReal T (toField T (u t)) := by
  have := (galerkinWhole_unique (h.reflect hS) h (t₀ := 0)
    ((isReal_iff_reflState _).1 hu0) hb0).1
  exact (isReal_iff_reflState _).2 (congrFun this t)

/-! ## Incompressibility -/

/-- The divergence whole: `k · ûₖ` and `k · bₖⱼ` with the same frequencies and couplings and no
nonlinearity. -/
def divergenceWhole (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ) : Whole T.K J where
  ω := ω
  Ω := Ω
  c := c
  F := fun _ => 0

/-- The divergence `k · ûₖ` of the resolved field. -/
def divU (x : Coord T → ℂ) (k : T.K) : ℂ := kDot k.1 (fun a => x (k, a))

/-- The divergence `k · bₖⱼ` of the bath. -/
def divB (y : Coord T → J → ℂ) (k : T.K) (j : J) : ℂ := kDot k.1 (fun a => y (k, a) j)

theorem hasDerivAt_kDot {f : ℝ → Fin 3 → ℂ} {f' : Fin 3 → ℂ} {t : ℝ} (k : WaveVec)
    (h : ∀ a, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt (fun s => kDot k (f s)) (kDot k f') t := by
  unfold kDot
  exact HasDerivAt.fun_sum fun a _ => (h a).const_mul _

/-- The divergences of a solution of the Galerkin whole solve the divergence whole. -/
theorem IsWholeSolution.divergence {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) :
    IsWholeSolution (divergenceWhole ω Ω c) (fun t => divU (u t)) (fun t => divB (b t)) := by
  refine ⟨fun t k => ?_, fun t k j => ?_⟩
  · refine (hasDerivAt_kDot k.1 fun a => h.shadow t (k, a)).congr_deriv ?_
    have hF : kDot k.1 (fun a => galerkinF T (u t) (k, a)) = 0 :=
      navierQuad_preserves_incomp T _ _ k
    change kDot k.1 (fun a => -I * ((ω k : ℝ) : ℂ) * u t (k, a) + galerkinF T (u t) (k, a) -
        I * ∑ j, c k j * b t (k, a) j) =
      -I * ((ω k : ℝ) : ℂ) * divU (u t) k + 0 - I * ∑ j, c k j * divB (b t) k j
    unfold kDot at hF ⊢
    unfold divU divB kDot
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      hF]
    rw [Finset.sum_comm]
    simp only [add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      ring
  · refine (hasDerivAt_kDot k.1 fun a => h.bath t (k, a) j).congr_deriv ?_
    change kDot k.1 (fun a => -I * ((Ω k j : ℝ) : ℂ) * b t (k, a) j -
        I * conj (c k j) * u t (k, a)) =
      -I * ((Ω k j : ℝ) : ℂ) * divB (b t) k j - I * conj (c k j) * divU (u t) k
    unfold divU divB kDot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

/-- **Incompressibility is preserved.** A solution of the Galerkin whole whose initial resolved
field and initial bath are solenoidal stays solenoidal. No symmetry of the bath is needed: the
divergences solve a linear conservative whole and keep their initial energy, which is `0`. -/
theorem incomp_of_initial {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hu0 : IsIncomp T (toField T (u 0)))
    (hb0 : ∀ k j, divB (b 0) k j = 0) (t : ℝ) : IsIncomp T (toField T (u t)) := by
  have hE := total_energy_conserved h.divergence (fun s => by simp [power, divergenceWhole]) t
  have h0 : shadowEnergy (divU (u 0)) + bathEnergy (divB (b 0)) = 0 := by
    have hu : divU (u 0) = 0 := funext fun k => hu0 k
    have hb : divB (b 0) = 0 := funext fun k => funext fun j => hb0 k j
    simp [hu, hb, shadowEnergy, bathEnergy]
  rw [h0] at hE
  have hs : 0 ≤ shadowEnergy (divU (u t)) := Finset.sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ bathEnergy (divB (b t)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hz : shadowEnergy (divU (u t)) = 0 := by linarith
  intro k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 hz k
    (Finset.mem_univ _)
  have h2 : divU (u t) k = 0 := by simpa using this
  exact h2

/-! ## The physical path -/

/-- **The solenoidal real sector is invariant.** For symmetric bath data, a solution of the
Galerkin whole with solenoidal real initial resolved field and a solenoidal initial bath fixed by
the reflection is a `PhysicalPath`. -/
theorem physicalPath_of_symmetric {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ} {σ : J → J}
    (hS : SymmetricBath ω Ω c σ) {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hI : IsIncomp T (toField T (u 0)))
    (hR : IsReal T (toField T (u 0))) (hbI : ∀ k j, divB (b 0) k j = 0)
    (hbR : reflBath σ (b 0) = b 0) : PhysicalPath u :=
  ⟨incomp_of_initial h hI hbI, real_of_symmetric hS h hR hbR⟩

/-- **An empty bath and solenoidal real initial data give a `PhysicalPath`**, for every symmetric
bath. -/
theorem physicalPath_of_empty_bath {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {σ : J → J} (hS : SymmetricBath ω Ω c σ) {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hI : IsIncomp T (toField T (u 0)))
    (hR : IsReal T (toField T (u 0))) (hb : b 0 = 0) : PhysicalPath u := by
  refine physicalPath_of_symmetric hS h hI hR (fun k j => ?_) ?_
  · simp [divB, hb, kDot]
  · rw [hb]
    funext p j
    simp [reflBath]

/-! ## The concrete lattice baths are symmetric -/

theorem gaussianDensity_neg (γ L Ω : ℝ) : gaussianDensity γ L (-Ω) = gaussianDensity γ L Ω := by
  simp [gaussianDensity, neg_div]

theorem viscousRate_neg (ν : ℝ) (k : T.K) : viscousRate ν (T.neg k) = viscousRate ν k := by
  simp [viscousRate, waveNormSq_neg]

/-- **The lattice baths of `DenseBath` are symmetric**, with zero resolved frequencies and
`σ = Fin.rev`, the reflection `j ↦ -j` of the lattice. -/
theorem viscousLattice_symmetric (ν L : ℝ) (n : ℕ) :
    SymmetricBath (T := T) (fun _ => 0) (viscousLatticeΩ L n) (viscousLatticeC ν L n) Fin.rev where
  invol := Fin.rev_rev
  freq_neg _ := by simp
  bath_neg k j := latticeFreq_rev _ _ j
  coupling_neg k j := by
    simp only [viscousLatticeC, viscousLatticeΩ, latticeFreq_rev, gaussianDensity_neg,
      viscousRate_neg, Complex.conj_ofReal]

#print axioms ode_unique
#print axioms contDiff_galerkinF
#print axioms galerkinF_lipschitzOnWith
#print axioms isWholeSolution_iff
#print axioms contDiff_wholeField
#print axioms galerkinWhole_unique
#print axioms navierQuad_reflField
#print axioms IsWholeSolution.reflect
#print axioms real_of_symmetric
#print axioms IsWholeSolution.divergence
#print axioms incomp_of_initial
#print axioms physicalPath_of_symmetric
#print axioms physicalPath_of_empty_bath
#print axioms viscousLattice_symmetric

end Unification.OscillatorNavierStokes
