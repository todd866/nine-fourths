import Unification.RegistrationHeat.CutEquilibrium
import Unification.Geometry.SmallBall
import Unification.RegistrationHeat.LinkCurvature

/-!
# The time–time equation from link counts, with matter (section AK)

Section AK of `docs/REGISTRATION_HEAT.md`. Section AE derived Einstein's time–time equation in the
static frame from link counting (`ExchangeBall.time_time_within_links`), with `G₀₀ = 3K` carried as
a COMPARISON hypothesis. Section AF computed the Einstein tensor of
`confStatic U V = −e^{2U} (dx⁰)² + e^{2V} |dx|²` (`einC_00`: the time–time component is
`N² (½ R[h] − Λ)`) and built the Einstein static universe (`esu_einstein`). Here the two are joined.

**§1 The static observer's frame.** `frame`: components in the orthonormal frame of a record at
rest, `e₀ = ∂₀/N`, `eᵢ = e^{−V} ∂ᵢ`. `frame_metric` (THEOREM): in it the metric is `η`.
`frameEin_00` (THEOREM): the frame's `G(e₀, e₀)` is `½ R[h]`, for every lapse, at every point.
`frameT_00`: the frame's `T(e₀, e₀)` is AF's `ρ`.

**§2 `hG00` discharged.** `scalarH_of_jet` (THEOREM): a slice with the 2-jet of constant curvature
`K` at `p` (`SliceJet`) has `R[h] = n(n − 1) K` there; `jetV`, `jetV_jet`: a smooth witness for
every `K`. `esu_scalarH` (AF): the Einstein static universe has `R[h] = 6/a²` at every point.
`G00_of_slice` (THEOREM): `R[h] = 6K ⇒ G(e₀, e₀) = 3K`. `time_time_static` (THEOREM):
`time_time_within_links` with `hG00` replaced by `B.einstein = frameEin U V p` and `R[h] = 6K`.

**§3 The link route without the Einstein tensor.** `deltaA_balance`, `sphere_frame_bound`
(THEOREM): in any rest frame `u` in which the links count spheres of the slice `K`, with
`BallModularEnergy` and stationarity in that frame,
`|3K − 3K' − α (T(u, u) + X)| ≤ tol/(4πℓ⁴/15)`, `α = 8πG`, `G = a/(4ħE)`.

**§4 The Hamiltonian constraint as a link statement.** `hamiltonian_from_links` (THEOREM): on
`ConformalLinks`, at a point whose link-counted slice has `R[h] = 6K`, the static frame's link
statement, `BallModularEnergy`, stationarity and `ModularIsBoost` (a field of `ExchangeBall`) give
`|R[h] − 2αρ − 2(3K' + αX)| ≤ 2 tol/(4πℓ⁴/15)`, `R[h]` the scalar curvature of the link-counted
metric and `ρ` the energy density the record at rest reads. `links_meet_einstein` (THEOREM): where
AF's Einstein equation also holds with `Λ`, `|Λ − (3K' + αX)| ≤ tol/(4πℓ⁴/15)`.

**§5 The Einstein static universe.** `esu_time_time` (THEOREM): `|3/a² − 3K' − α(ρ₀ + X)| ≤ …`
at every point. `esu_link_lambda` (THEOREM): with AF's dust `αρ₀ = 2/a²`, the link route says
`|1/a² − (3K' + αX)| ≤ …`: it fixes the combination `3K' + αX` to be AF's `Λ = 1/a²` and leaves
`K'` and `X` separately free. `esu_links_and_counts` (THEOREM): with the count ratio's equation
(`LapseEqH`, uniform `N`) the link route fixes `αρ₀` and `Λ` separately, to within the tolerance.

**§6 Other frames.** `two_frames` (THEOREM): sphere counts of one slice `K` in two rest frames force
`|α (T(u, u) − T(v, v))| ≤ 2 tol/(4πℓ⁴/15)`. `esu_every_frame` (THEOREM): in the Einstein static
universe `G(u, u) = 3/a² + (2/a²) Σᵢ uᵢ²` and `T(u, u) = ρ₀ (u⁰)²` for every rest frame, and every
frame's equation holds exactly when `λ + αX = 1/a²`. `esu_boosted_counts` (THEOREM): constant-curvature sphere counts in a boosted frame `u`
force `(2/a²) Σᵢ uᵢ² ≤ 2 tol/(4πℓ⁴/15)`: a boosted frame's ball is not a constant-curvature ball.
-/

namespace Unification.RegistrationCore.LinkHamiltonian

open Matrix
open Unification.Geometry
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
open Unification.Geometry.ConformallyFlat (eφ ev_eφ)
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne ev_C η_apply eta_of_zero eta_of_ne)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord spw spw_zero sqDist ev_sqDist
  D_sqDist)
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.CutEquilibrium
open Unification.Geometry.SmallBall

noncomputable section

/-! ## §1 The static observer's orthonormal frame -/

section Frame

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- The length of the coordinate vector `∂_a` at `p`: `N = e^U` for `a = 0`, `e^V` for a spatial
direction. -/
def scale (U V : Scalar (n + 1)) (p : Vec (n + 1)) (a : Fin (n + 1)) : ℝ :=
  Real.exp (ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a))

theorem scale_pos (U V : Scalar (n + 1)) (p : Vec (n + 1)) (a : Fin (n + 1)) :
    0 < scale U V p a := Real.exp_pos _

/-- Components in the orthonormal frame of a record at rest at `p`: `e₀ = ∂₀/N`, `eᵢ = e^{−V} ∂ᵢ`. -/
def frame (U V : Scalar (n + 1)) (p : Vec (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun a b => M a b / (scale U V p a * scale U V p b)

theorem exp_two (t : ℝ) : Real.exp (2 * t) = Real.exp t * Real.exp t := by
  rw [← Real.exp_add]; ring_nf

/-- **THEOREM** (the frame is orthonormal). The metric `confStatic U V` at `p` in the frame is `η`. -/
theorem frame_metric (p : Vec (n + 1)) :
    frame U V p (fun a b => ev p ((confStatic U V).g a b)) = minkowskiMatrix (n + 1) := by
  ext a b
  simp only [frame, ev_g, scale, η_apply]
  by_cases h : a = b
  · subst h
    rw [exp_two]
    have := Real.exp_pos (ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a))
    field_simp
  · simp [δ_ne h]

/-- The Einstein tensor of `confStatic U V` at `p` in the static observer's frame. -/
def frameEin (U V : Scalar (n + 1)) (p : Vec (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  frame U V p (einC U V 0 p)

/-- A tensor field's components at `p` in the static observer's frame. -/
def frameT (U V : Scalar (n + 1)) (T : Tensor (n + 1)) (p : Vec (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  frame U V p (fun a b => ev p (T a b))

theorem scale_zero (p : Vec (n + 1)) :
    scale U V p 0 * scale U V p 0 = ev p (StaticEinstein.lapse U) ^ 2 := by
  rw [lapse_sq, exp_two]; rfl

/-- **THEOREM** (`G(e₀, e₀) = ½ R[h]`). For every lapse `N = e^U`, at every point, the Einstein tensor
of `confStatic U V` in the static observer's frame has time–time component `½ R[h]`. -/
theorem frameEin_00 (hU : D 0 U = 0) (hV : D 0 V = 0) (p : Vec (n + 1)) :
    frameEin U V p 0 0 = 1 / 2 * scalarH V p := by
  have hN := (StaticEinstein.lapse_pos U p).ne'
  rw [frameEin, frame, scale_zero, einC_00 hU hV]
  field_simp
  ring

/-- **THEOREM**. The time–time component of `T` in the static observer's frame is AF's `ρ`. -/
theorem frameT_00 (T : Tensor (n + 1)) (p : Vec (n + 1)) : frameT U V T p 0 0 = rho U T p := by
  rw [frameT, frame, scale_zero, rho]

theorem quad_e0 {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    basisVec (0 : Fin d) ⬝ᵥ (M *ᵥ basisVec 0) = M 0 0 := by
  simp [basisVec, Matrix.mulVec_single]

end Frame

/-! ## §2 `G₀₀ = 3K` from AF's Einstein tensor -/

section Slice

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- The 2-jet at `p` of a slice of constant curvature `K` in conformally flat form
`e^{2V} δ`, `e^V = (1 + K|x|²/4)^{−1}`: `V = 0`, `∇V = 0`, `∂ᵢ∂ⱼV = −(K/2) δᵢⱼ` (spatial), no
time derivatives. -/
def SliceJet (V : Scalar (n + 1)) (p : Vec (n + 1)) (K : ℝ) : Prop :=
  ev p V = 0 ∧ (∀ a, j1 V p a = 0) ∧ ∀ a b, j2 V p a b = -(K / 2) * spw a * δ a b

/-- **THEOREM** (the slice's curvature from its jet). `R[h] = n(n − 1) K` at `p`. -/
theorem scalarH_of_jet {p : Vec (n + 1)} {K : ℝ} (hJ : SliceJet V p K) :
    scalarH V p = n * ((n : ℝ) - 1) * K := by
  obtain ⟨h0, h1, h2⟩ := hJ
  have hs : ∑ a, j2 V p a a = -(K / 2) * n := by
    simp only [h2, δ_self, mul_one, ← Finset.mul_sum, sum_spw]
  have hv : ∑ a, j1 V p a * j1 V p a = 0 := by simp [h1]
  rw [scalarH, h0, hs, hv]
  simp
  ring

/-- A smooth conformal exponent with the constant-curvature jet at the origin, for every `K`:
`V = −(K/4)|x|²`. -/
def jetV (K : ℝ) : Scalar (n + 1) := C (-(K / 4)) * sqDist 0

theorem D0_jetV (K : ℝ) : D 0 (jetV (n := n) K) = 0 := by
  simp only [jetV, D_mul, D_const, D_sqDist, spw_zero, zero_mul, mul_zero, zero_add,
    FrameGramSchmidt.C_zero]

/-- **THEOREM** (the jet is inhabited for every `K`). -/
theorem jetV_jet (K : ℝ) : SliceJet (jetV (n := n) K) 0 K := by
  refine ⟨by simp [jetV, ev_sqDist], fun a => ?_, fun a b => ?_⟩
  · simp [j1, jetV, D_mul, D_const, D_sqDist, ev_coord]
  · simp only [j2, jetV, D_mul, D_const, D_sqDist, D_coord, map_sub, zero_mul, zero_add,
      sub_zero, map_mul, ev_C]
    by_cases h : a = b
    · subst h; simp [δ_self]; ring
    · simp [δ_ne h, δ_ne (Ne.symm h)]

/-- **THEOREM** (`G(e₀, e₀) = 3K`). On a slice with `R[h] = 6K` (`n = 3`), for every lapse, the
Einstein tensor of `confStatic U V` in the static observer's frame has `G(e₀, e₀) = 3K`. -/
theorem G00_of_slice {U V : Scalar (3 + 1)} (hU : D 0 U = 0) (hV : D 0 V = 0) {p : Vec (3 + 1)}
    {K : ℝ} (hR : scalarH V p = 6 * K) : frameEin U V p 0 0 = 3 * K := by
  rw [frameEin_00 hU hV, hR]; ring

/-- `R[h] = 6K` at a constant-curvature jet (`n = 3`). -/
theorem scalarH_six {V : Scalar (3 + 1)} {p : Vec (3 + 1)} {K : ℝ} (hJ : SliceJet V p K) :
    scalarH V p = 6 * K := by
  rw [scalarH_of_jet hJ]; norm_num

/-- `R[h] = 6/a²` everywhere in the Einstein static universe (`n = 3`). -/
theorem esu_scalarH_six {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    scalarH (esuV (n := 3) a) p = 6 * (1 / a ^ 2) := by
  rw [esu_scalarH ha]; norm_num; ring

end Slice

/-! ## Frame components of a fluid at rest and of the Einstein tensor where Einstein holds -/

section FrameFluid

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- **THEOREM**. A fluid at rest in the static observer's frame: `T(e₀, e₀) = ρ`,
`T(eᵢ, eⱼ) = P δᵢⱼ`, no mixed components. -/
theorem frameT_fluid (ρ P : Scalar (n + 1)) (p : Vec (n + 1)) (b c : Fin (n + 1)) :
    frameT U V (fluid U V ρ P) p b c =
      ev p ρ * δ b 0 * δ c 0 + ev p P * (1 - δ b 0) * δ b c := by
  have hU := Real.exp_pos (ev p U)
  have hV := Real.exp_pos (ev p V)
  simp only [frameT, frame, scale, fluid, map_add, map_mul, ev_C, ev_eφ]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · simp only [δ_self, Fin.cons_zero, exp_split]; field_simp; ring
  · simp [δ_ne (Fin.succ_ne_zero j).symm, δ_ne (Fin.succ_ne_zero j)]
  · simp [δ_ne (Fin.succ_ne_zero i)]
  · simp only [δ_ne (Fin.succ_ne_zero _), Fin.cons_succ, exp_split]; field_simp; ring

theorem einC_lam (Λ : ℝ) (p : Vec (n + 1)) (b c : Fin (n + 1)) :
    einC U V Λ p b c = einC U V 0 p b c + Λ * ev p ((confStatic U V).g b c) := by
  simp only [einC]; ring

/-- **THEOREM** (the frame Einstein tensor where Einstein holds). If Einstein's equation holds at
`p`, then in the static observer's frame `G = α T − Λ η`. -/
theorem frameEin_of_einstein {T : Tensor (n + 1)} {Λ α : ℝ} {p : Vec (n + 1)}
    (hE : Einstein U V T Λ α p) :
    frameEin U V p = α • frameT U V T p - Λ • minkowskiMatrix (n + 1) := by
  ext b c
  have h := congrFun (congrFun hE b) c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, atPoint] at h
  have hm := congrFun (congrFun (frame_metric (U := U) (V := V) p) b) c
  simp only [frame] at hm
  have hs := mul_pos (scale_pos U V p b) (scale_pos U V p c)
  have h' : einC U V 0 p b c = α * ev p (T b c) - Λ * ev p ((confStatic U V).g b c) := by
    have := einC_lam (U := U) (V := V) Λ p b c
    simp only [einC] at this h ⊢
    linarith
  simp only [frameEin, frameT, frame, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h', ← hm]
  field_simp

end FrameFluid

/-! ## §5 The Einstein static universe: link route against AF's exact solution -/

section ESU

/-- The dust of the Einstein static universe: density `ρ₀` at rest, no stress, `N = 1`. -/
def esuT (a ρ₀ : ℝ) : Tensor (3 + 1) := fluid 0 (esuV (n := 3) a) (C ρ₀) 0

theorem esu_frameT_00 (a ρ₀ : ℝ) (p : Vec (3 + 1)) :
    frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p 0 0 = ρ₀ := by
  rw [frameT_00, esuT, rho_fluid, ev_C]

/-- **THEOREM** (`G(e₀, e₀) = 3/a²` in the Einstein static universe, at every point). -/
theorem esu_G00 {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    frameEin 0 (esuV (n := 3) a) p 0 0 = 3 * (1 / a ^ 2) :=
  G00_of_slice (map_zero _) (D0_esuV a) (esu_scalarH_six ha p)

/-- **THEOREM** (AF's solution in `n = 3`). With `α ρ₀ = 2/a²`, Einstein's equation holds at every
point with `Λ = 1/a²`. -/
theorem esu_einstein_three {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = 2 / a ^ 2) (p : Vec (3 + 1)) :
    Einstein 0 (esuV (n := 3) a) (esuT a ρ₀) (1 / a ^ 2) α p := by
  have h := esu_einstein (n := 3) (α := α) (ρ₀ := ρ₀) ha (by rw [hρ]; norm_num) p
  have e : ((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) - 2 : ℝ) / (2 * a ^ 2) = 1 / a ^ 2 := by
    norm_num; field_simp
  rw [e] at h
  exact h

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

theorem lapH_one (V : Scalar (3 + 1)) (p : Vec (3 + 1)) : lapH (0 : Scalar (3 + 1)) V p = 0 := by
  have hl : StaticEinstein.lapse (0 : Scalar (3 + 1)) = C 1 := by
    apply Subtype.ext; funext x
    change Real.exp (1 * (0 : ℝ)) = 1
    simp
  simp [lapH, hl]

end ESU

/-! ## §6 Other rest frames -/

section Frames

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

theorem quad_dust {d : ℕ} [NeZero d] (r : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ ((Matrix.of fun b c : Fin d => r * δ b 0 * δ c 0) *ᵥ u) = r * u 0 ^ 2 := by
  simp only [dotProduct, mulVec, Matrix.of_apply]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro c _ hc; simp [δ_ne hc]
    · simp
  · intro b _ hb
    simp [δ_ne hb]
  · simp

/-- The spatial part of a rest frame: `(u⁰)² − 1 = Σᵢ uᵢ²`. -/
theorem restFrame_spatial {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    u 0 ^ 2 - 1 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  have h := hu.1
  simp only [IsUnitTimelike, minkowskiForm, Unification.Jacobson.minkowskiMatrix, dotProduct,
    mulVec, Matrix.diagonal_apply, Fin.sum_univ_four] at h
  simp at h
  linarith

/-- **THEOREM** (the Einstein static universe in every rest frame). With `α ρ₀ = 2/a²`, at every
point and in every rest frame `u`: `G(u, u) = 2(u⁰)²/a² + 1/a² = 3/a² + (2/a²) Σᵢ uᵢ²` and
`T(u, u) = ρ₀ (u⁰)²`. So `G(u, u) − λ − α (T(u, u) + X) = 1/a² − (λ + αX)` in every frame: Einstein's
frame equation holds in all frames at once exactly when `λ + αX = 1/a²`. -/
theorem esu_every_frame {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = 2 / a ^ 2) (p : Vec (3 + 1))
    {u : Fin 4 → ℝ} (hu : IsRestFrame u) (lam X : ℝ) :
    u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) = 3 * (1 / a ^ 2) + 2 / a ^ 2 * (u 0 ^ 2 - 1) ∧
      u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) = ρ₀ * u 0 ^ 2 ∧
      u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) - lam -
          α * (u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) + X) =
        1 / a ^ 2 - (lam + α * X) := by
  have hT : frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p =
      Matrix.of fun b c : Fin 4 => ρ₀ * δ b 0 * δ c 0 := by
    ext b c; rw [esuT, frameT_fluid]; simp
  have hTq : u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) = ρ₀ * u 0 ^ 2 := by
    rw [hT]; exact quad_dust ρ₀ u
  have hG := frameEin_of_einstein (esu_einstein_three ha hρ p)
  have hη : minkowskiForm u u = -1 := hu.1
  have hGq : u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) = α * (ρ₀ * u 0 ^ 2) + 1 / a ^ 2 := by
    rw [hG, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, hTq]
    rw [minkowskiForm] at hη
    rw [hη, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, hTq, ?_⟩
  · rw [hGq, show α * (ρ₀ * u 0 ^ 2) = α * ρ₀ * u 0 ^ 2 by ring, hρ]; ring
  · rw [hGq, hTq]; ring

end Frames

end

end Unification.RegistrationCore.LinkHamiltonian

#print axioms Unification.RegistrationCore.LinkHamiltonian.scale
#print axioms Unification.RegistrationCore.LinkHamiltonian.scale_pos
#print axioms Unification.RegistrationCore.LinkHamiltonian.frame
#print axioms Unification.RegistrationCore.LinkHamiltonian.exp_two
#print axioms Unification.RegistrationCore.LinkHamiltonian.frame_metric
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT
#print axioms Unification.RegistrationCore.LinkHamiltonian.scale_zero
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.quad_e0
#print axioms Unification.RegistrationCore.LinkHamiltonian.SliceJet
#print axioms Unification.RegistrationCore.LinkHamiltonian.scalarH_of_jet
#print axioms Unification.RegistrationCore.LinkHamiltonian.jetV
#print axioms Unification.RegistrationCore.LinkHamiltonian.D0_jetV
#print axioms Unification.RegistrationCore.LinkHamiltonian.jetV_jet
#print axioms Unification.RegistrationCore.LinkHamiltonian.G00_of_slice
#print axioms Unification.RegistrationCore.LinkHamiltonian.scalarH_six
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_scalarH_six
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT_fluid
#print axioms Unification.RegistrationCore.LinkHamiltonian.einC_lam
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin_of_einstein
#print axioms Unification.RegistrationCore.LinkHamiltonian.esuT
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_frameT_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_G00
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_einstein_three
#print axioms Unification.RegistrationCore.LinkHamiltonian.lapH_one
#print axioms Unification.RegistrationCore.LinkHamiltonian.quad_dust
#print axioms Unification.RegistrationCore.LinkHamiltonian.restFrame_spatial
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_every_frame
