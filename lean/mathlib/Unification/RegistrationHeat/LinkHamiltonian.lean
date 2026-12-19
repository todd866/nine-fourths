import Unification.RegistrationHeat.BallDeficit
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
`|α (T(u, u) − T(v, v))| ≤ 2 tol/(4πℓ⁴/15)`. `esu_frame_quad`, `esu_frameT_quad` (THEOREM): in
the Einstein static universe `G(u, u) = 3/a² + (2/a²) Σᵢ uᵢ²` and `T(u, u) = ρ₀ (u⁰)²` for every rest
frame. `esu_boosted_counts` (THEOREM): constant-curvature sphere counts in a boosted frame `u`
force `(2/a²) Σᵢ uᵢ² ≤ 2 tol/(4πℓ⁴/15)`: a boosted frame's ball is not a constant-curvature ball.
-/

namespace Unification.RegistrationCore.LinkHamiltonian

open Matrix
open Unification.Geometry
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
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

/-! ## §2′ `time_time_within_links` with `hG00` a theorem -/

section TimeTime

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- `α = 8πG`, `G = a/(4ħE)`, of an exchange ball. -/
abbrev α (B : ExchangeBall 4 Vx L S ι) : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η

/-- **THEOREM** (Einstein's time–time equation from link counts, `hG00` discharged). If the
exchange ball's Einstein matrix is the Einstein tensor of `confStatic U V` at `p` in the static
observer's frame, and the link-counted slice has `R[h] = 6K` at `p` (`scalarH_six` at a
constant-curvature jet, `esu_scalarH_six` in the Einstein static universe), then with `λ = 3K'`,
the link statement in the static frame and for the reference, and `BallModularEnergy` and
stationarity in that frame:
`|3K − 3K' − 8πG (T₀₀ + X)| ≤ tol/(4πℓ⁴/15)`. -/
theorem time_time_static (B : ExchangeBall 4 Vx L S ι) {U V : Scalar (3 + 1)} (hU : D 0 U = 0)
    (hV : D 0 V = 0) {p : Vec (3 + 1)} {K K' τ : ℝ} (hR : scalarH V p = 6 * K)
    (hG : B.einstein = frameEin U V p)
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |3 * K - 3 * K' - α B * (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X)| ≤
      ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hG00 : basisVec (0 : Fin 4) ⬝ᵥ (B.einstein *ᵥ basisVec (0 : Fin 4)) = 3 * K := by
    rw [quad_e0, hG]; exact G00_of_slice hU hV hR
  exact B.time_time_within_links hG00 hlam hK hK' hu h0 hM hEq

/-! ## §3 The link route in one frame, without the Einstein tensor -/

/-- **THEOREM** (the balance in one frame). With `BallModularEnergy` and stationarity in frame `u`,
the link-count area change is `δA = −α · coef · (T(u, u) + X)`. -/
theorem deltaA_balance (B : ExchangeBall 4 Vx L S ι) {u : Fin 4 → ℝ}
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    B.deltaA u = -(α B * areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
  set coef := areaDeficitCoefficient 4 B.ℓ
  have hαη : α B * B.η = 2 * Real.pi / B.ħ := by
    rw [α, Unification.Jacobson.newtonG]
    field_simp [B.η_pos.ne', B.ħ_pos.ne']
    ring
  have hs := hEq
  rw [B.deltaS_area_eq, B.deltaS_matter_eq, hM] at hs
  have hη := B.η_pos
  have : B.η * (B.deltaA u + α B * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) = 0 := by
    have e : B.η * (α B * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
        2 * Real.pi / B.ħ * (coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
      rw [← hαη]; ring
    rw [mul_add, e]; linarith
  have := (mul_eq_zero.mp this).resolve_left hη.ne'
  linarith

/-- **THEOREM** (the link route in frame `u`). If in rest frame `u` the links count spheres of the
slice of curvature `K` (and the reference those of `K'`), with `BallModularEnergy` and stationarity
in that frame, then `|3K − 3K' − α (T(u, u) + X)| ≤ tol/(4πℓ⁴/15)`. No Einstein tensor enters. -/
theorem sphere_frame_bound (B : ExchangeBall 4 Vx L S ι) {K K' τ : ℝ}
    (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ}
    (hu : B.SphereCountedIn K τ u) (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |3 * K - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hD := B.deficit_in_frame hK hK' hu h0
  rw [deltaA_balance B hM hEq, areaDeficitCoefficient_four] at hD
  have hc : 0 < 4 * Real.pi * B.ℓ ^ 4 / 15 := by have := B.ℓ_pos; positivity
  rw [le_div_iff₀ hc]
  have e : -(α B * (4 * Real.pi * B.ℓ ^ 4 / 15) * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) +
      4 * Real.pi * B.ℓ ^ 4 / 15 * (3 * K - 3 * K') =
      (3 * K - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) * (4 * Real.pi * B.ℓ ^ 4 / 15) := by
    ring
  rw [e, abs_mul, abs_of_pos hc] at hD
  exact hD

/-! ## §4 The Hamiltonian constraint as a link statement -/

/-- **THEOREM** (energy density from the link counts of small spheres). On `ConformalLinks`
(`h = e^{2V} δ` read off isotropic link counts, `N = e^U` a count ratio), at a point `p` whose
link-counted slice has `R[h] = 6K`: if the exchange ball's matter is the energy–momentum `T` in the
static observer's frame (`hT`), the links crossing the static frame's ball count spheres of the
slice `K` and the reference's those of `K'` (to within `τ`), and `BallModularEnergy` and
stationarity hold in the static frame (with `ModularIsBoost`, a field of `ExchangeBall`), then
`V = ½ log N_μ(e₀)` and
`|R[h] − 2αρ − 2(3K' + αX)| ≤ 2 tol/(4πℓ⁴/15)`,
with `R[h]` the library's scalar curvature of the link-counted metric and `ρ = T₀₀/N²`: the
Hamiltonian constraint with `Λ = 3K' + αX`, to within the link granularity. -/
theorem hamiltonian_from_links (B : ExchangeBall 4 Vx L S ι) {P : Type*} [Preorder P]
    {U V : Scalar (3 + 1)} (Lk : LinkCurvature.ConformalLinks P U V) (hV : D 0 V = 0)
    {T : Tensor (3 + 1)} {p : Vec (3 + 1)} {K K' τ : ℝ} (hR : scalarH V p = 6 * K)
    (hT : B.stress = frameT U V T p) (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    ev p V = Real.log (LinkCrofton.linkCount (Lk.μ p) LinkCrofton.e₀) / 2 ∧
      |ev p (scalarCurvature (confStatic 0 V)) - 2 * α B * rho U T p - 2 * (3 * K' + α B * B.X)| ≤
        2 * (ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  refine ⟨Lk.V_of_links p, ?_⟩
  have hb := sphere_frame_bound B hK hK' hu h0 hM hEq
  rw [quad_e0, hT, frameT_00] at hb
  rw [← scalarH_eq hV, hR]
  have e : 6 * K - 2 * α B * rho U T p - 2 * (3 * K' + α B * B.X) =
      2 * (3 * K - 3 * K' - α B * (rho U T p + B.X)) := by ring
  rw [e, abs_mul, abs_two]
  linarith

/-- **THEOREM** (the link route meets AF's Einstein equation). If, besides the hypotheses of
`hamiltonian_from_links` (without `ConformalLinks`), AF's Einstein equation holds at `p` with
cosmological term `Λ` and coupling `α = 8πG`, then `|Λ − (3K' + αX)| ≤ tol/(4πℓ⁴/15)`: the link
route fixes the combination `3K' + αX`, and it is Einstein's `Λ`. -/
theorem links_meet_einstein (B : ExchangeBall 4 Vx L S ι) {U V : Scalar (3 + 1)} (hU : D 0 U = 0)
    (hV : D 0 V = 0) {T : Tensor (3 + 1)} {p : Vec (3 + 1)} {K K' τ Λ : ℝ}
    (hR : scalarH V p = 6 * K) (hE : Einstein U V T Λ (α B) p)
    (hT : B.stress = frameT U V T p) (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |Λ - (3 * K' + α B * B.X)| ≤ ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hb := sphere_frame_bound B hK hK' hu h0 hM hEq
  rw [quad_e0, hT, frameT_00] at hb
  have hH := ((einstein_iff hU hV T Λ (α B) p).1 hE).1
  rw [hR] at hH
  have e : Λ - (3 * K' + α B * B.X) = 3 * K - 3 * K' - α B * (rho U T p + B.X) := by
    linear_combination (-1 / 2 : ℝ) * hH
  rw [e]; exact hb

end TimeTime

end

end Unification.RegistrationCore.LinkHamiltonian
