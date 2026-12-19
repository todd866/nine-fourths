import Unification.RegistrationHeat.FoldedWhole
import Unification.Geometry.StaticEinstein

/-!
# The commitment's record and order faces, for the same whole

Section AT of `docs/REGISTRATION_HEAT.md`, continuing section AS (`FoldedWhole`). Rung: the whole,
stated as the limit of a sequence of finite cuts; the geometry at one point (matrices on `Fin d`);
for the order face, the static metric `−N² (dx⁰)² + |dx|²` of `Geometry.StaticEinstein` at one
point.

**DRAFT COMMITMENT (lead), not an author premise.** "A fold locks energy out of exchange. Seen as a
record the locked energy is information; seen as an order it is synchronisation, time; seen as
geometry the exchange that remains is short by exactly what was locked." AS formalised the
geometric face. This module formalises the record face and the order face on the same
`FoldedWhole`, and states the three as functions of one locked quantity.

**§1. The ledger (one identity, any cut).** Four numbers per cut and frame: the link sector's
entropy change `s_A`, the matter's `s_M`, the locked modular energy `Q = (2π/ħ) Δ⟨B⟩`, and the
information left in the matter, `D` (its relative entropy from its reference), tied by the exact
first law `s_M = Q − D` (section T). `ledger_identity` (THEOREM): the shortfall of the exchange
against what was locked equals the equilibrium defect plus the information,
`s_A + Q = (s_A + s_M) + D`. `ledger_iff` (THEOREM): along any sequence, with the defect per
coefficient tending to `0`, the shortfall per coefficient tends to `0` exactly when the
information per coefficient does; `ledger_iff_of_info` is the converse pairing.

**§2. The first-order cut (`ExchangeBall`, AS's cuts).** `locked` is `Q = (2π/ħ) δ⟨B⟩`; `info` is
`Q − δS_matter`. `info_eq_zero` (THEOREM, from the first law at first order,
`CutEquilibrium.deltaS_matter_eq`): on a first-order cut the information is `0` in every frame,
so `shortfall = defect` (`shortfall_eq_defect`). `locked_eq` (THEOREM, under `BallModularEnergy`):
`Q = (2π/ħ) coef (T(u,u) + X)`.

**§3. The faces of a `FoldedWhole`.**
* `geometric_face` (THEOREM): in every rest frame `−δS_area,n/coef_n − Q_n/coef_n → 0`: the
  entropy the exchange lost is the locked energy, in the limit. It is `locks`, rewritten.
* `geometric_face_curvature` (THEOREM, `counted` only): in every rest frame
  `−δA_n/coef_n − (G(u,u) − λ_n) → 0`: the area deficit per coefficient is the curvature.
* `locked_per_coef` (THEOREM): `Q_n(u)/coef_n = (2π/ħ)(T(u,u) + X_n)` in every rest frame.
* `record_face` (THEOREM): for every cut and frame, `δS_matter_n = Q_n` and the information is `0`.
  On the first-order cuts all the locked energy is entropy moved; none is left unread.
* `locks_iff_shortfall` (THEOREM): for any sequence of first-order cuts, `locks` holds in a frame
  exactly when the shortfall per coefficient tends to `0`.

**§4. The record face with finite changes (`WholeLinkBall`, AH's cuts).** Here the roles swap:
the defect is `0` on every cut (`WholeLinkBall.balance`, the change is reversible), and the
information `D` is the relative entropy of the matter's new state. `wholeLink_record_iff`
(THEOREM, no hypothesis): along any sequence of such cuts the exchange is short by exactly what
was locked in the limit, `(ΔS_links,n + Q_n)/c_n → 0`, exactly when `D_n/c_n → 0`.
`wholeLink_shortfall_eq_info` (THEOREM): per cut, shortfall = information.
`prime_record_face` (THEOREM, OBSTRUCTION, from AH's `prime_ball_obstruction`): if every cut's
matter is a prime cut at `β = 2π`, links carry `E ≥ ln 2` and `SectorIsArea` holds, then the
record face in the limit forces the links lost per coefficient, and so the locked energy per
coefficient, to `0`.

**§5. The order face (static frame).** `orderFace W = (d − 2) G₀₀ + tr_g G`, which is
`(d − 2) Ric(e₀, e₀)`, the trace-reversed time–time component; for the static metric it is
`(d − 2) ΔN/N`, the lapse equation's left side (`Geometry.StaticEinstein.lapse_equation`).
* `order_face` (THEOREM): `orderFace W = α((d − 2) T₀₀ + tr_g T) − 2Λ` with AS's `Λ`. For
  `d = 4`, `Λ = 0`: `2 ΔN/N = 8πG (ρ + tr S)`.
* `probeCombo` (DEFINITION): one fixed linear combination of a function's values at the `2d − 1`
  rest frames `e₀` and `(5/4) e₀ ± (3/4) eᵢ`. `probeCombo_quad` (THEOREM): on `u ↦ M(u,u)` it is
  `(d − 2) M₀₀ + tr_g M`; on a constant `c` it is `−2c` (`probeCombo_const`).
* `order_face_locked` (THEOREM): `probeCombo(Q_n/coef_n)/η − 2λ_n → orderFace W`.
* `order_face_geometric` (THEOREM): `probeCombo(−δA_n/coef_n) − 2λ_n → orderFace W`.
* `static_order_face` (THEOREM, the trivial direction): if the whole's `G` and `T` are the
  orthonormal frame components at `p` of the Einstein tensor and a stress of `staticOf U`
  (`∂₀U = 0`, flat link geometry), the lapse equation `(n − 1) ΔN = N (α((n − 2) ρ + tr S) − 2Λ)`
  holds at `p` with AS's `Λ`, and `orderFace = (n − 1) ΔN/N`.

**§6. One quantity.** `three_faces` (THEOREM): for a `FoldedWhole`, in every rest frame the
geometric face (area deficit per coefficient) and the record face (entropy moved per coefficient)
are fixed by the one locked quantity `Q_n(u)/coef_n = (2π/ħ)(T(u,u) + X_n)`; the order face at the
static frame is the same function of the locked quantity read over the `2d − 1` probe frames.

**CORRECTION to the draft wording.** The order face is not fixed by the locked quantity of the
frame it is read in. `orderFace` involves `tr_g T`, the pressures, which `Q(e₀)` does not see;
`order_face_not_local` (THEOREM) exhibits two stresses with the same `T₀₀` and different order
faces (dust against a perfect fluid of the same energy density, both `matterWhole`s: same
`Q_k(e₀)/coef_k` on every cut, order faces differing by `2π n`). The order face is the locked quantity read across rest frames (`probeCombo`), so "one
quantity" holds for `u ↦ Q(u)` as a function on frames, not frame by frame.

**NOT SHOWN.** The converse direction of the order face. An `ExchangeBall` carries no record
counts (no `TickCount`), so no cut has a count-ratio lapse whose convergence could be asked; and a
`FoldedWhole` is data at one point, while the lapse equation needs `ΔN`, a neighbourhood. The
missing cut-level object is a family of records `A_n : X → TickCount` with
`LapseRate.StaticRates A_n R_n N_n` on a neighbourhood `X` of the point, tied to the cut's link
counts; no such object exists in the library and none is built here.
-/

namespace Unification.RegistrationCore.ThreeFaces

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.CutEntropy
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.FoldCommitment
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec minkowskiMatrix_isSymm symm_quad_two)

noncomputable section

/-! ## §1. The ledger -/

/-- **THEOREM** (the ledger identity). With the first law `s_M = Q − D`, the shortfall of the
exchange against what was locked is the defect plus the information:
`s_A + Q = (s_A + s_M) + D`. -/
theorem ledger_identity {sA sM Q D : ℝ} (h : sM = Q - D) : sA + Q = (sA + sM) + D := by
  rw [h]; ring

/-- **THEOREM** (the ledger in the limit). Along a sequence with `s_M n = Q n − D n`, if the defect
per coefficient tends to `0`, the shortfall per coefficient tends to `0` exactly when the
information per coefficient does. -/
theorem ledger_iff {c sA sM Q D : ℕ → ℝ} (h : ∀ n, sM n = Q n - D n)
    (hdef : Tendsto (fun n => (sA n + sM n) / c n) atTop (𝓝 0)) :
    Tendsto (fun n => (sA n + Q n) / c n) atTop (𝓝 0) ↔
      Tendsto (fun n => D n / c n) atTop (𝓝 0) := by
  have e : ∀ n, (sA n + Q n) / c n = (sA n + sM n) / c n + D n / c n := fun n => by
    rw [ledger_identity (h n), add_div]
  simp_rw [e]
  constructor
  · intro hs
    simpa using hs.sub hdef
  · intro hD
    simpa using hdef.add hD

/-- **THEOREM** (the other pairing). If the information per coefficient tends to `0`, the shortfall
per coefficient tends to `0` exactly when the defect per coefficient does. -/
theorem ledger_iff_of_info {c sA sM Q D : ℕ → ℝ} (h : ∀ n, sM n = Q n - D n)
    (hD : Tendsto (fun n => D n / c n) atTop (𝓝 0)) :
    Tendsto (fun n => (sA n + Q n) / c n) atTop (𝓝 0) ↔
      Tendsto (fun n => (sA n + sM n) / c n) atTop (𝓝 0) := by
  have e : ∀ n, (sA n + Q n) / c n = (sA n + sM n) / c n + D n / c n := fun n => by
    rw [ledger_identity (h n), add_div]
  simp_rw [e]
  constructor
  · intro hs
    simpa using hs.sub hD
  · intro hdef
    simpa using hdef.add hD

/-! ## §2. The first-order cut -/

section Cut

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- The locked modular energy of a cut in frame `u`: `Q = (2π/ħ) δ⟨B⟩`. -/
def locked (u : Fin d → ℝ) : ℝ := 2 * Real.pi / B.ħ * B.deltaK u

/-- The information the matter's change leaves unread in frame `u`: `Q − δS_matter`, the first-order
relative entropy of the matter from its reference. -/
def info (u : Fin d → ℝ) : ℝ := locked B u - B.deltaS_matter u

/-- The shortfall of the exchange against the locked energy in frame `u`: `δS_area + Q`. -/
def shortfall (u : Fin d → ℝ) : ℝ := B.deltaS_area u + locked B u

/-- **THEOREM** (the first-order cut leaves no information). `δS_matter = Q` exactly, so the
information is `0` in every frame: at first order the first law has no relative-entropy term. -/
theorem info_eq_zero (u : Fin d → ℝ) : info B u = 0 := by
  rw [info, locked, B.deltaS_matter_eq]; ring

theorem deltaS_matter_eq_locked (u : Fin d → ℝ) : B.deltaS_matter u = locked B u := by
  have := info_eq_zero B u; rw [info] at this; linarith

/-- **THEOREM**. On a first-order cut the shortfall is the defect. -/
theorem shortfall_eq_defect (u : Fin d → ℝ) : shortfall B u = defect B u := by
  rw [shortfall, defect, deltaS_matter_eq_locked]

/-- **THEOREM** (the locked energy is the matter's). Under `BallModularEnergy`, in every rest frame
`Q = (2π/ħ) coef (T(u,u) + X)`. -/
theorem locked_eq (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    locked B u = 2 * Real.pi / B.ħ * (coef B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
  rw [locked, hK u hu]

end Cut

/-! ## §3. The faces of a folded whole -/

namespace FoldedWhole

open Unification.RegistrationCore.FoldCommitment.FoldedWhole

variable {d : ℕ} {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)] (W : FoldCommitment.FoldedWhole d V L S ι)

/-- **THEOREM** (the geometric face, entropy form). In every rest frame
`−δS_area,n/coef_n − Q_n/coef_n → 0`: the entanglement the exchange lost is the locked energy, in
the limit. This is `locks` with the defect read as a shortfall (`shortfall_eq_defect`). -/
theorem geometric_face {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Tendsto (fun n => -(W.cut n).deltaS_area u / coef (W.cut n) -
      locked (W.cut n) u / coef (W.cut n)) atTop (𝓝 0) := by
  have e : ∀ n, -(W.cut n).deltaS_area u / coef (W.cut n) - locked (W.cut n) u / coef (W.cut n) =
      -(defect (W.cut n) u / coef (W.cut n)) := fun n => by
    rw [← shortfall_eq_defect, shortfall]; ring
  simp_rw [e]
  simpa using (W.locks u hu).neg

/-- **THEOREM** (the geometric face, curvature form; `counted` only). In every rest frame
`−δA_n/coef_n − (G(u,u) − λ_n) → 0`: the area deficit per coefficient is the curvature. -/
theorem geometric_face_curvature (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Tendsto (fun n => -(W.cut n).deltaA u / coef (W.cut n) -
      (u ⬝ᵥ (W.G *ᵥ u) - (W.cut n).referenceCurvature)) atTop (𝓝 0) := by
  have e : ∀ n, -(W.cut n).deltaA u / coef (W.cut n) -
      (u ⬝ᵥ (W.G *ᵥ u) - (W.cut n).referenceCurvature) =
      -(misfit (W.cut n) u / coef (W.cut n)) := fun n => by
    have hq : (W.cut n).curvQuad u = u ⬝ᵥ (W.G *ᵥ u) - (W.cut n).referenceCurvature := by
      rw [ExchangeBall.curvQuad, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, restFrame_norm hu, smul_eq_mul, W.G_eq n]
      ring
    have hc := (areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos).ne'
    rw [misfit, ← hq]
    field_simp
    ring
  simp_rw [e]
  simpa using (W.counted u hu).neg

/-- **THEOREM** (the record face). For every cut and every frame the entropy the matter moves is
the locked energy, `δS_matter,n = Q_n`, and the information left unread is `0`. -/
theorem record_face (n : ℕ) (u : Fin d → ℝ) :
    (W.cut n).deltaS_matter u = locked (W.cut n) u ∧ info (W.cut n) u = 0 :=
  ⟨deltaS_matter_eq_locked _ u, info_eq_zero _ u⟩

/-- **THEOREM** (the locked energy per coefficient). In every rest frame
`Q_n(u)/coef_n = (2π/ħ)(T(u,u) + X_n)`. -/
theorem locked_per_coef (hd : 2 ≤ d) (n : ℕ) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    locked (W.cut n) u / coef (W.cut n) = 2 * Real.pi / W.ħ * (u ⬝ᵥ (W.T *ᵥ u) + (W.cut n).X) := by
  rw [locked_eq _ (W.energy n) hu, W.ħ_eq n, W.T_eq n]
  have := (areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos).ne'
  field_simp

end FoldedWhole

/-- **THEOREM** (`locks` is the vanishing shortfall). For any sequence of first-order cuts and any
frame, the defect per coefficient tends to `0` exactly when the shortfall per coefficient does. -/
theorem locks_iff_shortfall {d : ℕ} {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (cut : ∀ n, ExchangeBall d (V n) (L n) (S n) (ι n)) (u : Fin d → ℝ) :
    Tendsto (fun n => defect (cut n) u / coef (cut n)) atTop (𝓝 0) ↔
      Tendsto (fun n => shortfall (cut n) u / coef (cut n)) atTop (𝓝 0) := by
  simp_rw [shortfall_eq_defect]

/-! ## §4. The record face with finite changes (`WholeLinkBall`) -/

section WholeLink

open Unification.RegistrationCore.UnboundedModes
open Unification.RegistrationCore.FoldThermo (Config cutEnergy gibbs)

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι]
  [DecidableEq ι]

/-- The locked modular energy of a whole-link ball in frame `u`: `Q = (2π/ħ) Δ⟨B⟩`. -/
def wlLocked (B : WholeLinkBall d A ι) (u : Fin d → ℝ) : ℝ := 2 * Real.pi / B.ħ * B.deltaK u

/-- **THEOREM** (per cut, shortfall = information). For a whole-link ball the defect is `0`
(`WholeLinkBall.balance`), so the shortfall of the exchange against the locked energy is the
information left in the matter: `ΔS_links + Q = D(σ_u ‖ ρ)`. -/
theorem wholeLink_shortfall_eq_info (B : WholeLinkBall d A ι) (u : Fin d → ℝ) :
    B.deltaS_links u + wlLocked B u = B.remainder u := by
  have h := ledger_identity (sA := B.deltaS_links u) (B.matter_first_law u)
  rw [B.balance u, zero_add] at h
  exact h

/-- **THEOREM** (the record face with finite changes). Along any sequence of whole-link balls and
any normalisation `c`, the exchange is short by exactly what was locked in the limit,
`(ΔS_links,n + Q_n)/c_n → 0`, exactly when the information per coefficient `D_n/c_n → 0`. -/
theorem wholeLink_record_iff {A ι : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (cut : ∀ n, WholeLinkBall d (A n) (ι n)) (c : ℕ → ℝ) (u : Fin d → ℝ) :
    Tendsto (fun n => ((cut n).deltaS_links u + wlLocked (cut n) u) / c n) atTop (𝓝 0) ↔
      Tendsto (fun n => (cut n).remainder u / c n) atTop (𝓝 0) := by
  simp_rw [wholeLink_shortfall_eq_info]

/-- **THEOREM** (the information is at least a third of the links lost, on prime cuts). For a
whole-link ball whose matter is a prime cut at `β = 2π`, with `SectorIsArea` and `E ≥ ln 2`, in
every rest frame `0 ≤ E k ≤ 3 D`, `k = −linkGain` the links lost. -/
theorem prime_info_ge {Sp : Finset Nat.Primes} {N : ℕ} (B : WholeLinkBall d A (Config Sp N))
    (hρ : B.ρ = gibbs (cutEnergy Sp N) (2 * Real.pi)) (hA : B.SectorIsArea) (hE : Real.log 2 ≤ B.E)
    {u : Fin d → ℝ} (hu : IsRestFrame u) :
    0 ≤ B.E * (-(B.linkGain u : ℝ)) ∧ B.E * (-(B.linkGain u : ℝ)) ≤ 3 * B.remainder u := by
  have hk0 := B.links_only_lost hA hu
  have hk0' : (B.linkGain u : ℝ) ≤ 0 := by exact_mod_cast hk0
  have hD : 0 ≤ B.remainder u := by
    have h1 := (B.signs u).2.1
    have h2 := B.matter_first_law u
    linarith
  refine ⟨mul_nonneg B.E_pos.le (by linarith), ?_⟩
  rcases (show B.linkGain u ≤ -1 ∨ B.linkGain u = 0 by omega) with hk | hk
  · have := prime_ball_obstruction Sp N B hρ hA hu hE hk
    linarith
  · rw [hk]; simp only [Int.cast_zero, neg_zero, mul_zero]; linarith

/-- **THEOREM** (OBSTRUCTION, the record face on prime cuts at `β = 2π`). Along a sequence of
whole-link balls whose matter is a prime cut at `β = 2π`, with `SectorIsArea`, `E_n ≥ ln 2` and a
positive normalisation `c_n`: if the exchange is short by exactly what was locked in the limit in a
rest frame, then in that frame the links lost per coefficient and the locked energy per coefficient
both tend to `0`. -/
theorem prime_record_face {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] {Sp : ℕ → Finset Nat.Primes} {N : ℕ → ℕ}
    (cut : ∀ n, WholeLinkBall d (A n) (Config (Sp n) (N n)))
    (hρ : ∀ n, (cut n).ρ = gibbs (cutEnergy (Sp n) (N n)) (2 * Real.pi))
    (hA : ∀ n, (cut n).SectorIsArea) (hE : ∀ n, Real.log 2 ≤ (cut n).E) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (h : Tendsto (fun n => ((cut n).deltaS_links u + wlLocked (cut n) u) / c n) atTop (𝓝 0)) :
    Tendsto (fun n => (cut n).E * (-((cut n).linkGain u : ℝ)) / c n) atTop (𝓝 0) ∧
      Tendsto (fun n => wlLocked (cut n) u / c n) atTop (𝓝 0) := by
  have hD := (wholeLink_record_iff cut c u).1 h
  have hk : Tendsto (fun n => (cut n).E * (-((cut n).linkGain u : ℝ)) / c n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => 3 * ((cut n).remainder u / c n)) atTop (𝓝 0) := by
      simpa using hD.const_mul 3
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h3
    · exact div_nonneg (prime_info_ge (cut n) (hρ n) (hA n) (hE n) hu).1 (hc n).le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (prime_info_ge (cut n) (hρ n) (hA n) (hE n) hu).2 (hc n).le
  refine ⟨hk, ?_⟩
  have e : ∀ n, wlLocked (cut n) u / c n =
      (cut n).E * (-((cut n).linkGain u : ℝ)) / c n + (cut n).remainder u / c n := fun n => by
    rw [← add_div, wlLocked, (cut n).whole_link_equation (hA n) hu]; ring_nf
  simp_rw [e]
  simpa using hk.add hD

end WholeLink

/-! ## §5. The order face, read in the static frame -/

section Order

variable {n : ℕ}

/-- The trace against the Minkowski metric, `tr_g M = Σ_a g^{aa} M_aa = −M₀₀ + Σᵢ Mᵢᵢ`. -/
def trG (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ a, minkowskiMatrix (n + 1) a a * M a a

theorem trG_eq (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    trG M = -M 0 0 + ∑ i : Fin n, M i.succ i.succ := by
  simp [trG, Fin.sum_univ_succ, minkowskiMatrix]

theorem z0_eq (hd : 2 ≤ n + 1) : z0 hd = (0 : Fin (n + 1)) := Fin.ext (by simp)

/-- The probe frame `(5/4) e₀ + s eᵢ`. -/
def probe (i : Fin n) (s : ℝ) : Fin (n + 1) → ℝ :=
  ((5 : ℝ) / 4) • basisVec (0 : Fin (n + 1)) + s • basisVec i.succ

theorem probe_rest (hd : 2 ≤ n + 1) (i : Fin n) {s : ℝ} (hs : s ^ 2 = 9 / 16) :
    IsRestFrame (probe i s) := by
  have h := isRestFrame_two hd i.succ (by simp) ((5 : ℝ) / 4) s (by norm_num) (by rw [hs]; norm_num)
  rwa [z0_eq hd] at h

theorem time_rest (hd : 2 ≤ n + 1) : IsRestFrame (basisVec (0 : Fin (n + 1))) := by
  have h := isRestFrame_time hd
  rwa [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (by simp)] at h

/-- One fixed linear combination of a function's values at the `2n + 1` rest frames `e₀` and
`(5/4) e₀ ± (3/4) eᵢ`: `(8/9) Σᵢ (f(u_i⁺) + f(u_i⁻)) − ((16 n + 18)/9) f(e₀)`. -/
def probeCombo (f : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  (8 / 9) * ∑ i : Fin n, (f (probe i (3 / 4)) + f (probe i (-3 / 4))) -
    ((16 * n + 18) / 9) * f (basisVec 0)

/-- **THEOREM** (the combination reads the order face of a form). For symmetric `M`,
`probeCombo (u ↦ M(u,u)) = (d − 2) M₀₀ + tr_g M`, `d = n + 1`. -/
theorem probeCombo_quad {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) :
    probeCombo (fun u => u ⬝ᵥ (M *ᵥ u)) = ((n + 1 : ℕ) - 2 : ℝ) * M 0 0 + trG M := by
  have hp : ∀ i : Fin n, probe i (3 / 4) ⬝ᵥ (M *ᵥ probe i (3 / 4)) +
      probe i (-3 / 4) ⬝ᵥ (M *ᵥ probe i (-3 / 4)) = 25 / 8 * M 0 0 + 9 / 8 * M i.succ i.succ := by
    intro i
    simp only [probe]
    rw [symm_quad_two hM, symm_quad_two hM]
    ring
  have hs : ∑ i : Fin n, (25 / 8 * M 0 0 + 9 / 8 * M i.succ i.succ) =
      n * (25 / 8 * M 0 0) + 9 / 8 * ∑ i : Fin n, M i.succ i.succ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  rw [probeCombo, Finset.sum_congr rfl fun i _ => hp i, hs,
    Unification.Jacobson.basisVec_dotProduct_mulVec, trG_eq]
  push_cast
  ring

/-- **THEOREM**. `probeCombo (u ↦ a f(u) + b) = a probeCombo f − 2b`. -/
theorem probeCombo_affine (f : (Fin (n + 1) → ℝ) → ℝ) (a b : ℝ) :
    probeCombo (fun u => a * f u + b) = a * probeCombo f - 2 * b := by
  have hp : ∀ i : Fin n, (a * f (probe i (3 / 4)) + b) + (a * f (probe i (-3 / 4)) + b) =
      a * (f (probe i (3 / 4)) + f (probe i (-3 / 4))) + 2 * b := fun i => by ring
  rw [probeCombo, probeCombo, Finset.sum_congr rfl fun i _ => hp i, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **THEOREM**. `probeCombo (f + g) = probeCombo f + probeCombo g`. -/
theorem probeCombo_add (f g : (Fin (n + 1) → ℝ) → ℝ) :
    probeCombo (fun u => f u + g u) = probeCombo f + probeCombo g := by
  have hp : ∀ i : Fin n, (f (probe i (3 / 4)) + g (probe i (3 / 4))) +
      (f (probe i (-3 / 4)) + g (probe i (-3 / 4))) =
      (f (probe i (3 / 4)) + f (probe i (-3 / 4))) +
        (g (probe i (3 / 4)) + g (probe i (-3 / 4))) := fun i => by ring
  rw [probeCombo, probeCombo, probeCombo, Finset.sum_congr rfl fun i _ => hp i,
    Finset.sum_add_distrib]
  ring

/-- **THEOREM**. The combination reads only rest frames. -/
theorem probeCombo_congr (hd : 2 ≤ n + 1) {f g : (Fin (n + 1) → ℝ) → ℝ}
    (h : ∀ u, IsRestFrame u → f u = g u) : probeCombo f = probeCombo g := by
  have hp : ∀ i : Fin n, f (probe i (3 / 4)) + f (probe i (-3 / 4)) =
      g (probe i (3 / 4)) + g (probe i (-3 / 4)) := fun i => by
    rw [h _ (probe_rest hd i (by norm_num)), h _ (probe_rest hd i (by norm_num))]
  rw [probeCombo, probeCombo, Finset.sum_congr rfl fun i _ => hp i, h _ (time_rest hd)]

/-- **THEOREM**. If a sequence of functions tends to `0` on every rest frame, so does its
combination. -/
theorem probeCombo_tendsto (hd : 2 ≤ n + 1) {F : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    (h : ∀ u, IsRestFrame u → Tendsto (fun k => F k u) atTop (𝓝 0)) :
    Tendsto (fun k => probeCombo (F k)) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => ∑ i : Fin n, (F k (probe i (3 / 4)) + F k (probe i (-3 / 4))))
      atTop (𝓝 (∑ _i : Fin n, ((0 : ℝ) + 0))) :=
    tendsto_finsetSum _ fun i _ =>
      (h _ (probe_rest hd i (by norm_num))).add (h _ (probe_rest hd i (by norm_num)))
  have := (hs.const_mul (8 / 9)).sub ((h _ (time_rest hd)).const_mul ((16 * (n : ℝ) + 18) / 9))
  simpa [probeCombo] using this

end Order

namespace FoldedWhole

open Unification.RegistrationCore.FoldCommitment.FoldedWhole

variable {n : ℕ} {V L S ι : ℕ → Type*} [∀ k, DecidableEq (V k)] [∀ k, Fintype (L k)]
  [∀ k, DecidableEq (L k)] [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)] [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] (W : FoldCommitment.FoldedWhole (n + 1) V L S ι)

/-- The order face of the whole, read in the static frame `e₀`: `(d − 2) G₀₀ + tr_g G`, which is
`(d − 2) Ric(e₀, e₀)`. For the static metric it is `(d − 2) ΔN/N` (`static_order_face`). -/
def orderFace : ℝ := ((n + 1 : ℕ) - 2 : ℝ) * W.G 0 0 + trG W.G

/-- **THEOREM** (the order face from Einstein's equation). If `G + Λ g = α T` then
`orderFace = α((d − 2) T₀₀ + tr_g T) − 2Λ`. -/
theorem orderFace_of {Λ : ℝ} (hE : W.G + Λ • minkowskiMatrix (n + 1) = W.α • W.T) :
    orderFace W = W.α * (((n + 1 : ℕ) - 2 : ℝ) * W.T 0 0 + trG W.T) - 2 * Λ := by
  have hab : ∀ a b, W.G a b = W.α * W.T a b - Λ * minkowskiMatrix (n + 1) a b := fun a b => by
    have := congrFun (congrFun hE a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    linarith
  have h00 : W.G 0 0 = W.α * W.T 0 0 + Λ := by rw [hab]; simp [minkowskiMatrix]
  have hii : ∀ i : Fin n, W.G i.succ i.succ = W.α * W.T i.succ i.succ - Λ := fun i => by
    rw [hab]; simp [minkowskiMatrix]
  rw [orderFace, trG_eq, trG_eq, h00, Finset.sum_congr rfl fun i _ => hii i,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **THEOREM** (the order face). With AS's `Λ` (the limit of the cuts' `λ_n + 8πG X_n`),
`orderFace = α((d − 2) T₀₀ + tr_g T) − 2Λ`. -/
theorem order_face (hd : 2 ≤ n + 1) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧
      W.G + Λ • minkowskiMatrix (n + 1) = W.α • W.T ∧
      orderFace W = W.α * (((n + 1 : ℕ) - 2 : ℝ) * W.T 0 0 + trG W.T) - 2 * Λ := by
  obtain ⟨Λ, hl, hE⟩ := W.einstein hd
  exact ⟨Λ, hl, hE, orderFace_of W hE⟩

/-- **THEOREM** (the order face from the locked energy). The locked energy per coefficient, read
over the probe frames and divided by `η`, less twice the cut's reference curvature, tends to the
order face: `probeCombo(Q_k/coef_k)/η − 2λ_k → orderFace`. -/
theorem order_face_locked (hd : 2 ≤ n + 1) :
    Tendsto (fun k => probeCombo (fun u => locked (W.cut k) u / coef (W.cut k)) / W.η -
      2 * (W.cut k).referenceCurvature) atTop (𝓝 (orderFace W)) := by
  obtain ⟨Λ, hl, hE⟩ := W.einstein hd
  have hαη : W.α * W.η = 2 * Real.pi / W.ħ := by
    have := coupling_mul_η (W.cut 0)
    rwa [W.coupling_cut 0, W.η_eq 0, W.ħ_eq 0] at this
  have hη := W.η_pos
  have e : ∀ k, probeCombo (fun u => locked (W.cut k) u / coef (W.cut k)) / W.η -
      2 * (W.cut k).referenceCurvature =
      W.α * (((n + 1 : ℕ) - 2 : ℝ) * W.T 0 0 + trG W.T) - 2 * W.lam k := fun k => by
    rw [probeCombo_congr hd (g := fun u => 2 * Real.pi / W.ħ * (u ⬝ᵥ (W.T *ᵥ u)) +
        2 * Real.pi / W.ħ * (W.cut k).X) fun u hu => by
      rw [locked_per_coef W hd k hu]; ring]
    rw [probeCombo_affine (fun u => u ⬝ᵥ (W.T *ᵥ u)), probeCombo_quad W.T_symm, ← hαη, lam]
    field_simp
    ring
  simp_rw [e]
  rw [orderFace_of W hE]
  exact tendsto_const_nhds.sub (hl.const_mul 2)

/-- **THEOREM** (the order face from the link counts; `counted` only). The area deficit per
coefficient, read over the probe frames, less twice the cut's reference curvature, tends to the
order face: `probeCombo(−δA_k/coef_k) − 2λ_k → orderFace`. -/
theorem order_face_geometric (hd : 2 ≤ n + 1) :
    Tendsto (fun k => probeCombo (fun u => -(W.cut k).deltaA u / coef (W.cut k)) -
      2 * (W.cut k).referenceCurvature) atTop (𝓝 (orderFace W)) := by
  set e : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k u => -(W.cut k).deltaA u / coef (W.cut k) -
    (u ⬝ᵥ (W.G *ᵥ u) - (W.cut k).referenceCurvature)
  have hsplit : ∀ k, probeCombo (fun u => -(W.cut k).deltaA u / coef (W.cut k)) -
      2 * (W.cut k).referenceCurvature = orderFace W + probeCombo (e k) := fun k => by
    have hf : (fun u => -(W.cut k).deltaA u / coef (W.cut k)) =
        fun u => (1 * (u ⬝ᵥ (W.G *ᵥ u)) + -(W.cut k).referenceCurvature) + e k u := by
      funext u; simp only [e]; ring
    rw [hf, probeCombo_add (fun u => 1 * (u ⬝ᵥ (W.G *ᵥ u)) + -(W.cut k).referenceCurvature),
      probeCombo_affine, probeCombo_quad W.G_symm, orderFace]
    ring
  simp_rw [hsplit]
  simpa using tendsto_const_nhds.add
    (probeCombo_tendsto hd fun u hu => geometric_face_curvature W hd hu)

end FoldedWhole

/-! ### The static metric: the order face is the lapse equation -/

section Static

open Unification.Geometry
open Unification.Geometry.StaticRicci (staticOf ev_g)
open Unification.Geometry.StaticEinstein (lapse lap lapse_equation lapse_pos)

variable {n : ℕ}

/-- The orthonormal frame scale of `staticOf U` at a point: `diag(N, 1, …, 1)`. -/
def frameScale (N : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (Fin.cons N fun _ => 1)

/-- **THEOREM**. At `p`, `g = diag(N, 1, …) η diag(N, 1, …)`, `N = e^U`: the static metric's
components are the Minkowski metric in the frame `e₀/N, eᵢ`. -/
theorem g_frame (U : Scalar (n + 1)) (p : Vec (n + 1)) :
    atPoint p (staticOf U).g =
      frameScale (ev p (lapse U)) * minkowskiMatrix (n + 1) * frameScale (ev p (lapse U)) := by
  have hN := Unification.Geometry.StaticEinstein.exp_two (U := U) p
  ext a b
  rw [frameScale, minkowskiMatrix, diagonal_mul_diagonal, diagonal_mul_diagonal]
  show ev p ((staticOf U).g a b) = _
  rw [ev_g]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
  · simp [Unification.Geometry.ConformalFRW.δ, hN]; ring
  · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij; simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero]
    · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero, hij]

theorem frame_entry (N : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b : Fin (n + 1)) :
    (frameScale N * M * frameScale N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a b =
      (Fin.cons N (fun _ => 1) : Fin (n + 1) → ℝ) a * M a b *
        (Fin.cons N (fun _ => 1) : Fin (n + 1) → ℝ) b := by
  rw [frameScale, Matrix.mul_diagonal, Matrix.diagonal_mul]

namespace FoldedWhole

variable {V L S ι : ℕ → Type*} [∀ k, DecidableEq (V k)] [∀ k, Fintype (L k)]
  [∀ k, DecidableEq (L k)] [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)] [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] (W : FoldCommitment.FoldedWhole (n + 1) V L S ι)

/-- **THEOREM** (the order face is the lapse equation; the trivial direction). Let the whole's `G`
and `T` be the orthonormal frame components at `p` of the Einstein tensor and of a stress `Tc` of
the static metric `staticOf U` (`∂₀U = 0`, flat link geometry): `Ric − ½ R g = S G S` and
`Tc = S T S`, `S = diag(N, 1, …, 1)`. Then with AS's `Λ` the lapse equation holds at `p`,
`(n − 1) ΔN = N (α((n − 2) ρ + tr S) − 2Λ)`, `ρ = Tc₀₀/N²`, and the order face is its left side
per unit lapse: `orderFace = (n − 1) ΔN / N`. -/
theorem static_order_face (hd : 2 ≤ n + 1) {U : Scalar (n + 1)} (hU0 : D 0 U = 0)
    (p : Vec (n + 1)) (Tc : Tensor (n + 1))
    (hG : atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g =
          frameScale (ev p (lapse U)) * W.G * frameScale (ev p (lapse U)))
    (hT : atPoint p Tc = frameScale (ev p (lapse U)) * W.T * frameScale (ev p (lapse U))) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧
      ((n : ℝ) - 1) * lap (lapse U) p = ev p (lapse U) *
        (W.α * (((n : ℝ) - 2) * (ev p (Tc 0 0) / ev p (lapse U) ^ 2) +
          ∑ i : Fin n, ev p (Tc i.succ i.succ)) - 2 * Λ) ∧
      orderFace W = ((n : ℝ) - 1) * lap (lapse U) p / ev p (lapse U) := by
  obtain ⟨Λ, hl, hE⟩ := W.einstein hd
  set N := ev p (lapse U) with hNdef
  have hN : 0 < N := lapse_pos U p
  set Sc := frameScale (n := n) N
  have hc : atPoint p (ricci (staticOf U)) -
      ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g +
        Λ • atPoint p (staticOf U).g = W.α • atPoint p Tc := by
    rw [hG, g_frame U p, hT]
    calc Sc * W.G * Sc + Λ • (Sc * minkowskiMatrix (n + 1) * Sc)
        = Sc * (W.G + Λ • minkowskiMatrix (n + 1)) * Sc := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = W.α • (Sc * W.T * Sc) := by
          rw [hE, Matrix.mul_smul, Matrix.smul_mul]
  have hL := lapse_equation hU0 hc
  refine ⟨Λ, hl, hL, ?_⟩
  have hT00 : ev p (Tc 0 0) = N * W.T 0 0 * N := by
    have := congrFun (congrFun hT 0) 0
    rw [frame_entry] at this
    simpa [atPoint] using this
  have hTii : ∀ i : Fin n, ev p (Tc i.succ i.succ) = W.T i.succ i.succ := fun i => by
    have := congrFun (congrFun hT i.succ) i.succ
    rw [frame_entry] at this
    simpa [atPoint] using this
  have hN0 : N ≠ 0 := hN.ne'
  have hρ : N * W.T 0 0 * N / N ^ 2 = W.T 0 0 := by field_simp
  rw [← hNdef, hT00, hρ, Finset.sum_congr rfl fun i _ => hTii i] at hL
  rw [orderFace_of W hE, trG_eq, eq_div_iff hN0]
  push_cast
  linear_combination -hL

end FoldedWhole

end Static

/-! ## §6. One quantity -/

namespace FoldedWhole

open Unification.RegistrationCore.FoldCommitment.FoldedWhole

variable {V L S ι : ℕ → Type*} [∀ k, DecidableEq (V k)] [∀ k, Fintype (L k)]
  [∀ k, DecidableEq (L k)] [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)] [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] (W : FoldCommitment.FoldedWhole (n + 1) V L S ι)

/-- **THEOREM** (`three_faces`: one locked quantity). For a folded whole, with AS's `Λ`:
* locked = matter: in every rest frame `Q_k(u)/coef_k = (2π/ħ)(T(u,u) + X_k)`;
* geometry: in every rest frame `−δS_area,k/coef_k − Q_k/coef_k → 0` (the exchange is short by
  exactly what was locked);
* record: for every cut and frame `δS_matter,k = Q_k`, and the information left is `0`;
* order (static frame): `probeCombo(Q_k/coef_k)/η − 2λ_k → orderFace`, and
  `orderFace = α((d − 2) T₀₀ + tr_g T) − 2Λ`.
The order face is fixed by the locked quantity read over the `2d − 1` probe frames, not by the
locked quantity of the static frame alone (`order_face_not_local`). -/
theorem three_faces (hd : 2 ≤ n + 1) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧
      W.G + Λ • minkowskiMatrix (n + 1) = W.α • W.T ∧
      (∀ k u, IsRestFrame u → locked (W.cut k) u / coef (W.cut k) =
        2 * Real.pi / W.ħ * (u ⬝ᵥ (W.T *ᵥ u) + (W.cut k).X)) ∧
      (∀ u, IsRestFrame u → Tendsto (fun k => -(W.cut k).deltaS_area u / coef (W.cut k) -
        locked (W.cut k) u / coef (W.cut k)) atTop (𝓝 0)) ∧
      (∀ k u, (W.cut k).deltaS_matter u = locked (W.cut k) u ∧ info (W.cut k) u = 0) ∧
      Tendsto (fun k => probeCombo (fun u => locked (W.cut k) u / coef (W.cut k)) / W.η -
        2 * (W.cut k).referenceCurvature) atTop (𝓝 (orderFace W)) ∧
      orderFace W = W.α * (((n + 1 : ℕ) - 2 : ℝ) * W.T 0 0 + trG W.T) - 2 * Λ := by
  obtain ⟨Λ, hl, hE, ho⟩ := order_face W hd
  exact ⟨Λ, hl, hE, fun k u hu => locked_per_coef W hd k hu, fun u hu => geometric_face W hu,
    fun k u => record_face W k u, order_face_locked W hd, ho⟩

end FoldedWhole

/-! ### The correction: the order face is not local in the frame -/

section Correction

open Unification.RegistrationCore.FoldCommitment (matterWhole matterCut dust dust_symm)

/-- Isotropic pressure `1`: `diag(0, 1, …, 1)`. -/
def isoPressure (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 0 else 1

/-- A perfect fluid with energy density `1` and pressure `1`. -/
def fluid (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := dust d + isoPressure d

theorem fluid_symm (d : ℕ) : (fluid d).IsSymm := by
  rw [fluid, Matrix.IsSymm, Matrix.transpose_add, (dust_symm d).eq, isoPressure,
    diagonal_transpose]

/-- **THEOREM**. The order face of `matterWhole` (`G = 2π T`) is `2π((d − 2) T₀₀ + tr_g T)`. -/
theorem orderFace_matterWhole (hd : 2 ≤ n + 1) {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : T.IsSymm) :
    FoldedWhole.orderFace (matterWhole hd hT) =
      2 * Real.pi * (((n + 1 : ℕ) - 2 : ℝ) * T 0 0 + trG T) := by
  simp only [FoldedWhole.orderFace, matterWhole, trG_eq, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- **THEOREM** (`order_face_not_local`, CORRECTION to the draft wording). For `d = n + 1 ≥ 2`,
the folded wholes carrying dust and carrying a perfect fluid with the same energy density have the
same locked energy per coefficient in the static frame, on every cut, and order faces that differ
by `2π n`: the pressures enter the order face and the static frame's locked energy does not see
them. -/
theorem order_face_not_local (hd : 2 ≤ n + 1) :
    (∀ k, locked ((matterWhole hd (dust_symm (n + 1))).cut k) (basisVec 0) /
        coef ((matterWhole hd (dust_symm (n + 1))).cut k) =
      locked ((matterWhole hd (fluid_symm (n + 1))).cut k) (basisVec 0) /
        coef ((matterWhole hd (fluid_symm (n + 1))).cut k)) ∧
    FoldedWhole.orderFace (matterWhole hd (fluid_symm (n + 1))) -
        FoldedWhole.orderFace (matterWhole hd (dust_symm (n + 1))) = 2 * Real.pi * n := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [FoldedWhole.locked_per_coef _ hd k (time_rest hd),
      FoldedWhole.locked_per_coef _ hd k (time_rest hd)]
    simp [matterWhole, matterCut, Unification.Jacobson.basisVec_dotProduct_mulVec, fluid, dust,
      isoPressure]
  · rw [orderFace_matterWhole, orderFace_matterWhole, trG_eq, trG_eq]
    simp [fluid, dust, isoPressure, Fin.succ_ne_zero]
    ring

end Correction

end

end Unification.RegistrationCore.ThreeFaces

#print axioms Unification.RegistrationCore.ThreeFaces.ledger_identity
#print axioms Unification.RegistrationCore.ThreeFaces.ledger_iff
#print axioms Unification.RegistrationCore.ThreeFaces.ledger_iff_of_info
#print axioms Unification.RegistrationCore.ThreeFaces.info_eq_zero
#print axioms Unification.RegistrationCore.ThreeFaces.deltaS_matter_eq_locked
#print axioms Unification.RegistrationCore.ThreeFaces.shortfall_eq_defect
#print axioms Unification.RegistrationCore.ThreeFaces.locked_eq
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.geometric_face
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.geometric_face_curvature
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.record_face
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.locked_per_coef
#print axioms Unification.RegistrationCore.ThreeFaces.locks_iff_shortfall
#print axioms Unification.RegistrationCore.ThreeFaces.wholeLink_shortfall_eq_info
#print axioms Unification.RegistrationCore.ThreeFaces.wholeLink_record_iff
#print axioms Unification.RegistrationCore.ThreeFaces.prime_info_ge
#print axioms Unification.RegistrationCore.ThreeFaces.prime_record_face
#print axioms Unification.RegistrationCore.ThreeFaces.trG_eq
#print axioms Unification.RegistrationCore.ThreeFaces.probe_rest
#print axioms Unification.RegistrationCore.ThreeFaces.time_rest
#print axioms Unification.RegistrationCore.ThreeFaces.probeCombo_quad
#print axioms Unification.RegistrationCore.ThreeFaces.probeCombo_affine
#print axioms Unification.RegistrationCore.ThreeFaces.probeCombo_add
#print axioms Unification.RegistrationCore.ThreeFaces.probeCombo_congr
#print axioms Unification.RegistrationCore.ThreeFaces.probeCombo_tendsto
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.orderFace_of
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.order_face
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.order_face_locked
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.order_face_geometric
#print axioms Unification.RegistrationCore.ThreeFaces.g_frame
#print axioms Unification.RegistrationCore.ThreeFaces.frame_entry
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.static_order_face
#print axioms Unification.RegistrationCore.ThreeFaces.FoldedWhole.three_faces
#print axioms Unification.RegistrationCore.ThreeFaces.fluid_symm
#print axioms Unification.RegistrationCore.ThreeFaces.orderFace_matterWhole
#print axioms Unification.RegistrationCore.ThreeFaces.order_face_not_local
